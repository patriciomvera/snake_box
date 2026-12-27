import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 7600842268271616311320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 9372062992111659581512) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 7453286324582622838798) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3162451) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419407) (lf 6641584557038233780252) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 738678859641421846) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639378441600868428) (lf 7748371185964799000602) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12147990681) (lf 3506559) (lf 12147990681) (lf 12147990681)) (node (lf 31339772796951) (lf 6862972508620426952734) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929206032956583854226) (lf 945866983227408458) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618382004) (lf 1062947379735265330) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120407194820755) (lf 7379472327789397770256) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 8043618178033072422952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 747682209934295052) (lf 51133398278219) (lf 51133398278219)) (lf 9445872510601273245884))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459212463857246212) (lf 141298385354760) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 106390194915959185433296928) (lf 1108000966584188942) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 7896017197248293535772) (lf 11879702697) (lf 11879702697)) (node (lf 114912724033677) (lf 882794047985975322) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399170220) (lf 9002812833374113513498) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 30238650343447) (lf 878304192388087836) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 7822257243650597011486) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916741) (lf 6051171642093026263048) (lf 14295916741) (lf 14295916741)) (node (lf 1144050111280234678) (lf 1098993768940339282) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14832345243) (lf 6420169582758764707864) (lf 14832345243) (lf 14832345243)) (node (lf 12685058221) (lf 7527172396562072010796) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 1062940780920668172) (lf 138003676356819) (lf 138003676356819)) (lf 1056889))) (node (node (node (lf 40133315338247) (lf 3309875) (lf 40133315338247) (lf 40133315338247)) (node (lf 1425580) (lf 9298059816646293913624) (lf 1425580) (lf 1425580)) (node (lf 647175) (lf 738678858970333196) (lf 647175) (lf 647175)) (node (lf 1990885) (lf 747687708163604502) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3178869) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 7527172387765978988572) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448463) (lf 1062939682818326564) (lf 14027448463) (lf 14027448463)) (node (lf 1974449) (lf 882796797436133412) (lf 1974449) (lf 1974449))) (node (node (lf 963857191877664914) (lf 981891933230809140) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 7231862342004387381256) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 9003074065242245660740) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 7822131139562495524888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 7379517383576880857140) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 6051207674188580175886) (lf 6241869909) (lf 6241869909)) (lf 3326211))) (node (node (node (lf 756688309946753156) (lf 3227973) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15906218125) (lf 9372062965723380514840) (lf 15906218125) (lf 15906218125)) (node (lf 50033081294923) (lf 1125988426924900364) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711983305) (lf 1107983374934753302) (lf 16711983305) (lf 16711983305))) (node (node (lf 1237139) (lf 3219847) (lf 1237139) (lf 1237139)) (node (lf 12416622771) (lf 6420223629252828135454) (lf 12416622771) (lf 12416622771)) (node (lf 14027432137) (lf 141303620092020) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 1107993271479074852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139161) (lf 7895891089861657165840) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751533025091634) (lf 7600869298665473605672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 7748434226463977652232) (lf 5973401625) (lf 5973401625)) (lf 68727732084845)) (node (node (lf 270361) (lf 7895963151853741735960) (lf 270361) (lf 270361)) (node (lf 499761) (lf 7896107285733515526202) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 7231862345302922264590) (lf 14832803997) (lf 14832803997)) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3293467) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 9150368770466037219352) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105505) (lf 88520082333708) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 9224173755661961019406) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 3293523) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433743) (lf 7600815248872875294748) (lf 1433743) (lf 1433743)) (node (lf 100344827939109294114947084) (lf 882794047717539862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 9224110711864247484442) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147990661) (lf 878288798956634136) (lf 12147990661) (lf 12147990661)) (node (lf 101717107957911) (lf 6862999530218191224862) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 1062964971585765458) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672243) (lf 909834888009039940) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981871590655615122) (lf 7379508356586416799760) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094124061) (lf 7896107275837910876200) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 6567779557548658819084) (lf 52232909905947) (lf 52232909905947)) (lf 14093889002893577273406))) (node (node (node (lf 1351813) (lf 3506473) (lf 1351813) (lf 1351813)) (node (lf 11342766217) (lf 9297978751853001097240) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 945844441561317384) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 1108019658282139662) (lf 2105567) (lf 2105567))) (node (node (lf 9961593097067841052678) (lf 3539297) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 1157540563290570778) (lf 130306960629901) (lf 130306960629901)) (node (lf 16174932143) (lf 7748515301152875118618) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447000599) (lf 878300893987373086) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 9150422816960100646942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449557) (lf 7748272096877392019464) (lf 16443449557) (lf 16443449557)) (node (lf 1693423836756377656) (lf 135255769268332) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 14832607389) (lf 7600761203478323494936) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 7379508373079091216430) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 7231925394598193938444) (lf 138003676356763) (lf 138003676356763)) (lf 2105593))) (node (node (node (lf 40133315338245) (lf 3506485) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403915789) (lf 7822347312344609701912) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 141298385387532) (lf 5436416069) (lf 5436416069)) (node (lf 1941733) (lf 882796796496609302) (lf 1941733) (lf 1941733))) (node (node (lf 44533509398537) (lf 3342709) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620331187) (lf 7600977378459460927516) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14966972559) (lf 1157562554194542628) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 1098969579550310436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8855419026968287068190) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 9002749773083725561864) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936633724986) (lf 9003074068540780544074) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 122606218076303) (lf 9150296712871999160344) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 8043681235024925491252) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 7748308128972945932302) (lf 6241820749) (lf 6241820749)) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915460010125) (lf 6641539521041959993372) (lf 103915460010125) (lf 103915460010125)) (node (lf 181425459003467) (lf 91270270795790) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174882985) (lf 1107993270539550742) (lf 16174882985) (lf 16174882985))) (node (node (lf 10403111059) (lf 3342715) (lf 10403111059) (lf 10403111059)) (node (lf 12148170917) (lf 7379454321087469649950) (lf 12148170917) (lf 12148170917)) (node (lf 14027399313) (lf 141304022745210) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 9002920925262728740900) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50029859676187) (lf 7379400270195359711248) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 9150395800859894513704) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 9002956938666584981512) (lf 8120901657) (lf 8120901657)) (lf 68727329366077)) (node (node (lf 1319065) (lf 9297915701458217795608) (lf 1319065) (lf 1319065)) (node (lf 1056817) (lf 8043699252721969889338) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 9002749776382260445198) (lf 1826911) (lf 1826911)) (lf 3440913)))) (node (node (node (node (lf 2483101701) (lf 3473693) (lf 2483101701) (lf 2483101701)) (node (lf 12215189671) (lf 7379508360984463310872) (lf 12215189671) (lf 12215189671)) (node (lf 1728707) (lf 134151224172660) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 9002893891570336563214) (lf 778333) (lf 778333))) (node (node (lf 918828891648401540) (lf 3539285) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 7379472334386467536924) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 1098966829831716886) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 945847191548346394) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733705035399300) (lf 878300893584719896) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105015642841255) (lf 8043591150937750011934) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262509879364) (lf 1099008062255956076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204444672183) (lf 135253084913732) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 8043618164838932889616) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 7822347321140702724136) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 8707601870102859120652) (lf 67626072694811) (lf 67626072694811)) (lf 17114816735))) (node (node (node (lf 1543577607) (lf 3440941) (lf 1543577607) (lf 1543577607)) (node (lf 12416524453) (lf 7896044216647034552344) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 1098953084527083528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105565) (lf 6567734527049943171094) (lf 2105565) (lf 2105565))) (node (node (lf 113810124972175) (lf 3342701) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 7600896313666168111132) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 1125988427864424474) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16107815086) (lf 9002920919765170602010) (lf 16107815086) (lf 16107815086))) (node (node (lf 10256777031044749778950) (lf 981891931754414110) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825655849) (lf 7600959365160463040542) (lf 3825655849) (lf 3825655849)) (node (lf 16443416773) (lf 747680010642571272) (lf 16443416773) (lf 16443416773)) (node (lf 16712130777) (lf 137455463612538) (lf 16712130777) (lf 16712130777))) (node (node (lf 34636696870935) (lf 6346391613663047041048) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 7527172397661583638574) (lf 4228341807) (lf 4228341807)) (node (lf 138003407790235) (lf 7453367388276404027404) (lf 138003407790235) (lf 138003407790235)) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 9298086838244058185752) (lf 11879686309) (lf 11879686309)) (node (lf 12101460473106039078920) (lf 909815644810723340) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443613413) (lf 1098969578610786326) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 9371873816738053865500) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 141300398866500) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 7453286336677250744356) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210760) (lf 981901280086278228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 7379472340983537303592) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176150) (lf 882796795557085192) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578857147) (lf 9003074072938827055186) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7010483411371519295630) (lf 6420223625954293252120) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 7379535399074901999670) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 9224047654872394416142) (lf 6241755165) (lf 6241755165)) (lf 3178761))) (node (node (node (lf 42332338626565) (lf 3195211) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709976289488437388) (lf 7600770212876601507868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860459299010) (lf 1157532865903755278) (lf 119860459299010) (lf 119860459299010)) (node (lf 131956697792680) (lf 9002956946363166375958) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 135251876913202) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 9002956954059747770404) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270064574955225115) (lf 6346391609265000529936) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001528610995) (lf 7822239234749645635624) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 1126035155900645384) (lf 14564384921) (lf 14564384921)) (lf 139105067245805)) (node (node (lf 29139809902597) (lf 7527046284777389129752) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564849) (lf 8855419042361449857082) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 882796795959738382) (lf 6376087583) (lf 6376087583)) (lf 3211543)))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 1333096279248805896) (lf 6863008534118911098904) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1459212463857270853) (lf 725162012505718792) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 9002920913168100835342) (lf 761937) (lf 761937))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 6715398554930970476572) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629963) (lf 1157515274522755098) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 1125991176643493914) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519223940) (lf 963877532842246168) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 135801968418983) (lf 8043600158137004769310) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785989) (lf 6051162634893771505672) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 1098989370893828170) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10478164982626875817996) (lf 9298086833846011674640) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107381) (lf 9150548923247225389096) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 801732002532704268) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099733975230))) (node (node (node (lf 188423) (lf 3457327) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 7896107267041817853976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 712777) (lf 725162012774154252) (lf 712777) (lf 712777)) (node (lf 1777825) (lf 8707556839604143472662) (lf 1777825) (lf 1777825))) (node (node (lf 113261375783055) (lf 3457393) (lf 113261375783055) (lf 113261375783055)) (node (lf 168228903354419) (lf 8855274910680699322396) (lf 168228903354419) (lf 168228903354419)) (node (lf 5302214671) (lf 1157532867380150308) (lf 5302214671) (lf 5302214671)) (node (lf 1657395039200477232) (lf 1108019659087446042) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118209782161559) (lf 1116999921246863400) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 9150485867354883948574) (lf 8120639541) (lf 8120639541)) (node (lf 6376054867) (lf 7453178234893030866952) (lf 6376054867) (lf 6376054867)) (node (lf 2056315) (lf 8707809056576439468082) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 8043681231726390607918) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029609626) (lf 9002956940865608237068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675))) (node (node (node (lf 92919001391241) (lf 3506497) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 9150548914451132366872) (lf 11611185293) (lf 11611185293)) (node (lf 14027399305) (lf 1098966829160628236) (lf 14027399305) (lf 14027399305)) (node (lf 16443547813) (lf 7453286328980669349910) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 9150566931048665137180) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 129753513468012) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056519836713138) (lf 1107983375874277412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877015) (lf 5756068777307456864272) (lf 14563877015) (lf 14563877015)) (node (lf 67624059232307) (lf 7600842277067709333544) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108007568553951382) (lf 1098969577671262216) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1144052860663316666)) (node (node (lf 8191210140627843072142) (lf 7379454317788934766616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516157) (lf 8043681236124437119030) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 7231817309306648477710) (lf 16980353243) (lf 16980353243)) (lf 3244301))) (node (node (node (lf 24740957888517) (lf 3342667) (lf 24740957888517) (lf 24740957888517)) (node (lf 1450159) (lf 8855148809891132719132) (lf 1450159) (lf 1450159)) (node (lf 42336231399437) (lf 1098966829294845966) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 747687708432039962) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295441555) (lf 3359103) (lf 14295441555) (lf 14295441555)) (node (lf 16443220149) (lf 7379472335485979164702) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 1062957275004371012) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 1126035157779693604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102815008792731) (lf 7600770206279531741200) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824091) (lf 7379535391378320605224) (lf 12550824091) (lf 12550824091)) (node (lf 16711885001) (lf 747680010911006732) (lf 16711885001) (lf 16711885001)) (lf 9445872513900345131228)) (node (node (lf 1315079681447600132) (lf 6715398552731947221016) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548465) (lf 9150539933640156676168) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1098969578073915406) (lf 6375989279) (lf 6375989279)) (lf 3408153))))) (node (node (node (node (node (lf 17314136068) (lf 3195163) (lf 17314136068) (lf 17314136068)) (node (lf 810742502202318980) (lf 7822203197156533583896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105529) (lf 8043708269816829296716) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 7748434229762512535566) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293082253) (lf 3195219) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433767) (lf 6715371533333206204444) (lf 1433767) (lf 1433767)) (node (lf 51132458639373) (lf 91270270861334) (lf 51132458639373) (lf 51132458639373)) (node (lf 1639378441600868396) (lf 8707601877799440515098) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14295474329) (lf 3539327) (lf 14295474329) (lf 14295474329)) (node (lf 34638307680279) (lf 7379481342685233922078) (lf 34638307680279) (lf 34638307680279)) (node (lf 8929206034056095482002) (lf 1062960573539254346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150688575524852891828) (lf 1098976176754294834) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120409073901723) (lf 7527046280379342618640) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 7527172394363048755240) (lf 1548349) (lf 1548349)) (node (lf 51133398278171) (lf 7231817308207136849932) (lf 51133398278171) (lf 51133398278171)) (lf 2089087))) (node (node (node (lf 1155205) (lf 3326245) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 7896026202248525037592) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 801729253485199368) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 9224317870850037137422) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3473761) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 8043591149838238384156) (lf 11879702673) (lf 11879702673)) (node (lf 130306960629957) (lf 1157532866709061658) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1107983375203188762) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 7896044219945569435678) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416787) (lf 747675612595994632) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 135254024437842) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 6862891440528599253016) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 7822320301741961707564) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 1098969577939697676) (lf 122610245066907) (lf 122610245066907)) (lf 1056881))) (node (node (node (lf 22541666164743) (lf 3326259) (lf 22541666164743) (lf 22541666164743)) (node (lf 1523884) (lf 9371846792941266337816) (lf 1523884) (lf 1523884)) (node (lf 712711) (lf 738667313360044044) (lf 712711) (lf 712711)) (node (lf 1876163) (lf 8707601875600417259542) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898509) (lf 3228021) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 8043681221830785957916) (lf 133603213615283) (lf 133603213615283)) (node (lf 14966972619) (lf 1098968479837356068) (lf 14966972619) (lf 14966972619)) (node (lf 16174948529) (lf 909818395200405540) (lf 16174948529) (lf 16174948529))) (node (node (lf 963870386017198226) (lf 1116999922052169780) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639145) (lf 8043708244528061857822) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 7453223270889304653832) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936701104218) (lf 1108019661906018372) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 87421577519247) (lf 7895918115857467949080) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 8043618184630142189620) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 747680011045224462) (lf 6241869901) (lf 6241869901)) (lf 3350935))) (node (node (node (lf 900803498022609028) (lf 3260741) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360290627659) (lf 725162012908371982) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369576617) (lf 7453367393773962166294) (lf 15369576617) (lf 15369576617))) (node (node (lf 1269907) (lf 3244411) (lf 1269907) (lf 1269907)) (node (lf 134702591025331) (lf 6641584558137745408030) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 16510140577) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 9224254832549881741348) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 5829873768000938803216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 7822230227550390878248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 9002920909869565952008) (lf 8120901717) (lf 8120901717)) (lf 68727732084829)) (node (node (lf 270353) (lf 8043537104443686584344) (lf 270353) (lf 270353)) (node (lf 1056829) (lf 8043681238323460374586) (lf 1056829) (lf 1056829)) (node (lf 16980353229) (lf 7453223274187839537166) (lf 16980353229) (lf 16980353229)) (lf 3244303)))) (node (node (node (node (lf 13020315780) (lf 3375389) (lf 13020315780) (lf 13020315780)) (node (lf 100617059377319) (lf 9297942723055982067736) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 88520216551438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 7453367389375915655182) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552966797) (lf 3342675) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 8043537106642709839900) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 909815645481811990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 801732003472228378) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295474309) (lf 878294296514854936) (lf 14295474309) (lf 14295474309)) (node (lf 135802102669491) (lf 7379508364282998194206) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 1098993768604794962) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538391) (lf 945863685028069444) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952629915) (lf 7379517363785671557136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107771) (lf 8043681228427855724584) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 7231862344203410636812) (lf 67626341195803) (lf 67626341195803)) (lf 1720445434923302974))) (node (node (node (lf 1613957) (lf 3522857) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 9371765728147973521432) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 1062938031873163272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 1126035156303298574) (lf 1826977) (lf 1826977))) (node (node (lf 9961593105863934074886) (lf 3178861) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16174686381) (lf 8043600157037493141532) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 1098966830100152346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114456239) (lf 1107993270807986202) (lf 17114456239) (lf 17114456239))) (node (node (lf 30238650327047) (lf 878304192522305566) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651826838) (lf 9297996769550045495326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 9002650693891923230728) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125068344) (lf 1126029660355772524) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8117414157133615939724) (lf 7895909108658213191704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 8043618181331607306286) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 7748434228663000907788) (lf 138003407855819) (lf 138003407855819)) (lf 2105585))) (node (node (node (lf 40133852209157) (lf 3359031) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068316686594672459788) (lf 7896134288639582126104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5973286981) (lf 801729253753634828) (lf 5973286981) (lf 5973286981)) (node (lf 2007269) (lf 909818394260881430) (lf 2007269) (lf 2007269))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089971177462849682) (lf 8043699236229295472668) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 999913480378728590) (lf 97867676262450) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16443662515) (lf 135251071631396) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345598984) (lf 981894683016511560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 9150566932148176764958) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 1107975677413720072) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140467) (lf 1108019662308671562) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 122608365592731) (lf 9297870665461944008728) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292335) (lf 7822338320538517733428) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 8707538820807587446798) (lf 8389369941) (lf 8389369941)) (lf 3514795))) (node (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 6862900449926877265948) (lf 130304812884133) (lf 130304812884133)) (node (lf 181425459019851) (lf 141298385403918) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711753897) (lf 8707773012386257649686) (lf 16711753897) (lf 16711753897))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7527028273677414498334) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 882803394304573490) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 1107996570014007332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738724379) (lf 7600761199080276983824) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845873339) (lf 9371756729744811786280) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 9003074032256896827400) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672658288700)) (node (node (lf 1319057) (lf 9371702677753190219800) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 8043708259921224646714) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1107975677816373262) (lf 6376087639) (lf 6376087639)) (lf 3457297)))) (node (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 12215238823) (lf 7600869289869380583448) (lf 12215238823) (lf 12215238823)) (node (lf 1613893) (lf 137449759055994) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 1107993270002679822) (lf 778329) (lf 778329))) (node (node (lf 918828892453732493) (lf 3359063) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719377) (lf 7600833263271384809500) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 135250735972374) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 1062940781860192282) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848893111255172) (lf 878301993096364056) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015642841239) (lf 6863008537417445982238) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262711230532) (lf 1126029660020228204) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 1126007670123216964) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025421) (lf 7527172381168909221904) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 9150512894450206359592) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 9002749775282748817420) (lf 67626072629275) (lf 67626072629275)) (lf 17114816703))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 11342749833) (lf 8043618169236979400728) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 135250735857672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810593) (lf 7231817313704694988822) (lf 1810593) (lf 1810593))) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 7822257242551085383708) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 91270472278052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047339182) (lf 1107996569342918682) (lf 17047339182) (lf 17047339182))) (node (node (lf 10256777044238889312262) (lf 878297596123529256) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655833) (lf 7822320294045380313118) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 9002686722688942260232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130745) (lf 8707746006181656166450) (lf 16712130745) (lf 16712130745))) (node (node (lf 52228882915351) (lf 6420178589958019465240) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 7600959373956556062766) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 8707745985290935238668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 9371873814539030609944) (lf 11879686285) (lf 11879686285)) (node (lf 14027399365) (lf 945844441829752844) (lf 14027399365) (lf 14027399365)) (node (lf 15906676933) (lf 135251071516694) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 3449251) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 8043735265026314502172) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 111061815795786) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 7748434241857140441124) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573028833030774792) (lf 981902379597906006) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622809) (lf 7600833269868454576168) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 909818393321357320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578660539)) (node (node (lf 8191075032088930599054) (lf 6641584554839210524696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 6051225688587089690638) (lf 8389369885) (lf 8389369885)) (lf 3211529))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 119860593516738) (lf 909815644944941070) (lf 119860593516738) (lf 119860593516738)) (node (lf 136354744303784) (lf 9003074039953478221846) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14161436819) (lf 3473789) (lf 14161436819) (lf 14161436819)) (node (lf 16443187381) (lf 8043537107742221467678) (lf 16443187381) (lf 16443187381)) (node (lf 185823237144659) (lf 1125997774183022642) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641205941) (lf 9224317882944665042980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1270064576834273307) (lf 6862900443329807499280) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325083) (lf 7896026211044618059816) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 747675612864430092) (lf 14564368585) (lf 14564368585)) (lf 139105067245757)) (node (node (lf 1315079681447624741) (lf 7600833261072361553944) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564833) (lf 9150566947541339553850) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 909818393724010510) (lf 8523604055) (lf 8523604055)) (lf 3227927)))) (node (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 7379517368183718068248) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11953868503918762827780) (lf 725164211529007112) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1056861) (lf 1107996568537612302) (lf 1056861) (lf 1056861))) (node (node (lf 17043571204103) (lf 3318163) (lf 17043571204103) (lf 17043571204103)) (node (lf 7583703081) (lf 6862972507520915324956) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 91270270894106) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366860) (lf 7453286331179692605466) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 954862087519273092) (lf 981891931351760920) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 135801968418967) (lf 7379535385880762466334) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206611) (lf 747674513084350472) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 135253487566922) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10478164998020239958028) (lf 8043744265628499492880) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 9372062974519473537064) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 882796795825520652) (lf 138003542139083) (lf 138003542139083)) (lf 2105473))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 8043681219631762702360) (lf 12550791341) (lf 12550791341)) (node (lf 598023) (lf 725164211797442572) (lf 598023) (lf 598023)) (node (lf 2105553) (lf 9002704744784033169430) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 3482023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168229171789875) (lf 9150422815860589019164) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232104534031) (lf 909817295487451172) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161132188794928) (lf 9224470999834437779482) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782145171) (lf 981891932693938220) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825541145) (lf 9298059819944828796958) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 9002704737087451774984) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979483) (lf 9003074055346641010738) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696838159) (lf 7379409281792660979736) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341879) (lf 9150485876150976970798) (lf 8523341879) (lf 8523341879)) (node (lf 9224362949183415074970) (lf 9003074034455920082956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 3522881) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 9298122867041077215256) (lf 15906218149) (lf 15906218149)) (node (lf 14564270217) (lf 1157559254048997388) (lf 14564270217) (lf 14564270217)) (node (lf 15369543845) (lf 7748434234160559046678) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252850316) (lf 3162491) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608782372) (lf 9298140883638609985564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448521) (lf 141303083221100) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 7453367401470543560740) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232283) (lf 7895990182247599030312) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 135251071401992) (lf 1777753) (lf 1777753)) (lf 1135045111048782010)) (node (node (lf 1318945) (lf 7527028270378879615000) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9150485880549023481910) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 9002704740385986658318) (lf 14832853149) (lf 14832853149)) (lf 3293453))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 9150296715071022415900) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 135250735906830) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 6567779565245240213530) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990675) (lf 3383707) (lf 12147990675) (lf 12147990675)) (node (lf 16443154597) (lf 7527046288075924013086) (lf 16443154597) (lf 16443154597)) (node (lf 120410819158163) (lf 1098986072023400516) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664330421) (lf 882803394640117810) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194837147) (lf 7895918111459421437968) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845856947) (lf 7600896320263237877800) (lf 16845856947) (lf 16845856947)) (node (lf 14564270233) (lf 7748308127873434304524) (lf 14564270233) (lf 14564270233)) (lf 9445872513900345131196)) (node (node (lf 99517413531813) (lf 6862972505321892069400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 8043744296414825070664) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 135251071451150) (lf 8523603999) (lf 8523603999)) (lf 3424537))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 7895990173451506008088) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1450145) (lf 9298140910026889052236) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 8707664921597154050062) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479126669) (lf 3227987) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226767) (lf 6862945485923151052828) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 141298385469462) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 9002749782979330211866) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12147957893) (lf 878288798419763216) (lf 12147957893) (lf 12147957893)) (node (lf 11437260579666835947542) (lf 7527055295275178770462) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1744981) (lf 1098989370558283850) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 135251876954162) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073868947) (lf 7600833256674315042832) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 7600959370658021179432) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1107970180123934732) (lf 67626206978075) (lf 67626206978075)) (lf 1720445434923532350))) (node (node (node (lf 11074117765) (lf 3424553) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 8043600154838469885976) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 882794046778015752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 9003074035555431710734) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 6863008536317934354460) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 909815645750247450) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734799) (lf 9224173762259030786074) (lf 17114734799) (lf 17114734799))) (node (node (lf 30238247673863) (lf 981891931620196380) (lf 30238247673863) (lf 30238247673863)) (node (lf 7010591510958326464662) (lf 8043618172535514284062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 7231763262812585050120) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836756607064) (lf 1126015366704611410) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 12684861581) (lf 7379400274593406222360) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 7896107278036934131756) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 135251071434764) (lf 138003676356811) (lf 138003676356811)) (lf 2105599))) (node (node (node (lf 13745036271621) (lf 3391797) (lf 13745036271621) (lf 13745036271621)) (node (lf 1523886) (lf 7600977376260437671960) (lf 1523886) (lf 1523886)) (node (lf 1468220762757857286) (lf 1157515273583230988) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1990851) (lf 1107975678353244182) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3277173) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 9150485866255372320796) (lf 102816619585683) (lf 102816619585683)) (node (lf 122609439694991) (lf 135250937389092) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 945847192219435044) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419859607) (lf 981891933365026870) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639129) (lf 8043735266125826129950) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 7748371176069194350600) (lf 135804250415255) (lf 135804250415255)) (node (lf 13946306041455445753914) (lf 1126035159927177284) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 105014032031895) (lf 8043492068447412797464) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 7822320306140008218676) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 6567716508253387145230) (lf 8389369947) (lf 8389369947)) (lf 3416479))) (node (node (node (lf 900812294115631236) (lf 3293509) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577765) (lf 6346391615862070296604) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486237360290627659) (lf 725164211931660302) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081609) (lf 7748515298953851863062) (lf 16712081609) (lf 16712081609))) (node (node (lf 1466515) (lf 3277179) (lf 1466515) (lf 1466515)) (node (lf 12685058227) (lf 6715371534432717832222) (lf 12685058227) (lf 12685058227)) (node (lf 14027432081) (lf 17248993446) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 7748542328248197529636) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1269787) (lf 6641530507245635469328) (lf 1269787) (lf 1269787)) (node (lf 12685107379) (lf 7896017203845363302440) (lf 12685107379) (lf 12685107379)) (node (lf 5973385241) (lf 1107996568134959112) (lf 5973385241) (lf 5973385241)) (lf 68727732019293)) (node (node (lf 1319071) (lf 8855193843688383250456) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 7748371179367729233934) (lf 14832738461) (lf 14832738461)) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3391773) (lf 1089541) (lf 1089541)) (node (lf 100067236446375) (lf 9371729699350954491928) (lf 100067236446375) (lf 100067236446375)) (node (lf 1614019) (lf 88520753422358) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 7748515294555805351950) (lf 14966972575) (lf 14966972575))) (node (node (lf 774704907479523460) (lf 3391829) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226791) (lf 9371702679952213475356) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 945844442500841494) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 882796796765044762) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670941) (lf 878296495538143256) (lf 14295670941) (lf 14295670941)) (node (lf 135802102669479) (lf 7822230222052832739358) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 135254024396882) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775538359) (lf 1062957275339915332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 981886983818403986) (lf 7896026197850478526480) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074925) (lf 9150485872852442087464) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 7453223273088327909388) (lf 67626072694859) (lf 67626072694859)) (lf 17114816759))) (node (node (node (lf 13221798021) (lf 3375405) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 7379535382582227583000) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 1098953083653988360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810649) (lf 6051225692985136201750) (lf 1810649) (lf 1810649))) (node (node (lf 9961593105864873598982) (lf 3244397) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879653521) (lf 7379535384781250838556) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 135250736005146) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17047617742) (lf 7748542322750639390746) (lf 17047617742) (lf 17047617742))) (node (node (lf 47832447049751) (lf 900827138461597726) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 9224011622776840503304) (lf 14832804037) (lf 14832804037)) (node (lf 16712130805) (lf 135256306139252) (lf 16712130805) (lf 16712130805))) (node (node (lf 1302559) (lf 8043483061248158040088) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8707664920497642422284) (lf 120410684874907) (lf 120410684874907)) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 8043708241229526974488) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 4899512329) (lf 882794047046451212) (lf 4899512329) (lf 4899512329)) (node (lf 1876165) (lf 945847191279910934) (lf 1876165) (lf 1876165))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376486105234) (lf 7896134290838605381660) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1712209) (lf 141299190906930) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 1125991177314582564) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573015638421454856) (lf 981896882039767116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 9298140884738121613342) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 9224110701968642834440) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067229371) (lf 9224471026222716846154) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 105014031999119) (lf 9371657641756916432920) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 7896161325630509187124) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 9002686725987477143566) (lf 6241820701) (lf 6241820701)) (lf 3547567))) (node (node (node (lf 15944059559941) (lf 3490121) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 7379409283991684235292) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 801729253887852558) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549839560) (lf 1107996569074483222) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 16443154611) (lf 7600815249972386922526) (lf 16443154611) (lf 16443154611)) (node (lf 1728595) (lf 909824992068845618) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 9224281854147646013476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738740763) (lf 7895909104260166680592) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393243) (lf 7379517376979811090472) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 1108019657879486472) (lf 14564384969) (lf 14564384969)) (lf 114852675792889672121417788)) (node (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 8043735281518988918842) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9224110705267177717774) (lf 6376087631) (lf 6376087631)) (lf 3490065)))) (node (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7822230218754297856024) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 725156514947497992) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 9224254820455253835790) (lf 778321) (lf 778321))) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703017) (lf 8043555121041219354652) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 1125988427595989014) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1098969578879221786) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519273106) (lf 900827138058944536) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 135802505322675) (lf 7379517371482252951582) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307530437) (lf 137455463571578) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421687) (lf 945866983562952778) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 51129237069837) (lf 7822320286348798918672) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 7896161319033439420456) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 1107975677682155532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783967))) (node (node (node (lf 1543626759) (lf 3506477) (lf 1543626759) (lf 1543626759)) (node (lf 11879653513) (lf 7600959361861928157208) (lf 11879653513) (lf 11879653513)) (node (lf 647241) (lf 1125988426656464904) (lf 647241) (lf 647241)) (node (lf 1777873) (lf 7453178242589612261398) (lf 1777873) (lf 1777873))) (node (node (lf 95668115996815) (lf 3375473) (lf 95668115996815) (lf 95668115996815)) (node (lf 32439284441139) (lf 7896044218846057807900) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 141298385584164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 9224281848650087874586) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 900827139132686376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639543) (lf 7896107270340352737310) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 6051225685288554807304) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 1107993272418598962) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696870927) (lf 6641539518842936737816) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 7822320302841473335342) (lf 8523341883) (lf 8523341883)) (node (lf 8191345281055680184474) (lf 1107993269868462092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227907))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906250925) (lf 7896161310237346398232) (lf 15906250925) (lf 15906250925)) (node (lf 14564270277) (lf 1157540562351046668) (lf 14564270277) (lf 14564270277)) (node (lf 15906676901) (lf 1125991176375058454) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3473785) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834789) (lf 8043744272225569259548) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 115459862306898) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 8707664933691781955620) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893321) (lf 1117012567442522202) (lf 10268893321) (lf 10268893321)) (node (lf 9150418326558640242840) (lf 6715398561528040243240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108004270019068054) (lf 945847190340386824) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1144052860663513306)) (node (node (lf 8191210140627843104918) (lf 6715371531134182948888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 7822320307239519846454) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 747682210068512782) (lf 14832853205) (lf 14832853205)) (lf 3326217))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 42333143965709) (lf 42333143965709)) (node (lf 1360121175547961358) (lf 7895918118056491204636) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1679437) (lf 945844441963970574) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 1108015260772433942) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10537345171) (lf 3506557) (lf 10537345171) (lf 10537345171)) (node (lf 12685058213) (lf 9150341752166807830558) (lf 12685058213) (lf 12685058213)) (node (lf 185823505580115) (lf 909834887673495620) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 9003074047650059616292) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270064576834289691) (lf 7379409277394614468624) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16845889723) (lf 8043600163634562908200) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 8707502790911056789516) (lf 16711885013) (lf 16711885013)) (lf 139105067180253)) (node (node (lf 1315075283132653572) (lf 7895981166252251250712) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105535) (lf 9298140900131284402234) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 945847190743040014) (lf 6376054815) (lf 6376054815)) (lf 3277079)))) (node (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 7527091320773662916632) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459208065542299652) (lf 738678858701897736) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056857) (lf 8707809036785230168078) (lf 1056857) (lf 1056857))) (node (node (lf 25839664226311) (lf 3375457) (lf 25839664226311) (lf 25839664226311)) (node (lf 7583703057) (lf 7379481341585722294300) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 141298385502234) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366828) (lf 7748434236359582302234) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7527109338470707314718) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804051) (lf 7453115184498247565320) (lf 14832804051) (lf 14832804051)) (node (lf 1117028513516011702) (lf 1126010968658100298) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10537361549) (lf 5829873772398985314328) (lf 10537361549) (lf 10537361549)) (node (lf 12685107357) (lf 7379535393577343860780) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 909818393589792780) (lf 138003542139035) (lf 138003542139035)) (lf 1056895))) (node (node (node (lf 13745036271623) (lf 3195187) (lf 13745036271623) (lf 13745036271623)) (node (lf 12483674284) (lf 8855337958876459368472) (lf 12483674284) (lf 12483674284)) (node (lf 712783) (lf 693631317086257164) (lf 712783) (lf 712783)) (node (lf 1712289) (lf 1107970180795023382) (lf 1712289) (lf 1712289))) (node (node (lf 113261375897743) (lf 3506545) (lf 113261375897743) (lf 113261375897743)) (node (lf 168229171806259) (lf 9297996768450533867548) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448523) (lf 1157536165915082788) (lf 14027448523) (lf 14027448523)) (node (lf 1974509) (lf 1126035157108604954) (lf 1974509) (lf 1974509))) (node (node (lf 118209782210711) (lf 1116999921515298860) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 7600977379558972555294) (lf 8120639529) (lf 8120639529)) (node (lf 5839151127) (lf 747687707224080392) (lf 5839151127) (lf 5839151127)) (node (lf 69827377979451) (lf 1108019660698058802) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882882575) (lf 7526983234382605828120) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 7896125293534955274286) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956382669815962) (lf 1108015260101345292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443))) (node (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 9371909843336049639448) (lf 12684992653) (lf 12684992653)) (node (lf 972891882211803272) (lf 135250735890444) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712081637) (lf 8707664925995200561174) (lf 16712081637) (lf 16712081637))) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950966136882) (lf 9371927859933582409756) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948559) (lf 134151559610401) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 8707745998485074772004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 7379382255796850196496) (lf 12416393353) (lf 12416393353)) (node (lf 67624193450011) (lf 6715425583125804515368) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 1125991175435534344) (lf 5973401685) (lf 5973401685)) (lf 1144052310303523002)) (node (node (lf 270367) (lf 7600815246673852039192) (lf 270367) (lf 270367)) (node (lf 516145) (lf 8043744286519220420662) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 747687707626733582) (lf 14832804045) (lf 14832804045)) (lf 3326221))) (node (node (node (lf 9887797121270329483268) (lf 3457357) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702671) (lf 9297870667660967264284) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162629) (lf 1125988427059118094) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 7231862351899992031258) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295474323) (lf 3441023) (lf 14295474323) (lf 14295474323)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 135253084872772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 909824992404389938) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 102814874558611) (lf 8043492064049366286352) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001260109979) (lf 7822257249148155150376) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711884953) (lf 8707538819708075819020) (lf 16711884953) (lf 16711884953)) (lf 9445872513900345000124)) (node (node (lf 125905692598437) (lf 7379481339386699038744) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 9150548940839411433544) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 1125991175838187534) (lf 14967070935) (lf 14967070935)) (lf 3473689))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 1026919682362613892) (lf 8043564126041450856472) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105521) (lf 9298276023513268551766) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 1107983374397882382) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552868493) (lf 3277139) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564847) (lf 7379454319987958022172) (lf 1564847) (lf 1564847)) (node (lf 100344237589254090412032012) (lf 801729254424723478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441399271468) (lf 1107975678621679642) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14295670937) (lf 981891930814890000) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 8043564129339985739806) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 1126010968322555978) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040562678857908) (lf 1125997774518566962) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759250) (lf 8043564121643404345360) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124077) (lf 7822320299542938452008) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195859) (lf 747687707492515852) (lf 67626341195859) (lf 67626341195859)) (lf 14093889002893577273406))) (node (node (node (lf 13221601413) (lf 3457321) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 9150404799263056248856) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342661) (lf 909815644542287880) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 1108015260235563022) (lf 1827025) (lf 1827025))) (node (node (lf 9961448981879765196806) (lf 3514795) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879686313) (lf 7379517370382741323804) (lf 11879686313) (lf 11879686313)) (node (lf 130305886822541) (lf 945844442769276954) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734767) (lf 7453367395972985421850) (lf 17114734767) (lf 17114734767))) (node (node (lf 47830433718279) (lf 878294296917508126) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076653869361651925158) (lf 8855274911780210950174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368581) (lf 7453124191697502322696) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710125068344) (lf 1099008062591500396) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14832345229) (lf 7526974227183351070744) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 9150485875051465343020) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1125991175703969804) (lf 122610245001371) (lf 122610245001371)) (lf 2105597))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 22541129293829) (lf 22541129293829)) (node (lf 1417261) (lf 8043699234030272217112) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 91270270779404) (lf 1646665) (lf 1646665)) (node (lf 16242213058) (lf 801732003203792918) (lf 16242213058) (lf 16242213058))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 837769598330101906) (lf 9371846795140289593372) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 13893197967) (lf 1125990077601628196) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1062940782531280932) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386419851410) (lf 981891933633462330) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 8043744273325080887326) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 8707601867903835865096) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702428837122097210) (lf 9002956974950468698186) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 122606218076311) (lf 8855148807692109463576) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 7896107282434980642868) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 7231799294908138962958) (lf 6241869853) (lf 6241869853)) (lf 3449251))) (node (node (node (lf 900812294652502148) (lf 3342661) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577741) (lf 6420178592157042720796) (lf 130304007577741) (lf 130304007577741)) (node (lf 181424653697099) (lf 738678859104550926) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081577) (lf 9002893895968383074326) (lf 16712081577) (lf 16712081577))) (node (node (lf 1728659) (lf 3309947) (lf 1728659) (lf 1728659)) (node (lf 134702859460787) (lf 6862945487022662680606) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948553) (lf 137450094862458) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 8707773020082839044132) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393267) (lf 8043591156435308150824) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 9224281838754483224584) (lf 5973286937) (lf 5973286937)) (lf 68727732019261)) (node (node (lf 1319069) (lf 9150341748868272947224) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 9298059835337991585850) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 8707601871202370748430) (lf 16980353181) (lf 16980353181)) (lf 3375377)))) (node (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 11678318759) (lf 6715425574329711493144) (lf 11678318759) (lf 11678318759)) (node (lf 1663171) (lf 111061479989322) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 8707745986390446866446) (lf 17114587295) (lf 17114587295))) (node (node (lf 918820095555379332) (lf 3424597) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745419407) (lf 6862963500321660567580) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 1062938032812687382) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 909818394529316890) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670917) (lf 878297595049787416) (lf 14295670917) (lf 14295670917)) (node (lf 135802102669463) (lf 7896017198347805163550) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200349672429731908) (lf 1126015366369067090) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204444672215) (lf 1098986072358944836) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952621714) (lf 7379535378184181071888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094074909) (lf 9298059825442386935848) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 7748371178268217606156) (lf 50033349713947) (lf 50033349713947)) (lf 140204578889919))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 7600896311467144855576) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 1098966828892192776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 747682210605383702) (lf 1810641) (lf 1810641))) (node (node (lf 96217938927759) (lf 3309933) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686377) (lf 7527109337371195686940) (lf 16174686377) (lf 16174686377)) (node (lf 8707800064226900869260) (lf 141303754211354) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17047617710) (lf 8707773014585280905242) (lf 17047617710) (lf 17047617710))) (node (node (lf 10256632915856673923078) (lf 963877533244899358) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825655861) (lf 7527172388865490616350) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 6051207670890045292552) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554745) (lf 1126034058402283636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 17044242358287) (lf 6198817661073102192664) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 1107983374263664652) (lf 138003407855771) (lf 138003407855771)) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 9150512885654113337368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 1157532865769537548) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876133) (lf 1062940781591756822) (lf 1876133) (lf 1876133))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620322962) (lf 8043708243428550230044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5436465169) (lf 107763280912452) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7231925407792333471780) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028833030774806) (lf 981897981551394894) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416524441) (lf 9371927861033094037534) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 801732002264268808) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067032763) (lf 1126035160329830474) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122606218043535) (lf 6346436649659320827928) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 9298122882434240004148) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1107967981234864142) (lf 8389369933) (lf 8389369933)) (lf 3383707))) (node (node (node (lf 24740152582149) (lf 3162443) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304812884109) (lf 7526983236581629083676) (lf 130304812884109) (lf 130304812884109)) (node (lf 113263389532354) (lf 882794047180668942) (lf 113263389532354) (lf 113263389532354)) (node (lf 136355549839528) (lf 8707809041183276679190) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 12416622757) (lf 7822176178857304195102) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 945853789087875122) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 8707809048879858073636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270046982769180699) (lf 8043483056850111528976) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325107) (lf 7600878305864728363048) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 9224470989938833129480) (lf 16711885015) (lf 16711885015)) (lf 114852675792886373586534460)) (node (node (lf 29140078370853) (lf 7379472332187444281368) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 8043744288718243676218) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 801732002666921998) (lf 8523604059) (lf 8523604059)) (lf 3522833)))) (node (node (node (node (lf 4630618117) (lf 3490079) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 7896017195049270280216) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336097181701) (lf 725157614459142152) (lf 42336097181701) (lf 42336097181701)) (node (lf 761945) (lf 7748542316153569624078) (lf 761945) (lf 761945))) (node (node (lf 7527046286980976582788) (lf 3539287) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 9297933718055750565916) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 738678859909857306) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 135251071549466) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087250788484) (lf 927848735823216664) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368595) (lf 5239505895649074839560) (lf 14564368595) (lf 14564368595)) (node (lf 140204310192311) (lf 1062960573874798666) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478020867438799962124) (lf 8043708236831480463376) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 8043744278822639026216) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 9224110704167666089996) (lf 121510733439179) (lf 121510733439179)) (lf 17114783935))) (node (node (node (lf 122887) (lf 3522861) (lf 122887) (lf 122887)) (node (lf 12416524425) (lf 7822320290746845429784) (lf 12416524425) (lf 12416524425)) (node (lf 5302198279) (lf 725157614727577612) (lf 5302198279) (lf 5302198279)) (node (lf 2105561) (lf 7748326147769501958166) (lf 2105561) (lf 2105561))) (node (node (lf 113260302041231) (lf 3408241) (lf 113260302041231) (lf 113260302041231)) (node (lf 1378133375436881971) (lf 8043618171436002656284) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1695823) (lf 882795697723179044) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 9003074042152501477402) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985504407) (lf 981891932425502760) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 8043681222930297585694) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 747682209665859592) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 9224254840246463135794) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 6715326495137909162008) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 8707809035685718540300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 3473729) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 8043744270026546003992) (lf 12684992677) (lf 12684992677)) (node (lf 13490495625) (lf 1062938032141598732) (lf 13490495625) (lf 13490495625)) (node (lf 16443547845) (lf 7231925400095752077334) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 8855419025868775440412) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 141301338390610) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 9002812838871671652388) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416393367) (lf 1135026965952036954) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101206) (lf 1062940780652232712) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1144052860663513274)) (node (node (lf 8191210140627843104910) (lf 6862945483724127797272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371806279240076607646) (lf 7896107283534492270646) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 6567734522651896659982) (lf 14832853197) (lf 14832853197)) (lf 3178765))) (node (node (node (lf 42334217707533) (lf 3293515) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702671) (lf 8043492070646436053020) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710789) (lf 1062938032275816462) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1108019658819010582) (lf 1941613) (lf 1941613))) (node (node (lf 12147957907) (lf 3539325) (lf 12147957907) (lf 12147957907)) (node (lf 134702859460773) (lf 6862963501421172195358) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 945863684692525124) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461525) (lf 1108019659758534692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87421711769747) (lf 7526983229984559317008) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 9150404808059149271080) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 6051207673089068548108) (lf 14564368537) (lf 14564368537)) (lf 139104664527037)) (node (node (lf 1315079681179164676) (lf 6641611576436974796824) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1548473) (lf 9371927876426256826426) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 1062940781054885902) (lf 8523604047) (lf 8523604047)) (lf 3375385)))) (node (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 7600878297068635340824) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463588810756) (lf 91270270746632) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056849) (lf 9002956941965119864846) (lf 1056849) (lf 1056849))) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 8043564128240474112028) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 801729254693158938) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 8707664928194223816730) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 17044108140551) (lf 878294296783290396) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322663) (lf 7600896314765679738910) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 8707493781512778776584) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371592886) (lf 1062964971921309778) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12684861595) (lf 6198808653873847435288) (lf 12684861595) (lf 12684861595)) (node (lf 16980091067) (lf 8043618180232095678508) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 945847190608822284) (lf 122610245066955) (lf 122610245066955)) (lf 1056893))) (node (node (node (lf 22541129293831) (lf 3277107) (lf 22541129293831) (lf 22541129293831)) (node (lf 12483674284) (lf 9150485864056349065240) (lf 12483674284) (lf 12483674284)) (node (lf 5839118343) (lf 1157509776025010188) (lf 5839118343) (lf 5839118343)) (node (lf 9445732885817342951584) (lf 9224065673668950442006) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 9371783744745506291740) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300559) (lf 945846092506480676) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974481) (lf 801732004143317028) (lf 1974481) (lf 1974481))) (node (node (lf 819742003801809042) (lf 900827139535339566) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639513) (lf 7896125284738862252062) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 6567779555349635563528) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727731871803) (lf 8707809066472044118084) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 8043708253324154880046) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 5682272792713718054926) (lf 1810525) (lf 1810525)) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 9298140881439586730008) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 141303754096652) (lf 1663051) (lf 1663051)) (node (lf 16175112361) (lf 9002812831175090257942) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674638256168252833928) (lf 3195259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363716799950966136868) (lf 6346436652957855711262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 134151559979124) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 9002893903664964468772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877001) (lf 7526956208386795044880) (lf 14563877001) (lf 14563877001)) (node (lf 67623924949019) (lf 7379508369780556333096) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 7231925392399170682888) (lf 8120901719) (lf 8120901719)) (lf 2072701)) (node (node (lf 270365) (lf 7822176175558769311768) (lf 270365) (lf 270365)) (node (lf 499769) (lf 7822320309438543102010) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 6567779558648170446862) (lf 16980353237) (lf 16980353237)) (lf 3162383))) (node (node (node (lf 9887797121271134789636) (lf 3490125) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12819226791) (lf 9371657643955939688476) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 725164212468531222) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 7453223280784909303834) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670931) (lf 3473791) (lf 14295670931) (lf 14295670931)) (node (lf 1499191) (lf 8043555122140730982430) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1126007669787672644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513076) (lf 945853789423419442) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073885339) (lf 7379454313390888255504) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845856923) (lf 7896044225443127574568) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 6051225687487578062860) (lf 1794139) (lf 1794139)) (lf 9445872513899808129212)) (node (node (lf 125906229469349) (lf 7527055291976643887128) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515697) (lf 9298122893429356281928) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 7231925395697705566222) (lf 14967070927) (lf 14967070927)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p35702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f434f8da0a0530ba46cb90251b0d409e022803b023a3ffc0d78047001a0044007801303c6031c0248307018a406c66389af0322409c0fd8d8b1b2e361c08990250a624042813c03b008a04747ff81af001a0044007801303c6031c0238049060e031480d8cc703220442812c37106221b541674cc7832204747f1855b0aee15ec2be8571023224b45748b3516662ce42e687a1204a2be41c98cc6a04b0fc41f681fb1b1609c421886970859406e0c881af023a406c66489af137640944d883931fca10a41d289cb0ba6066c80fc8110f9220cc1254429936240046c5811b0852108c334901e9fcb0e4c4dd824b10661f24408819b0b9a17442e989c1137a272c21187a71b1631347f28d9aa04b33244dd8191200a26d41c78c5b0752272c3cf85d30336204c3e588f50ed61b7c811c66b1391316e8028c5b054e102c62382231881316e4da87a70f52313c4e589c902361b7c2988c5aa037064477189af203626c41c989bb0322044c12588330f9220440cd85d1137a108c810cd8b0446366a80fc9bd138e19f434f8d90a03b196c104501b8222401615383a103f631166228c4108153b8e0c8811d1fc640142ad85770af615f42b88af9166a2ccc59c83930b9a1e84663c19b101a203c3e287c7113e223c29b850e860f06440d78165023a01240228047018a078c05f8099001e004401d800d060e3b8c046808f198e0cb41f783f708063ff480d89af06920d0c4da89b7071e40247fb823b04c226cc1db8fcf0c36272c16f86db1fe540261c79008a0370cb41a5834f068a0d4c8058ae715ea2b94571823b071e2b841db80f90c362bbc37082de998f02fc0c8808f011a078c04c8fff198e0fc466489af04b208e413f8213201f0f0c1224fef8cc6191a664cfe3201e03dc2bd838f1615331e004819102ca094c12e82591fde40544dd8663198e191c36986c72022046c2b985dd084614ca663ccc71992102a80ac1e91fc618dc205500f9fc603dc07c857b0afa2c2c5998b3906721734370819b05be203c46988469dc70c1c0c881af02ca04740248045008e026400980110076003477183ef1ffa405480750198d9a191a80ac34f124e002a771c191017e02340b280991ffe40541f99013032202347f18ee30aee15ec08c892d15d2404480bc64b0c8d40560c89005202724240054fff82ca02640f281d102ca3fec0b58ffe9dc7191432081911fc618942bb857b03a604645748431011a07ec80886c71dc540460fd83a105f9403e4d7900d86920442805c389065a0d2c1a7834515c62b94804c2b5075e186c16d50078c92191a802c1e91fc618dc2bb857b02322ba4801c3a1054e102a800c64f04113ffe1f9809903a60f4431286030c1a3f8c50380a314993ff60f281d09ff70fcc04c81d3078e0f44312860d1fc63fe651780a313f53fde573834f13713fd640983eb0f9621627f9c5e30f013fc64f48163171d3fbe7f781d1081626bc31b8fe29fdf07940f489ae9ee704447f68f729f5f2c0c0b189b2860f06440d78045017e0034046808f04a6098412e825901ca00341838cbd8c8a002a183c4750026004400680011fde0bfc09787f10f6621c47e6830708d215fc2c78cbd1dc63bcc2068fae997b0dec3ad82cd0f4e178c1768780860f3b0c65e8cbb060d3fbe16782cb06de0dec6638cc91fdd3e3627b8f8d0fe13fbe170840a9fdb15dc7f14feb85d204427f4c64d0c8d3f9e3298646860f0c1c188840a9fcb0874205416383d215ec0b14fe383d2058a7f0c40d00153f7e0f283c703a13f76006800a9fb713d47ecc4691faf21cc4424fd582ea1d1c404889b11cd3f4e1ab827304893f4609787f10f6620f415e4fcf872e3eda7e6c40f00153f2e46587e28a77103c7d34473881e11ca29bc53b0a6e18827e4c64f0c8d3f1e208800a9f8b039c0054fc38daa191a7e0c8fb10993efe1bd82449f7b1e343904fbb8f1a1ab23c5c79d0bee1e2a7dcc79d0f153ede3cf85d307d6066c4298fb591de20327d9c7a30d723ec61f588b91176215a3d7c7af10dd3ebe29085008f7705d440387bb10ea11aa7d6c88511c7232c4714fab84b202327d4c6d10c8d3e9e072800a912723ec449488989ea1efe44486e90f7e231a77cc2c7059e1b4436a82e91df122ae46e88aa9f4b193c7d247af8f5e22ac3434fa585f6082230dc845108e1f143e38853101e0fac30d819a8feb22cc3fa4fa38c7618c400580211f43006c25a4f758d9e3dd27cfc37b0ead3e767b4846a8f6b1ed40014f9b9ece20123dec0030f7e1ef27ccc1af02ea02b44018f9791c21f827cac4111f271b4c3234f918052002a7c7c8691f1b23844414873919621ca411c01903f11f0e3e188229f17103c013849708653e2642f88809eb3000c7ac81f89f0f1b7c36e8f8585763de427a4f83913622227c0c8b3110d3dfe070800a9efb125434d4f7b89ee0af47bcc889113621027bbc02700153dd63d487a508060fd438c871b0a960c927b9c02902313db60738f6c9ee320ec40cc8dd10313dbe16b82ba8faf23743eb4f6d8056148408c483f916620fa7b5c4691ed3000c4398f6791961ed27b2c01903e93d8e7af841c90ef226c43b4f6188ee11a27afc86f10bf237442f4f5d81a202e27adc1f700063d6640c88dd0f593d5e47088689eab1c6418d85509ea71eac3d282830d5d134e269829b0d71) (ReplayFast.packedGroup 6 0xec008800f0026078c0628047009205941838af903a22674484800d207b03f4005503b875a0f2c1e989b7139a40e63ce8830a03706bc022803b0022003c00981e3018a011c0248165060e2be40e8899d20362424006903781f6002a127c5c90cfa093a81ac625099540ce3318432a03706bc022803b0022003c00981e3018e0314023804902ca0c1c57c81d1136a26ec4d7899d001a406c1c183a7075606944d889cb091626f48198423084a270410486e31b2619ac38350339b16198c10448358ab615e42b989c913820ce437085cb0e49122e2e7867f049f093c245883510ff229c43f501b83c6031402281af060e00ec008800f0026011c024816515f207444da901b133a079c4dd89af023a02fc006840b054e0abc15089b1138e3ebc1c687a3014626fc4169021035616fc2f085e50bce27044de89cb0dc619fc127876f106622ec479502183ce069c810482d8f460e340078011000217a42ff860b138a27341df9031025e1fc43d9880302de1d041258789204e20b2818c32f20570fac7dc902990a2409e47d88f8a043136c4da863f0ab615e42b989c9022e270419c80e70dc21c9404885c1138a11b42da501b802200043cd87a50f4e1ea44e689cb13920e4436f833905be21143e2885307d60ed41dd816f025e200c805c8e10fe140163cd87a50f4e1ea44e689cb13920efc7fdc39106723b8e36f8c4283a300ec008800f0026078c0628047008a01240b281af060e2be408e809903ca07440e983cd07a20f547fd83ad0c4a189c30689a11676331c3ce8831165e3b8c7ffc9fd014628d27f9c21304713bce779858f1dd93b8e07d803b001a36a67f0845c90630e1419782b507d620c416d4cc991de2112663ca0d0146294a59dc9f90146287a597c9f70146284a4d0c9a1014626a257cc11d013207a47f1855b0c4a18b431b85770af615f40e98ae916662ce453687a102022c2c3708339076e1c942e485cb165e2cec1d5840b03560eb40458af9071a310e16f83eb1063211447788528e4b1e84289888d0c371f144678726876f0a9c57c838d05be211c3e3883104950c1e0d78165023a011402380c503c602640078011060e1ce4392832d07de0fdc7fe8c43135e0d241a189b5136e0e3c8048ff707020acc16d88470c361f1c1db88311366092c62dc23b1361310e1fb83ef065a0d2c1a7834520162b9c5728ae307020e3c15982db108e186c3e383b710622b84125892d84762b7a392c307035e04740248045008e031406381e3017e004c0078011007600347ff8725135e24b44dd87390322004c0078011001a316c1f68cc71b52310c6c58cc90cd6044c4e089c901ca3b8c36d82fc9b53331c1fa83ed0e7206440fd82e913623fcc0898cc91b52366c1af89b91f6f0f0c1e28212998f0fd41f687390322046c8108cc92055316e009800f0022316c66382e507320bd44dc835f1b11331e8028cc698b70644009800f00220034088811b01ca039c2828c5b1f6e36246c7835f0b22400627a8fe582ea2214402c8cb10093ede12b900098b7064462d8cc79fca26c2496c03b008a04747ff81af00920034008800f002602fc0f180c7008e0c1c39289bb135e031449683f507da0eb40c88cc70cd219ac4e389c90f46404c07280ff13823b8c04686db20213b8e2b185cd0a26223444787c50f8e233c407872b07be066a664c3f507da14b429890290efa0e5c4e54cc7921206444da811102360e3c07385732052023c7f785dd0a6619ac37589c913960ce47db492d807601147ff80491376011c4d78191017e004c008800d125a331c0c88cc907420232664c73903223324153808c999324240c881650cc632e477181131f1610cc07280e7094a0e046644cb9997232dc2054ee383223b7e211808e999316ec4dc816b1389331e0c88faa925b011402489bb008e26bc05f8013002200347d5811102360394046808f054e108c65c8cb71d9e102c1af839b13711c9639c8191023a3f8c664855b0c5a18dc2bb857b0afa3b8c08c892d15d22ccc59c83ed198e17343d084291b2e3b7c36d8513111a1f1446787249dbf1df476f86dd1675365e3268430885307ec0464307832206bc0b2811d0092011402380c5018e078c04c8013001e0044006830708520fbc1fb84031ffa365c4d789bb069226d41c79021043e406c6c55021936a0e3c0c88d9b203740a408d4d9786960d3c1a2900b15ce365c10182111b0d365e80d8d971b0d406e103865b1b36365e11d820c88530c1c0c881af023a01240228047018a031c0f18013001e004401d800d1ffe406c1f683f5204e33244d789bb1b2e26c42148ff38726002407280ff138217340cd880f10221f1c3e4888f1066093c7f982fd0cd61b6c4e485630a253fce0ff82fb044619dc6cd84330cd23fcc4e3867b1395365e81081fb1b2e40c46c35021835e04746649021137540c61ba827f048940864da838f07ea0fb40c8811b20524082815c2231b1540a629684230a6226f42e8819b10221f2443e848b0cee1e044e586790cd2271a813c00d00760044007801303c6031c0628047008a0124183811d1ffe406c1f68191035e331c4d789bb204e044481481910222044c8158d8b205f14c417e502b83fe088c815502d872614b421189bd0ba2066c40887c91066093c33b867f0f02272a815c9b11b36108c33489bd138e)) (q (ReplayFast.packedGroup 6 0xfd41f683ad049607940e8811d0092011406281e30132003c5418b7d16d618345b981d296d70f541e883cd078e0eb45b54b7d934a290c5168a1b0f3a0e240cb880b101a1f3c3e2884d10a60fac19a8301147e0d8c39c87410e7a28ec52086f10bb21df25b9cb7301c615cc006811296e7136c31f800d01c606342ea811296d7078c59d8fff198e3fe44d0879d0712065c40687c510a60fac19a8b698cd6293c0518a089507247c1e883cd078e092c02280c50132003c0088a830c1a2da2447c88f14852da608e81e503a62d9e0068aeb81c60442541c1e316763fe44d08b2f065e402248fc24b03ca04740248045008e031406381e30132004c0078011001a3ff40ec86290c061824306860f123e05dc0bc8a8315d627ac4f189e10f3a144408689de95d70e8c205811d05423ffc5b3866b15d60b0438c822506552d9e335819d0e3e365410e8da494bf0b3c77c86cb0daa1d0439e877d14bd2a0e5418b639216002a56fc32b158b1b441664a83958a078c5418fff105e2b7c43e4a8383c619ac54182a1165e3fe44168b3b15be2bae1948cbd0e312b7e65e82cc9507067c205491f823a02640f281d90c1e182430186290c4617a412581d1008a011c06381e30026003c48f8a83133e27ac4f189e10f3a171c288819913be202c40687cf0f8a226444f86210a6e157c2ca89e70e721d0439d86f513ae27a41cc877c958b1e744e3866b14852a0e008800f018a011408e81d10496247c54180991ffa07940ec860315892b1e0ff8432958b038c0c64a8da04e202a541c09903ca0764306862903c60e6420582a7054226845308a818726407c0cb4a6193da028c4f9491f823a02647fe80e3123d271e3ce87a114c1248e3e688a8923f0034125811091a31bbc3be488f8f3a20ba43ec20b064920be50d8a11105a28b2125c1e5035a074408e8049008e031406381e30132004c007801100760034125832d07de0d2c1a7834506a63ff40ec85e90c06182430780e310fa20bc0bc8103111e23444168b7516e614445b848d196fe2e042888b7c911f2d9c5b1851116c920be023887d105e063243ec79d0f422e6a417c35703a2011402380c5018e078c007800d105e21f40cb8a8d15022a0c1dd903090fb0044000880d101e1f143e38853108e0fac43e82db06063f4243ecb6b07762d72417c82f123e002a419c7c711a120be1c78b6716d22d942e3855f0fe30664183c621101a23bc44f424b83ca04747f1855b0c4a18b431b85770af615f42b881d303b2038c1d683c7079a0f441ea824b02f604043f88803060e1e743d08c00860f20bc2e08307178e20c45eb482f979220c45ec480397f22f145ea87a110611fc65f287a117be2f845f185118b820c1a125c3ad04962de45c68b6d150e0e243d083350a1f3fd40cb424b82320eb42878923154e2b1c5628aad0f3a0cd428881fb15220e1c1f5824b10a61ece477882e8a23365c38f8ee08a1f0fc42888197101a203c40887c50f8e1f2444f888f10663fcc0fd87b30b9a143c1258ba5174e1e8429b47b384962e8a288c3f107da0f7c1c4839707262f7c5f28be7173a173439281fb0db608e417e90250ef9121e2df85db0bc227144e083078bd6410a0e8c1e3018a011c0228049035e0c1c0e88099023a05941f78ffd0a2226bc1a889c9000200441a489b5068626dc3d0882d02de200c3d987f10262157c29a8ff7137624244ce840308020fdc19680bf001a121c12786db0dc21b7c4e089cb0bc215cc07e87810efa06ac3a6874f0a0614cc1308423012120b61d78830890f011c02281af060e074404c811d02ca0fbc7fe8511135e0d444e48349136a26741fb832d00260034000838d070a26c40b783cf100626f43d987f10262157c30d89c10dc2121a30dc909207914461fb832d02ca004c008834b069e0d4c5318ae315ea040c57786e10ac6093c1c68adf079e2bac243c5c90e49093e3d082df0c3621120e8c1af008a00ec008800f0026078c0628047009205941838af903a200344ce824f07c703ec80943d78cd21aba1e7c1e70bca022c0d5424f80760044007801303c6031c0628047008a01240b281af060e2be40e889bb023a406c4da887b1f5e028c4df83f507da26740f389af017e00341e789b1071a19a44e3882d204206ac2f085e51382093c4de43cfa0360fb40d7804500760044007801303c6031c0628047009205941838af903a226740f3903f13820f3c0d585bf0bb617942f389c5137a272c1f1879f0dc640ec39f876b11e223cc3e387c9111e21f4288858f090d0f3e0d7804503a200ec008800f0026078c06380c5008e01240b2830715f240fc4e089bb023a406c43d8faf014626fc26d83f5133a079c00081a7011626f42e483e320760d5c1e789cd07ae1e7417f812f0fe21ecc40181710bde410c4e1856d0c0a18fa821c55d09de18842879041913e2236477888c879f136c1fa83ad079e182c4db863f106215e43d089c8a0770eb400089b902de0f0c1e48803136e27343d9832f0f3a1fc41f5813110b215742f988a58f962294310487b878a40ec4dc43e38b92406c1d681d100760044007801303c6031c0628047008a01240b281af060e2be408e800107c60e144dc816f07920f1440189cd1f5e1ecc05187f1026215742f98621113a227c3e787c511f221ec3c384870b261eea81fc1af008a) (q (ReplayFast.packedGroup 6 0x4740718113030e0f144fc8429885226fa10ec40d09b617fc10e884d0c7e11b42b98432911f223c04b81fd02ee012402280bf0026004401d800d01c6044c4f48a01030e0a8400780e3002600341cc8fe11479280608e8429137e038c5008112947b3134627840a947718a4315840a945b108c2ee84ac9403038c4fcc4db0ae636a24f4c08d011e0a9c0fd83a1084632e2447c09703fa2d9a0bdc4db02f510a605180a11f5d08762ea85d70865072e27085ff02f711b4265409783fa05dc0e8811d0092011406281e3017e004c0078011001a025c10e89bb013e06ec4fe842901fe05ec0e544298342165450889a501ca10a408d459587a60f141e5888e88530e3c0cb880d0f8a214c15081ff10fa14b42988a1b065e3f3c1f58a410f361e8c1d487810d1e28f210ec429043a025c0e880bf0132004c007801100760034073859513d2360c4fc8a2d07a604743358455147618142a849e987e2023404781fb047239f4334849713d20a343574595885208740fe817703a20114009800f002200ec0068a0113f21654516c2131b0128061f880bf011a023c0fd82391cfa125c73f84b904fe26fe4df809f1401226642983ea885308741fa83f303fa0744009800f001a046c2b984291b0614b4335889909b6290a468c7410f0d22660e8800f085207f461e821d008a03144688595851a3602214c00d03fa046c0088013017e07440478423145908760e880bf001e00440068899085216540468d7f18760872214cc99085230fa44cc011001e004c0e8800d017e068415381ff03fa046c211808f187630fc6bf8257081507fe6518e7d1b0632840ff409783fa05dc0e88049008a03140f1800f0022025c1d683ed07ea22644dd809f13fa0f4c1e283cb16fa223a52fc0010a7a111244cc09707ea0fcc0fe81d1017e004c007803b001a044c2b9889909b626846c1852d0cd6290e31f860b0c0a27e451dc71f1b0927e66c2831f1b01268626d81130ae63b7c22e489983fa003408989f9012e05dc0e88045018a004c0078011147635fc6c181fb05f60a1c1fa83ed03c62684530902d013e226251dc113017e3b7c2148e7c945b3eac73e49f983fa003408849e989b6182c265491f825a287a468c3ad03c62684597838f032e20343e2885307d60ce45b4409783fa07440248045018a078c0078011001a025c4d28111150227bc0fd8c990b29025e0fe81d10026003c008800d012e0442426c4db0995025e05f8113012e30ec61f8d7f043b0bd4205821d1b0108b64db809f13f1025e04b884d1931025e2ca822d012d22660508a00909b328c0fd8423012d08b62118e7d19420bd4116840a8b2b07ec64b900283ff09a420541fd82ee074408e80490132004c0078011007600347f186250c6a15dc2bd81ff03fa038c2ca884d001516560718335078a061a29bc4fd09fe1b4c2dc41fd8396047405f817b1ee6068400481fd08623eac6c141ff807604747f1857b0aee18dc31a862d0c4a07a40bb81d1009202fc04c8013001e004400681ff01c60464801808d0a6e0a8419a81890b2a213620784ca8b2b004c0078011001a08b46c58431085a194c23684b08a6f3f8c2bb80e3023214dc80a41ff9fc615ec2bb863703d202fc0ff424b81c6061a0bdc42902f507fe12581fe8a6f0e640c34335866a028c0508b02866b2cc404f8bb2839739f420681ca84973f8c2bd8577001203dc0d082a7202a072c13481fd0862360a0ffc119200602340bd41cb9b2e39f20d0c08d1afe40746c1417b9afe360c0ff8179881a10c20bbc1d1023a01240228047018a031c0f180990026003c008803b001a0794125817b065a0fbc7fe81d90bd2180c304860f034205e40bb81cb13d6278c4eb879d076a1d0419a834113a60e141ebc78706c740a41f5433593d61e744f0851113be2754416810d13a5072e0f183490686223c00586270c4a103422e41a1823a02640f283ef03b2183c30486030c4617a420183f703c606844cf89eb13c627843ce85c70a2206644ef880b101a1f3c3e28899113e188429b855f0b2a279c39c873b11a227a20d0c11d01320fbc7fe80e3201905ee12581e5023a01140238099001a247c1e8836302f6242c4e880a313ba18340e98177001505ee1b1891f07aa0f441e683c707ea0fb41d6824b03ca04740248045018a031c0f18099002600440e5860d03a605dc0bd83d7148628b450d888f14761e743a085ef0342213431f855b167628fc19a8a5f0f0e23e43e78851119a0fac39383870db640444f74b3b8aea15bc51b8511147121362f7879d09ba28f43c488f90f9e22d435c41cb86c6247c1ea83d1079a0f1c12581d10092011406281e3002600440068b3b1ffe331c7fc879d105a2cbc4268609039619ac38f80fb158f3f84755484d808a092c48f83d10022078c06283c71ff20f3459d83d5198e1e744168b2f00923ffc1b183f503ca047404c8013001e00340e98177109a15b42bc871f033a36540fd823c909b19ac4268ac709c22a0a563ccbd0e352a0e086819d1b6a36542068ac6909b068431f4363923e0f541e883cd078e0fd41d6824b03ca07440248045008e03140f1800f150627644cf89eb13ae27544e8879d0712028c0cb89dd1016203430684db0f9e1f14426885307d60cd418089e706c615e43a0873d0c7e278c2ec89e89507247c1ea83cd078e) (ReplayFast.packedGroup 6 0x1576510812d14a90ede15083a303ce047420583d3078a19ac4e3855d0abe294c5178a4f021a29242b18425149a176c2fe863f09c20edc522455d8746079c150840b07a60f141e5866b138e17a426d832f021a143c52c8a5d1462295452b85630849143e0968a210a222892214c1bd013e04740f18429121e0d8c502810d14061574287879b0f4e1ea45058a090f0f1b742e585bf8c424104289450f89b60cbc50385110f4219ac50444258f3a17043a083358c420cd43c343b78b9218847dc8335a04e2272197c1e70f8907fe006803b0022003c00980c7018a011c022804902ee025c0cb81d1023a078c04c8335037606f405083b70542143c2ad86370ada15e42b985bf0bd207fc1dd8537001210920ffc2a103ce1fc45118a5914aa0cbc3d086e1105a093c518838303fd1fc60968a2714421e8419c86e10a221c9451285c90f17072c50e45e9823a245c52583bb123d16fe08e89110bd1143e150811d0f1616fc26d866b0abe143c1e5820b07760cac32286ab0e31157e302855f0f6f10442a8450f83ce143c5118a590f4220b4518839d078a1f3c205450f825a289c3db850f0f9f1e9438f8caf033a317a287c1e708160f4c1e28a2b1432143c51287c58bb627a23dbc3390f420e0c1d583eb1452214c36f87c5108a0b7a2dfc2a103ce245c1dd8a1f065e1edc3358a4f0f4220b4517839d08161e9c2df8a508f6f0f4c1e28a53207228ba3c5c11d1222284c2af85e9942e04b450783bb87960eea2afc6050aa2155c3678fee876f027c08e81e3013210a44fb83b70ab615b42bc8573140a282450187a106721b842888725140e17240e589fe876f136c04f890f037a06ec0f1866b14121e8419c8363140a04b4116855f076e1e9c50585bf87223b8a1dbc1e7076e18fa2afc5db0bc2281c2888a02876f0ce43d085ff0c16281c506850f13f614dc15383b713d9143e19c87a10b7d0d8e1d687a50f561aba19ac00d007600440078013018e03140238045009205dc04b819703a204740f18909136a0cd413982a110f60eec4db9023012e079c0bb8045018a078c00880010f420ce44168363137202b41ce87e308161edc3d387f3139604c41c886df0abe093a1ddc20b10fa0cac3318fa886c70ce43d081e7105a26e41ce840b0f4a1e9c4e689cb07760e441b1878a866b04740f180bf08523ebc4da900503ce19ac4e48339066a156c312862d0ae620d408b89c11396038c37083ab03561c9481085c9090f0f3c4de433583ce26d4802866b13921e8426d8909075a270c19a850f090e18fa287c3390f4217a42ff860b138a27341df850f0a6e26e42dfc3850e820f5a29bc1e7073a0f0c205450f877e0ce43d082a713620ede1c6902a875b136c0f386050c7e11742f085e520650cd64da81e7200a19ac4e487a10672136c4e1855f066a270437087250a2216fc4f489c4866b136c0f385e10c7e182c38f80fd158e06747f08db4832f04740f18fe302c6040408180f50ab6189431686350afa15c40cb809f03760cd4150850f084a0eb41db832f06722f6a212c3cb04162b7c43e43b7875a0edc21287a117fa04b45ed450f873a0f1480a44259062200c1c28bdb0dc2310a1dbcbd1025a2f821d6cbc1025a2f1a19ac1e3066a2ed45db893f17522eec37083390f421c9428885c917722ec42368199033a12c425686530861066629b85b4832f04747f185710afa040c080816303222cd45998af916162ce4370819f06721e841db8511202a2cdc1d6817f16360e14621409782ee07440248045008e03140f1800f012e0cb40cb819913b22ba4543834b06a606ec5af87cf171906661968349069e0d4450889bb134a1fc451f4197812e0cb40bb81d1008a011c06281e30026003c008803b001a06640cb89af133e027c0dd80a113a2277416d850f07120e4c4eb823b139d0b6e3ce86ab13d5065e2018401065a078c05f80990af60d2c1a28353032e06ec05082db09b61094071818908ba193410e4425884a35fc6c1880b8cb6081a212c4030802023c2128e7d0f8f193c103442589b6109425282070c7e182c302871f1d0d0b6e5b08b930f9e2a220cbca6315c62bd4572838f0f42065c406880f0f8a1f1c429884707d60c0c16d47f183761f3e1c787a10a1d087e05180a11365066604b834f0692074405f8013001e00440068aeb023606640478d7f043e36020ccc423046239f204bc17703a204740248045008e031c0f1800f0076025c0cc89d915d22a1c7f181bd0ab615dc2be8b87171a17343d087f08333025c0bb81d1023a011402381e3017e0264009800f002200ec0068163135e027c0dd81bd014227440cc89dc83ff0f1420541a18d8e191a0ccc11d02c6267c4d781a10332038c5b14199987630fc6bf8d83187a196c1038205043a0bd414f89e30816171c1e983c5033227ac4eb880b0e821f3c47c8786834304740b181ff0342038c4d041ff89b60fcc1fa83cb13aa04b44f0856d0c0a18fc22e84cb0c9a14b47c541a1823a058c4cf81a1111e275c1c4819710161f3c47c8a0101ce0234047829f03fe0e842528497147616d44f186a90d5627944f587a311a1280608e81631341223e11d808c83fb108c22e41a182360684047829f084607fa04bc049008a00340fe8097111e24544fcc0e3001527a62ff863e911f07f4006809702ee223c01d80450092)))) (q (q (ReplayFast.packedGroup 6 0x53a45cc8f51027229c409488f8d8a191a443c6cb0c8d21ee32b86469097212c56e8abf02da29fa425c84b165a05a45fb48658cb219441384853884612d2425c16b02ce2d3a3ffc35f1ef51f2e015800a8e571ffc3e588d70e5510c632d8430908f0e5c422c5d3106b077c0cd483183c2174c3f848279176209a392c1e10e4920be1f5815110aa1fee46987fa905b008c4fc482b90aa0faa40ac1e102a6033c406c7fb11a61fa2401c8fb1095200646b87f3914e1ffa09cc1391fc51fc61cb819a8fdf039c27f432f8dbe0cba3f5c2150ce91f463e581e10ffe054a3e7c6510d391f3631087c98ff6234c45047c58f921faa082c0f702091e6e47d88148f1710343c3c653076d066601581988e4b054c2ae819a8e0f13cc7bc82b88e030384370c01d00151aee0aa80e102850eee20683ba8c37002c07185b6845b08b420f4105820a002a2f4c659040d0eee29883ba8bcb115c21745c9884216fe11681f68b2b08a42bdc281041d158e3e687ee8abf107411681f48abb203447787f88a231f2445c450f803609c2245c7070c821c02243c01b001510a600f800a884b03fc087800a87c71f3441543bb8cae0ede0158432875b039c1cac02300150e36044800a870703a400543638026107219cc29d09ae1aea197c3910edd0cae47788ec860f006421082db90ce093e3e181f8845b208410fc89b10c9080e364864683fb1f34400405780ae002a0e8c6d506fa03bc16741cb89ee06f6001888711661ee20ddc37d030d065e46e87d082f703c400541778b1a13d2086c7a50c1618fa081c2a703f608e207ac0f507160e1c54b40f5951e0e5455e40c787d61ca44198854818b13840fe4097860e066a024c4db1b51011e0248045008e031406381e30132004c008803b001a05dc04b80f5065a100c081810d135e276404f80a113a2277416d817b13be0cac2ad856d0af227844f3812d0a2227544f1834113a61b8439285c90396276a0bdc90b2079043608183f7065a078c05f809906920d0c1a8810d032e02840dd8915143628d45088a3f025a1e8451c882f02fa06f451b85630dc2093c1c6839113de29041e785e702f506f6302840303ce17842b5817b09b218fa0bdc3f703ce05ec0d541bb86a20d0c1a4832d023a06ec0de81d10406157450b8a590ac61b84127838d13ea0e1411d8a30840715b42af41d186a20d0c1a4832d1426287c5278a490f42158c370882d049e28bc1c6823b13e506f629a812d0aba287c5078a270ac61b8439287a10b921e2c28741bb823a15cc0dd81bd0abe246481e41bd922e40f20ddc343025a244c81e419786a20d0c1a4832d03c626d44db89c90f4220b47fb861b1382158c370824f071a316a0bec17d001505ee11d8090821b0d0c081821f045a26fc086809f025a27f44878a050ada0d8a086c103043e26fc1a1822d06a20d2420183f7065a078c4dd89b513921e844168ff70c3627042b186e1049e0e344d8810d0ada270c2888725138a17240bf8486821b136c48483ad065e270c28889c48207100c19681e306960d3c1a28353021a05ec0de80a1032e2d7c5b68b8d0f4220b45bc8103170e158c370824f071a08ec5a8419786a60d141a7834b08060cb408e857b0206065c26d832f0376074430287b7040507465b28b99172a2e5c3d085630dc217042df41bb825a2dd45ae8b7116ee17042b186e10e49065e1968b9316c22dbc5c887a10ac61b84416824f16f60e3411d8b5282f70d4c1a2834f06960cb45718ae515ea1e8441681031fee2bbc2b186e1049e0e34496410d821a2ba404f8b56821b04340f1857b020605ec04f8b55126604b41018b5a82f7136c197892715ea2bbc57982030f421444578410d821a027c0508b58821b2b840518aec81eb025c0bb81d10092011402380c5018e078c04c8013001e004401d800d021a03d44d7809f037602844e889dd02f6242c81b417b823a274c0bd879b0f4e1ea47f88ffb13cd05ee4e989d905b6065c4ef832b0ab618942b6857913c2279c28883390dc2278c39285c902f6276a195c9df09b6242c197820313c614444f0419793b215cc0cb420389b6079c302863f08ba17940ccc64d0865065e4ec84db03ce04742f0863f0c0a278409689d50796065c205829f040606640ce8d8b0a4214f46c741999cfa148429e8e80832f27641c183a70756080c4e78ff10916276c211819f1cf903d60f3811d03c63f8c0b18101020603d42ad86250c5a18dc2be857115d224d45af8b87171a2e2404f80a10dc21e8419c812d0a222d5c5c2872516da2e2c2e585c907962e3c5c183ab08da102c0cc829f0d5609ec0ce820306560c946c986cb0e31043604b81770092011402380c5018e078c009800f002200ec0068197021a24544dd809f037627f481b82a103ce28442ca83b708161e6c3d387a914823fec51f43b7873a07fe1d38242821b003401d8011001e004c06380c5008e01140248177012e065c0f381d103c602640ff83a307c606ec0de80a1021a156c31b856d0af215cc1db82a10bd2102c1e983c507961c7c2ae842914ba28c421283bb14ad10a61e983cb0e3e271c28783bb81f6072c5418ac6876f027c4879036821b02840de81bb023a078c21483b70f361e9c3d4810d0776157c5278a511492158c3c343bb8f521e941fa811d0f8a082c1dd832b0c8a1c623e2c7a90f9d) (ReplayFast.packedGroup 6 0xae2502c85f0005280e10a8210940300bc3e049fb82661fd41fa49f78f7a210415c49f58f8221e423349f3838602d24f7c343065127b628886b893cf0db44f349eb8cb623724f4c4e501b9279e1bb840a93cb15f408b49e385ea08224f0c74b0c8d233e467832b0ed5277e450883a86c711dc1b149dd818201f24ebc2ff042527462358fd71165234e2c788d2939f00c43de49cd87521e024e5c02f0182003c3da87d900f9272616b89b3857226c67b881f8934321844518686933f00540fa487b881a1b1c43d493582aa044a499c8a51201248e3af86b50d01247e32d84329233196c0168432922b1b541be88e181de0b3246ec02d0411234e7ec88b2919713cc7c48420918b038c0ce818c918311ec23348bb908621e245cc2d103f122ce2c784f68c371adc288889e83bf175c30d409783be025a37bc4d50ded1f260f087c8915b077c45c48a783be3f3a44dc565136521f600e89b08e571e843954787881a1e1a436c1e1122917963cf85e4865f1e8419747f183be1fc242ec34310f91ca63d087288f131e743c447858f3a1e12393c7a10e4d033e0f180ce8197078c065415383c2054a0a6c1e10299053e0f0814e829707840a5415183c205423b5c79f0ed51dbe3cf876e8edb1e7c3b646b78f461ada41bc85d106d213e453886c902f229c40b47c1909e1f02421c84f10851f7642787dc8fab213c3ea4809913620223edc89b0fb520e645d8838912b234c44a48a991662312403c8b3100d228e46588ac8fb3232c3ec47d391c21f4a450c8dd118118864548620913f228c310489d9142188242cc89f0c41215e44e862087d721641f547ad90ae0faa001c7ad00051f063e080028f631ec400148f9881a3dda0dfc1dd037d03360f180cc838307740e047a78f4e24ca476c7a7133d036e0f580da91bf07ac49a4869804e23e2218c02d0861216e206891e90ab103448c485180523e92412c1e311d90ce63d18338876f10341db4199881a06623f7c4110fdd03162b980c482070d2408147e189c228b23dcc0251f551ea62068d968f4b0d2480840df83d6037a06cc1eb01b103760f580dc885f103421741ab83ce06aa237c40f08dd07660f281d883ab07940ea442d881a10b2219c40d086513fe20884fe89fb104427e44d38f46134a280c4110a01140e208850288e3103c23847818f4e1e0239bc7a90e6d074e0f281d283af07940eb47998f4a1e623bfc7a70efd1df63d3877c8ef71e9c3bd47798f4e1de23d5c1eb1341046e206811a879f0e9c1e7471f84320fac42a863b91a62092318c3eb0c42248c42d462990a20faa213c3eb10ba216a204c0d10121101e06880b48807125c13843fd84c2090a1fac7b9000504ee140821280af1eac3d487a50c7618a420384031ea61ab435784b704e60a24265840f07fa272c1fa89cd0c6223440748c6b0276333467080370c8219b433784270486102447087e100ae08e46108259189218de06080aa8813091c10a87b11036274c65a823304b230842048c48884f1ea47a987a50f561abc144863b0d5a18a426583fd13960fd420789cd02761904336844719ae3334635803711a233844e78ce90c6203a425b87a70c6e0d5c11d869d19b61d8446f88e110d2111429a871f05fe0af4421884f119223a43a3857f09de11c43748fa313920b4422e84270411237e3d587a70d3a336c3b087a90cde19b4207863b0c6e20f446f8f6f05761d1c65a82d10afe08cc1048471084e11724d7c01b07051026007800287eb10241fa8f750d9e03c42d68379059e0c6c4d749cf8f4e1e942d886cd0ea918c63d487a50c6e18a420183f5064a154438f43fd8c761e943d586ad0c521abc14484cb081e3d4c3d487a70c620ff41fa89d113963dd44688ccd193a335c670813b0d9a0e0467485b713ad04ee4688ce11eea335c66687a90f4a18dc318840307fa0fd4323871b0e32193c324864d064a04ec65a82fd19b6273c66885330016272416b850b00362f2c2428c4893af0d7c2c88bf31f0e2fd24eac57f06ae3dea4e9c2d703e5274631d87a50f561ab431486af0512132c2078273096e3d4c3d489cd0dae191c4e5871b0636193c3268c6b190a327465a8cd100321f8a3f2c89b0fc9273e3d587a90c7618dc20384030472117433a49c9880e100c4e48fa3047127363d487a50c6e18a44e586d11eaa1c6a4e5cf5319c927263d587a90c7618dc33a866f0c9219347d1845c91cb22cc47249c7810209c24e1c0f10b65270611d869c937f164c23549b78e923eb427b4987838602f2052c9b512fa02944c349b58142028c58347e3835e00d405680031ece1f8a4d9c1df0676054a37bc04f052e01cc40a46eb8dd61bdc32340db8552036a4d8c15d022d26be208818f0a0618240ec49a189d60ac406e499f87561dfa49fc4e10bae18fa35cc7a30d7124d627480da92671bec2ef877c925b1e9c1a686f10e6d17961cb876c8237008432685e4822b046c0028114923f194c21749198ca610ca48bc6230c4e12c23c3c6990f0d24562b08123029d1f1e01487c68337078c03a85d10335244e0ef839300e6066a487c0031f3605ba484c6c90822039c29185008f930cfc2b486210f92053a47dc28104890cf619e821a91f3125c04748ef917a1fb645387ec91db0a7426b80ca91a31b1480b48b98ba61fc445c876e8e57078419f85690e56)) (q (ReplayFast.packedGroup 6 0x7c3278add040e2e9482ac21107960d0402b50538bb21dfa828c4df01bd412e12c904aa09f0d1c205504d8c9e4062825c241048632f4811504984b2096c25a5047889a353a822c3d307920912807c3cb201d410e3ac875d0d8e1e02820c02d0cb640c25b4c39f0485247e237802d0cb6247c2388b690ae617fc2ea84db0c7d24fe2fe893ea07f11e420e503d8b1a3c1a816c25b0caa1a8a5b3c60916cd408e01282591766408c81682089473163451c503b970a1daa81cc273048140c61218241040a08248148399206140b61cc902ca06f0dfc0c6503384860904818c3c5205b0a84205502984120d241025025803e08bc103502384b200945d983490411408630481d6a03f007c11084b28fab1f5402a44b3840a0e8410344af896618bc25747d58faa219a201c49508054076226841ca03716348064ffb85023fec47d5015848a0e6c120501385060902808c229041d24fe2b6893ea01b11ac7eb84f6a013038c0c7500584be400e1b582429fff09147fdc20f04820f0c7fcc3431fe53fde1228ff3048104f61e6813d0c1207627fac28304893fce153839b08153fc61a1840a9fd7088c3394fe9990230647e7c1eb03d23f3a7f0cc4717ce30e27e7c01f1f9d2f9e0f281e917cd3f460f281e706f2061a7e7c22100c13f160f581e51f553ebe01481e703d203947f54fa59f4a10827d5c28101693e967c484f49f470a247cdc1eb03ca02d27ccc02b02253e1e0f381e901ca044a7bcc1eb03d200740304f778dae13fa7bac69d0d3e0e947b9c5e30ef93d9e0198d529ebf0a0c1094f558ad63d4e302863e9df31e3438c4ee38b5611c276fc6d5059936d61e38603030607524e3c2a9138d36a636a82ca9b2f037c15182409b2b296438690069b271c4c52c4d8b81da152c36784fe9b0b1ecc1264d83892a11ba674c3a90d321dfa548ca9100ea01ec4c04a91952201dc4b44ce58efe3386516878099b7008c088455d8aba053a66bc6ed0c8d334622a8672999b190c3374cc785062e2a65ec241078a090a65cc6bd0d6132d62eb85dd0a0132be04a808f0552037228ec62d034e1474654c11902260d2c7f144a98c9212a4653c6bd0d3d2d56113830d0421015e02b8b54945f015c51745a180ae16824f3c05713cd24fe02b893e843b015c10e453780ae14da31fc0570c7d102e02b840a994709541204c9d80ae0904107821304aa0d0c2054c99940a107a642c475096e11ba5e8c57f08e51a0e3418681048e11d45e84c7197f22d325d7c16915792eb65d68baf0e762eaa635c21f118d317e7c188c68b7f00642df841e98b7125c08d4c55848e0902627c5fb07820cd2624c3c10f11310e28588ca935729d409089aa987f409c3c44c3d95962d040b38be895ff03c42d7818895ef299457f816b15ed3086068806298030dfc1214bfd803a27e25fccbf502ce2b6a5fbc8ab10dd2f9e18b813e8813006c2044be58b1e13d25f0c01908392f7e419889c97b7142c20f4bd9907e0ae25ebc19d01292f563218f7e97a3090c23883570afe1d1a3ffc5910ffd2f2e011819d01c604625e4c8a30d092f1e01186431f892f0601a8f98977716b42384bb996462c4c09489b8965b1cec5964bb7892e11ba5dac0610cc6018a5d9c259004a08125d8c2ff02752ea6015842e974b007c5d24ba7803210825d2c2210409157e00c855e974709842564b9d90c616347c084f497373e242794b9980323d8a5cbc6510c8d2e561bf83fc96f72dec35b4b93835e02b216dc2db0839172600c85c8972308547b24b8f842a091c7b24b8d8a1613c25c5c26104812e260798502970f19543234b85865621625c1c58d09ed2dfe1bf824496fb0de41224a3f8b1a28fa5bdc51111fd2de6110820e96ef12742374b7583c6227c44e87c50ff603341f2815296e706ac1d1811696e317845b7c39d03552db62ea85b896d71b5407282e905992da6016842e96cf0f440eb4b6598de31c431f4b638da616bc078850093af09cc4eb4b6184462b74108820706820f2c1944b5f865622625aec477084211a4282857f0a012d6e17f821096b3088c1084b578cd61c0a0bdc41102f505c61fa880702e12d561d0829f08152d4e3ae87570bb229725a8cc5518a6102a59dcca9194e102a59cc50b0dd12cd62a78140966711ec23b8d9a9663000c42f8a88965f39242858e50961720cc3934af990e611a257ac2eb05952bc611882f185e217a2577c57f09e92bb617d87c695cb139406d4ae381c63a52570c0e31d212b7e0098a3c95bb088c1074ac781e60b3a55fc0131a792a5e7f9820c944b115c512465f8cbe1ac2544c47708412a0e15e8a81907e0fd253fc75d0eaa0e7c3c04a618b82108252ec3a50f0129661a3873694ab03cc1664a53841e19a43584a5185fe26ca527c57f0a0229362828a4b940a1082524c2370e6d29162b685568b4316642d0863e94871b4c28140d381a60232520c227041d28fe7ec84f6947b281420e4a3988d63f5c27a4a37907e0af251ac27b044a083a518c35711890426084818c945f06240f381a30c7d28b6363901693a3163c4e84a2b837a13ca3eec7dd10cd28a67b18466944f0cfc318442d805610b2512c0210f51288e0198d30944300444e74a1f9f0213da50cc81707d5284e2068fe894230554507c01d00cd28367af8466941703941664a09803200446a84a0785ae) (q (ReplayFast.packedGroup 6 0xc14401909d82da05ac39f8a7c900707ac0f38bad1006268c0b4896709ae133c55c86a51561200e40188d4975f07ac0f28973053a2c9a5d6c1e503ce2ca40b48aba953307940f38bae934707ac0f2897309ae133c59386a5163d23560f281e703d2268c0b489b89007162c2c281db17bd1d960f581db03ce07a455b8adb15b225bc4d68ad706b60d743cf833f0ad20a7426b842711b222fc39387610d6d0c1639c862b07e62dd43cc863307f61dfc0f281e7175a0d7c1ad835d0eca0c142facad902ce2d2a182c9c503d6076c0f387a1067e15a439488cd11aa23644018511084e42745ef909f02ce17e42fa81b312de2b3c56a830505261aac38b8a98a13f07ac0f2897d20ce0a4c5a486a7160d42760f581e5213a059c4be9067099e2d243528b42a13b07ac0f3896f20ce133c56b86a5159d1d9631983fb0e721dfc0f281e72056249456d87630eca2344688502b82ce174c5a649c583ca079c0f489c502ce26b25efc7a1067e15a45ef8728975b07ac0f281db03ce07a4592899117ea2adc5198bf30f3e174c19f85690e52235446b851120ce2fc43528beb0bf2133c4524b758c660fec39c877f03d607940f381e910961e7484c9097164a26445fa8ab7146617ec2e9902b053a0a641498bf117022eb433386690d522fcc5f18beb0ad2013c26a80a116e940ae0f38ab70c660fec39c877f17ea174c1cb81e5164a17ec1e0879d03b640ac0f28b250bf607a451981eb13221e740ed833b067e2e045f9866717e2135c33586b917c622f42b388a4a13703343e287ac943304841998a19038142660f281e70e821cf4638509783ca079c39d8baf975e2caa84ac29f04e1424e1b28242a12317f42a8508f945a1e62295c2a901bd1496292852b0c7d423624a8470a1170a241225089864604ea843c6c5172d4216366875c9fcb41c42c88fe4a10711c426c8472a1031b1c3b8875aa0ff175c258507d8cb614841db507b82d60aea80ec01320393fe643c846a9fe30de401482e9058e0b343208b7d0486081c14f83cb04ae3fc27f0c50502313f461bc82429f5b0a1413b840a9eab1bf41a68704993303bc1668341059d2c560fc8b038576091c1ab82428bd30f0c1048ff90bd1290e26c86d3196a1b4c5218f550a01145628a87a8886310342184ae99f5a1d1a553cd830bfe11c2543c28916fd06ee07781ba946f00140474a2186ae0aea50dc53d192527f63b0888893f707940f480e9064604fa4ecc63d0c66284c3238649096926ee0f581e5016d26960f581e50512131c05d499598ea16b4632498f842a01824c5c0ef1fa1262620083fb080a0fcc5a885ad187526062268c1a92ff26c415d49758046023a4b4c44d007d257639686fe85b7006416d403f804600fa3eac7fb105515761ec83db0aba20d23e9c3970ed5027612381f880871b2c165403f83d607940218975188e326458a803f12ba2ba41058b03016a30dc04e802b189a003420083fb080a0fcc0148c4503ce07a43e0800310ce2a9a021c03f000a07ac0f281e90fa6047c61c813f0faa311c00e8c15005e010c61b897f041602d23eac00503d2079401f87d3023e30e409f81eb013600f461b8c15016a01a41058c468fa700fc0158c4d000a003400e8c1512d2326483e87d312ba1f547f08a8318951f561f9840508020fec0148c45003a288460a47d3803a30544b48c99005200fc003800d03d6262c4c787d5131210944ca85cd0aca1f4c15f8c4a8fa707ac4c4898b07e6101420083fb188a0acc15b82fd107a20ec3e9881900aa07e410a833b072620d4325880f0ce61fec396814f023a0ca23eac01d182a311c0158c4d005200340f381e905a2045428289810faa107a4c0c3f3080a10041fd8c4503d6085410781ef047626024aec1eb03d208540268069182900fe0158c4d000a07ac0f281e703d225744d289bb20f6311c64c8a871896286c4fe820b00d2276460a803f20fa31741918c3913f614d429e8c530d9e13fc2828a37001a218c20f49fb801a27ea83ec00503ca079c1ab8167030e30ea83dcc47193207a450d831918b93266623800503ca07a417f813f187241ec5018c98a0f707940f4812b024a26ea64cc0291932007460a4c99805631341f9840508020fec622800503d2079417f813f187228860068c9903ee28844104c99801a07a40f382d1022a141464c4aa79032107c0fb8a9d8a0a0b4408a4a8783d60794139809f016a30da4b4c03b080207ac0f3840503d225a44d2804d150e2a74553820b005208e2553c1e903ce26940f28a6d000a04fc553812118712a760f381e514da07ac4b480b5153a027c61b50798fa61ec283bc3490682084283ac02504da0822839c2e90f8d41c62c884f6a0df018403384e901b525864bd812112c141b601b84b913e941ae03380610ada13a431f5069855a0a8405c4ccd85420a946665067853a135c35c480d8c8a190c37e8703074a0d242054559867e15a40a8880d019915562ac86250aa90bde32280070c860bdc37f83a904112136207884ca0cb0cfc39350638c1e0762830c0f30dae418c1678fdf078e075c2a49060a0c71b5c07983cd027a075c830c6030a0509ae2c884f484cb09ac132840a84d3098c134840aa0bf13cc7c4cf89083d1e9e1d287a68f0f1e1c245505d898e11ba18ec31d0425416e29e84f2a0b3141408950578442) (ReplayFast.packedGroup 6 0x2a6c55286a70bee2ae45d684d70ab2013454287d50416339c3c68856825307940f38129164a143c5f8833d0c770f041de884b0d4e2eaa19ec1e702522adc0f28b25128e143c5f8882517f20e5c2e981e914660cf45f98569067e18ec0f589910192076c44d884b0bf61e244808903114a109c2678293119b2fac3548baa913707ac4c881e5164a076c35386a517562fac14985f9099e18c244ac5fb189122464678726904b0fec3198ce48a1f07a40948a33067a2fcc2b4833f0c76251c0f38ab703d626440f28b2503b60fec319871117f21dfc3c086c70a1e06e41c78bc30df2191a287c94703ca2c940f383c10a1e212a0dcc1b909ae0a7431883eb032a1fb43f98825035e053a0dcc29d03711c4614e8569067e0e5c38881b9837206cc1f587f3029d1c461cb85d309ae0a742b4833f0c6206c43e4433d8c7604a44a381e91466079c55b81eb1322079459280c903b60fec3198711067a0cec199833717022f4c5e186670bee2fc442584d70bf622443c0866b17f22f8c2e98567189d22460f48a3303ce2adc0f28b2503b61b6c37a86f117da2fe42e68565207518ee094894703ca2c9406481e707f618cc3cf8c1319c22fe219ec129112e1c4419e81e91466079c55b81eb1322079459280c903b60fec319840507d6226441587ed0fe6224c195863b17c622545c0804d11362fb4448878117f219942e985e504362fc40f684d70cf6033c5cf806b04e1225609488970e220cf444a4897928e079459281e707820ee442585f717a51c460f38129156e079459283fb0c660e3c1cb8bc30e222fe244ac1e9146607ac4c881db07d6224c3358be291271fcc2b3878491231b6c3778bf90ba61daa19ec1eb13220a6414e8b810cce2fc2094c0c903d607940ed81e7138a04a40b38389126225f419e86130c3a15842b38569168e2cdc5a5853f0e1e212c3b38827084e0a6414e8af30cd22d22413c1e5067619ac579476792061e22387c6390c5610041f9870f0e2b423c39b453f83ca24c40f383af076a2c641b0c5f710950cf60f2812902ce07ac4be8931071227140ed81e706c22bcc026829906761c54425876716921e8c26b853f075e2c642fb8b4b102a0cec14c804d03ca079c1fd840500d601cc57b815304e21ff40f68827067914fe19d853e8ecf07ac0f2897d03b61a943538b4301762c1c26789b50762302c84d4715938a0cec0f581e502ce25f41c481db0f3a0ed429f436183ca04a40b381eb12fa24c44e280c903b6079c1fd86330ece0d841ed8333067e0cdc58c8b4b1622199c5a484d70bee212c3318713168e17cc3c48901114a40ac388c6f10f01198e0f2816703d625f41c48639125a29648158b4d0db61dac33188f28bef18e431583f30e22423c52c43618252059c0f28931138a079c1b083b1075e0ed45838b191096082c3538b490faa215c2fb8715166d215e315840107e61e6419386d50eb51c560f289310e2a3fba3eac3fb0c661bee28787808bef07ac0f2897d0bee1ff4331c51120cd17de0f581e50f0a25f21b0c12902ce1d9c0f581e512fa03240ed81e707f618cc1b08293053a2c1c5a486690d521a9c59b8b431096410c26a85f70efe1e24815893286c304a40b3876703d607944be8389138a076c41587fb0f0a2cdc1b0866b16950d86094816703ca198c58889c503d625f40ed8767071220ac3fd83eb0f0a2cdc3348b49102618a47e08427112223dc1fd863306c21e0436d86fb168a1734289466383b604a40b38767071220ac3fd89c50cc6054a289c1530336144c01e804514790d86094838902ce03240f281e720562d342f2876b0dbe19ec36d8b1115ee1e9415983608f0b013c0a9476783ca1e8c3d08b490cce2d2a331c1e50252059c49883fb0c66198c3cf8ce51699198e09481e502ce27140f5897d007a01143e08867009e2cdc16889310712032431c81db03ce18cc1f58813033630f43798b450836108c67f86630c8e28b436985328de7079c0f48505022914fe02682990faa054a094c1e702522b6c0f3863307f61dfc3c089251459143e31583f311a2423a094c1e503ce29dc1d989c5071604a456c833f0ad21e7c0f381eb12de03240f281db0e52233446c9027084e0a4c14e8a9f15ae1a9c3c2884a82531d7c4e281290eb2032468981e703d625bc0f2853f15ae19e433d8c3d152a143c61a804f009a2b0c3358a8a8a1f07ac31e863303d2143c33584571f420182287c1eb07f610140f4806900c608cc287453f83ce07ac4b781e90cce1994545830580d2013461a41298ebe18e4315840107e604a43cc87370d8e1d6a094c1e503ce29dc4e280c903d21c443878aab028a04843c68c94819318ac0f281e707f618cc1f981e90e721dfc5ba8799060a1c24388870f028a032429f835f138a04a40b38bf9124a2b54555812d0de504a60f281e9028a18cc1fd87390efe24c45a68b19168e04a4379cc8f190e1d841648c910de6191a29fc1e503d2051431983fb0e721dfc5928bf517de2f4c0968c8f0ec21cb464840c98e7218cc1fd877f03ca076c0f485850b22162c40188d515321e7c064816913462ee45918561113a225429f40c98f3e07940f4814503d6076c0f38a6b12ce2a9455a812106660ee42b0853f191e225c449876703fa18a442b80c902a1200e0f281e721390c165ba863307f61ce43bf81e503ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1cb8b9f17862fd43478bf1144e013402786ed17022f8c36d87a50efa1b547f74a2783d6264426b80bb0cee033c3f688bd0d6d1bb65cf8bc303d626440f48a33128e01340278045007a2e045f187bd03f620840f98fef0dda330a505c76f09a22e124f6c1e703d625bc55b812901760a5c14e8a950d1e24ca4f0c62b07e6268e4478798932f1a3484b498183d2079c37786f102290b760f281e7025202ec84089251202212c53b83b3138a1b6c0ed835b21320d7c3788aa3066e226466482dc926707940f38ad702ce2d22481c04d0676033c0c98426920318ac1f990870f3117d609485f517e523fe09481e503ce31c247ec3b50f1117d60f281e70be9233e09481e503ce2f4c589816915491efe16b87bf09e5226e0f281e9000a0502448c6490d7a19b2429c6ab10a5223634989e090b314cc08a48578d561d62429c6490d7a401c3f8874b0d35062e3c69084825307940f3818b02520912422c1eb03ca2d0c4cb809f177d20c63679006904b1e643f8c6bd0d5d1f5614e84d71f621da23e9c6bd01751e1626384728ed71b448034769853a1ada30dc29d09ae186a38ac569144d1bee20886468df3127423846dd881e191a35cc6cb05da282a33dc1eb03d2144e1198060807f328431c863d1302117401f450f846608121dec64b0e5a19b21dcc283041d0c16325872d0cdd082e1238242817709140f281e7031602ec094c2831935031e19f8569018d0326064873f0e7a2d3a064cb2d164902ee0f581e503ce032409480bb02da05ac4b1820b14f20a7426b8305077a212c1da83b8877b0c140f38129017605b40f581e502d6258c1058a7909ae1e8c48e81db07f618cc19e9067117a22942e285c114fa0ef4539433d83ce079448e81e9133a15842b48a750e1e29ea182c1e7025202ec0b5816d03ca24741fd8633060a0e2c1c28a7d14d21e0437c8cd6860b02ec094816d02d607940f385ef109617b453886ab14ce0ec40f4899d123a17ac53a870f14f60cfc0f58963041629e426b829d03b63eca105c129017605ac0b681e503ce082c2f785ed10961a94538420b825202ec0b6816b060a082c0f281e7123a209453e838b0b8a1e7c0f5896303d2267406486390802076c452862111ea07f43b586db067a29b4027850f14f6199c39b8069186a1e343ac450f83ca07a40f3899d067e054a19ec30503ca079c0f5896303d22674332866914f6298c19f804d02a50c160f281e903ce26742b3856914da199453d420b81760794094816d02d6079c48e882514fa0e2c3cf81eb12c607a44ce80c903b6185426784d514e229b435286a90cca212c5338a7b076a0a4c19f83d6817704a406481eb03ca076c0f383fb0c66235405d892b14d625cc37d820b175a0cfc182861509ae133c5938b1f0d4a1aa4672884b16022a641df8293072e0f5a182c12911aa082c5d68569067e1bec0f281e7017629ac2e381eb12e6076c19e884b0bde18840fe83050f0a19e458d804d0cd22b9a19ec6fb025223541058bad0ad207940f380bb14d6171c0ed850f0c4207f42b188a511ae0cfc0f5897312560cf458f867b0d4e2094580872715320a4c05186dd0f0a032c5908513163519ee0f280bb0df604a446a820b175a15a40f38a6b0b8e076c28788a5117a2c9c5d786b88cf307f40a9450f8176079409485ed163e0cf6352830581760794593812911aa082c5d68569067e079c53585c703d625cc49580c9104a419c54c88bd116e0e5c409832b1122179436e86df0cf219ec5908b09163a0c1457b420b8df6079405d892b0252079c287833d041617ac2f78b230e1e212a37dc1e5017624ac0f383fb0c661e743cf884b0df62caa19ec1e5017604a446a85650ace2c8458d85130cca2ebc0f28b270a1e07ac4b9866b15ce013406787ed0679144e0f281eb12e6079c535863d0c6601ac03a88531639143e0f281eb12e6086e26b84d5164e199458d420b825207940f380bb14d6171c0f5897311aa076c45288590c4223d44148fb5111a07f41058b270cce19945738b1b06761e12105c12903ca079c05d8a6b0b8e07ac4b988d501920fec31e86330d6a0a7410586db0f022a642f286790cf62c7457b821b16420c14584833710621e14035885316350c160f281e714d60e5c182806b10890c161fd863d0c66101413884b50c9e07ec2118670843707940f5897303ce29ac1fd84050dc61fc4584806b04e207b40fd8ae7009a0cec10d420b83ca07ac4b981e714d60fec31987d316561e0437786f116422c2419b838f0f0a144a05dc1eb03ce04a40b48967060a2ae426b829d03ca02ec425820b0be203241dcc78913da23fa182c1e503ce02ec425879d041607ac094816912ce24842f888d5019207a4412878915321d6447e890112061714689883307722eb43338665060a2a121dcc1eb03ce259c0ed833f0ad21c9c4528769099e109c55882930d522a6a05dc1eb03ce04a40b48967019207941dc8ab90d4e1a9454d80bb013e31f43c68c7a8773079c09481691242235406486390c5610040f283f303d20ee45d685f70e1e2a940a28121192a1e3438a43b983d6079c0b4896709ae0a743d185f111aa076c2b483b903ce24841fd86330b8a170455e8ab3077b1bac3c043b9914a0cf645e86b8841707ac0f3812902d2259c49088d5019207941ee83c1036a06c41de83b91096) (ReplayFast.packedGroup 6 0x2b3c05085f914321c5455585f70be9065639c862b07e607940f3812911fe025c55b873d10961e6449280bb032a1d94384900686bb079c04b8ab707161e7c0f28a77076607a44d68925025202ec33b81db0eda23ac47b9027084e0ccc19f8aab0bea17dc42585fb0f1109d60f38097156e079453b83b303d226b40f5896f025202ec33b81db0c3e186426884d7099e30f44998acf0d221a3447f80f5032a1db447b842706760cfc545819b8cce17d20cac12903ca079c39e80cb8d4a212a04bc129017619dc0f28097138a059c0cd8275032a0f6c1ae853f0bea15a406588ff2056179447887fb02a604a404b816703ca07ac4be89c5033609d40ca83db017619dc1ae80cb205623fc2f288f511262cdc4798511009a2bcc33483391265032e0948097138a059c0cd8275032a14fc2fa856903ca079c1da884b07622c1c0f5897d071202ec33b81db0d4e24cc26b83e715ee1a645a080750ba2157445e87ed10fe2294065848909761aac5a1455d83d6079419c897c87cf135c039824d0f6622dc35b427583d60794094809702ce25f405d81e70f461e7c4998b4d0d1a1a3c5a0809300ea30220cdc1eb03ca04a404b816712fa0a4c14e8b0712661a9c0f581e50252025c0b3897d053a24cc05d81e7052e2bdc3488b410d1e40ac47f83890cee03242f288f51026066a0cac1e50252025c0b38931071227140ed81e707f618cc0ca86130ac215942b48567168e2d142fa8b370e1e209c42584270ece1ce484c86ef0ef906560f28129012e059c49889c5017619dc0f3819506660cfc19b8b190bea2c442fb884b037223fc81590990bca23d413a85f3168e1c4c3e98663126509d60f581e50252025c0b3897d03b6229426b87d3126506e631c83fb0c6624b437890850ef906560f581e50252025c0b3897d071202ec33b81db03ce1eb421388990a2223dc7da8195037209d4318902b0ba230f434687d5126509d6094809702ce07940f5897d071202ec33b86110d6e24cc13a88ff0eda032435286a7136a2d0a13ac1eb03ca04a404b816712fa02ec0f3868f12262bda0dcc1db012e0e2444c81950f5a14443e281eb03ca04a40b3897d017619dc0f380cb00e601d457b8c3d0d221da4499419583d60794094809702ce25f41c480bb0cee079c26884d7187a24cc3488af700e6361204bc129017607ac0f281db03ce07a44a38b251466264437683e70aba17d43d085690b9a194484089e110960f040dc8bf1012e2fac3548bab0526027c3d6883904e9025e0ed812903ca2c940f5899103d228cc2ae85f50f4215a41f386ed03ce02ec2e68651128e42044f0884b078206e45f885fb012e19dc26780a1032a0a5c5cf868f11fe174c45288f50edd06563d686310f8a065406545cd83d228cc2ae85f50ad21e841f386ed03d626440f28b25128e04a40ed81e707f618cc2e68bf10e220a7426b81b917ea0f040da81b10efa212c2ac874b009a013c5c08fef17c517360f28b250252079c31d855d0bea1e841f380970dda07ac4c880bb0cee076c0f385cd084e204447b8b9f00e63164049868d11fe174c3b745cd83d228cc2ae85f50ad21e8404b86ed03d626440f28b25025202ec33b81db03ce0a5c1498b9f17562a6c34886a711fe2fa442585d30ede13442fd8b848abb0f9c04b86ed03d626440f48a33025202ec33b81db112e157460887d517e2199c3328b8100d20134617455d8252225c1f380970dda07ac4c881e9146607945928947017619dc0ed81e70ca242044f0884b0f3a1f4c5f8829d0372109c30b856511ee2fb43b786ef17e90f9e04b86ed03d626440f48a3303ca2c944a38129017619dc0ed81e707ce0ccc19f8337119e17d45e185f7109617ec2ae86f10dea23fc5f685d30aca1dbc45688f500e601d44528b9f187a135c3488bf08abb07a4519833f0bea0ccc4678947017618e46ca409783d228cc4a380bb0c721b6c04b8333067e233c6ca85f4812f07ac4c88097173e0a5c37681e9146604a40ed855d0c3a185c2b489130bea204c44b83ea8abb0fec31986db0aba2fd43be81eb1322025c5cf8073052e07a45198947025218e40f281e70dee2f8c40786190ba2173440a8c3d17da01342118b810a661b4c7f7480f83d626440f48a33012e2e7c37b8be300e60a5c37681e5164a04a40ed89130e4a203c409804d0ff62e040a7866b036217d43d083ea8abb07ac4c88097173e01cc14b81e91466079459281290ba620d42fa8569067e229c0d8855c906b07ac4c88097173e0a5c4818bf10f3e1bb40f48a330252076c44b86670cca2e045f1833b11260faa04bc6ed03d626440f48a3303ca2c9409480bb153623fc3cf85d310220f9414c829d17022fc433386910bea2fa42b484d100ea20d404b880f03661fec0a74811953623fc0f5899103ca2c9405d890317e21a445f484d100ea20443e280cb013e0284466481183d6264405d8a9b11fe240c5f8869117d21bb4408819a954b1b5c37d49038ba61e7c37681eb132207a451981e5164a251c09480bb0cee076c0f3871109ae17d444b8339117a22fc28887ed084e240c1998b81119e19ac2fb8be31096159c2fd889e95371bb40f5899101761a3c34c8bf117d201d42e88a9b102220d254dc1eb1322135c14e80bb0cee289e28886b68ddb04a40f5899103d228cc4a380bb07f618cc1f083930326)) (q (ReplayFast.packedGroup 6 0x26c0b485c702d625cc4dc892b1652032433586671636086c59385670f460ce445e8893114a0ccc2f78361119d032604b8129013605a40f2816b165224ac0f489b903d625cc05d81e715ce01340648651210227844c0884b212e3de461a40c98252025c04d816b03d207940b489b903d625cc0268299165224ac05d86770c7210040f387370436040c067806b00e601d457b8b1d0d32276454c87090e1a1c2c36680c91772051464a410383ca07ac4b9821b03d226e4026829906761fa43f687fb117a1adc5938665032a2c6a04dc097025202ec33b81eb03ce048c04d810311aa259c0a5819b09ae135455c86651559066e0f581e712ce2a140268299033603320a5c1eb03ce259c542804d067607945358677035e1af455c8339117a1fcc0a5419b83d6079c4b38a85009a0a6419d87e90fda1fec45e86b71572199455681958ace054a081c097025202ec0f281e702da24740ca8a6302061af453c410383ca07a40f38129012e05b44ce81eb12c6013405d8677067222d445e902702060cf4425874111f9040e3f9833b02a5026e0948097024602ec33b81e503ce040c335809b02da24740cd409b83d607940ed81e711aa259c5358ab9155a17c43d1829d09ae0ce42b3804f117a1fb442788a5019a033c22885c30b82026c00b8a4a8337025c09480bb0cee07ac0f281db03ce07a40b68963133a29e453687a3053a135c19c8567009e22f428887ed109e03340678451006e005c3e08867032a227c2e18a60832b025c09481e503ce17bc2f5884b0e1e29d2091c1e503ce2eb40b68a7a8207079c08186671575040e04b812903ca079c0b6866714f5025e09481eb03ce025c55b896f02060a6414e8a8b1266066c05d8097020604a40f38ab703d625bc14e8933024627b447f8297152a1a4456585cf09a21a2c14c8a8b05262a7c1f283e903ca29dc0f489ad124a19dc0ed83f30ad206540a8811d024206cc55588a510ba23d41978aa30582191a0cac097020627b447f81e703d625bc14b8a95017604a455b829d12661a4456585cf09a20f841f481e514ee19dc0ed87f90ff60cac44e876d0bf2065456741b9835e06dc3e681508247079c0f5896f05322a2c0f489ad009e19a4561410383ca079c04b8a7703d226b40f5896f156e04a41ae8103035e027c0508a9f159e1aac0e083df070a2a8c0dc85f50ad2053c0f380970206079453b81eb12de027c54f80a1159e1aac55b81291096048c0db83b3187e1fda0e0c1e503ce04a404b835d020629dc0f5896f013e2a7c0508acf0d56212c3ce8123036e06bc55b83b303d226b40ed81c104ea17d41c483d684eb15a419f882e8383048c0f3809703ca29dc0f5896f020604a40db835d156e0ecc0f489ad124a076c026804f15162b0c33585f50f420cfc314882b204e20cc13a878907b6212a091c1e7012e079453b812906ba2adc1d981e9135a249405d81db07f618cc091410386ba079c04b8ab70252079453b83b303d226b449280bb03b60fec319810302471ce41ad877d0db619444f0884b0f3a0b742fa8569067e2c2c415410383ce025c55b81e9135a07ac4b7812300760134022803d15161ef441081c1070e0e1454a81f51546040c0fd88fb18cd07060f481e7012e26b41ae81eb12de048c0268a8b009e2b0c33585f5067e1e8455b81e514ee0ecc49281db07d620ac40b883304ea07041edc74b1fdd07060f38097156e079453b83b303d226b4094840103b60fcc42590850eba17ec36a81c1143204741948aaa84eb07a40f38097135a2a2c561866b0bea0cfc2b483fb0c661df436d872682470d7413a81e7012e2adc0f28a77076607ac4b780bb0c7210040ed80cd0fda0f6c09185f50e6e0e2449690811546304c1c283ea8247079c0f5809712de09d406687ed06ba2adc0f28a77076607a44d680bb0c7218ac20081db07e61e8419f855907d604740908123070e0e145558ad5152a2a8c19485530d2a0b0437d43db83ce07ac04b896f04ea03343f390270fda2adc0f28a77076607a44d6812907b617d42ac8121024606cc5558ad50f121c5c42543db86ba079c04b8ab703ca29dc1d989250176076c1c483db07d60e1c1c28a9515461a540dc87090c8d0f6e0f38097156e249409480bb03ca1e8c3ce8c131266212c3a586890c8d0e260f481e7012e26b44928333066e2aac55185f703710d7613a81e7012e2adc09481e514ee0ecc0f5896f11fe0d7430885cf0b9630f4569838907b6212c3ac83e70976033461f87e6897707a40f389ad03d625bc0278045007a2b0c51e8489884633fa1f3c09703ce079453b81eb12de0284567809f153e04a41ed884b06ba0e2413a8ab7017619dc354889516f624ca1edc1e703ca025c53b81eb12de0f9c56783db013e1aac54f43db812e079c47f835d0b962b4c0f281290b9e30f43088ab707161e7c13a8a77076607a44d681eb12de24940ed83da87cf079c04b88ff06ba172c56981e50252173c61e8611156e0e2c3cf827514ee0ecc0f489ad03d625bc49281db01420f6e50c8aab0bee17d419f87ad0f8a033401d804f018a2b0a1c4c8ff03ca079c04b8a7703d625bc55b8925025202ec31583f30e721cf43b1819510962b3c3cc80a1210e02dc63c435d83ce025c55b88ff07161e7c13a81e514ee0ecc0f489ad03d625bc492812903b60d7439e884b032a) (q (ReplayFast.packedGroup 6 0x7944b186a50ed229e204dc1e503ce04a4064884b012e00f40b6816b0176247404d874b0c8e1a54121409b87f618cc04d40cb83ca079c0b5816d123a0fec31987391006026e480877c808b07940f381290192212c04d8097007a05ac0f4816d133a15a40f589630f4202ec33b81db01960f641d88a67019e011453e876d11ea229426b86a714f1011605d809b0f4204a404b803d02d605b40f281e903ce26742b480cb07b2032442580cf020620dc1ee81eb12c619dc0ed8045113e14440a28a6f029603d457b414b80ee09320a2c0450cee07940f38144819f07940f3891d07f618cc2e285c30b8229f45378a73111a1bac3be40cb83ca079c094809b012e00f40b581e902da26742b481eb12c61e8405d8677019622fc0678af7070e0a5c08186190b8a170c53e8a6f028b1a3435b8a78820723dc33b81e503b6079c310876d008a29f2067c1e703d607944b181db019e188426884d714de1a4453c40cf83ca079c08140cb813604a404b803d02d607940f481e702da267419f81eb12c61e8405d81db019e2bdc06581038b8a170c53e869914dd032e09481e703ca025c01e816d03b6026c3d0816b03d6258c0f4899d067e033c57b8569017619dc0658a7d01eb1a3c30d8a78819f0e1c14b84268197026c0948097007a05ac0f281e903ce05b44ce833f0ad207ac4b187a1017619dc0ed838b0eda109c47a829d052e229453c8af709a21a4453740c9813604a404b803d02d607940f481e702da267419f856903d6258c3d080bb0cee076c3a085ef076a032453e85c507161db447a88f7114a109c26884d7052e29bc53c869115ed032601e83b5012e17bc3a0809b025205ac0f281e903ce05b44ce833f03d6258c3d080bb03b603242e18a6f0d1a1a6453c8af7053a0e1c1eb40c9817604a404b803d02d605b402283b50bde1d0404d81e503d2079c4ce85690f42076c19a404583ce07ac0f2896309a2135c537868d14f100f604d87a1012e04a405d81eb03ca076c0f388d50ad20cfc0648651210200f40b485c712e624ac4f0884b0bde048c04b81e503ce04a405d80c90ca2420401e81691256278442585ef03d625cc2e386db013623542b487a103b6011426888a511ae4192022c097025200f40b481e503ce02ec0648651210224ac4f0884b0bde07ac4b985c70136235419f85690f4219dc58e804501961a4457b839300e61c92065c1e503d625cc0ed8b2709ae040a022c1e5163607ac4b985690f4201340678ae6807b02ec06490810252025c46a81eb03ce259c065804f008a00f455680f50b8617042c28aaf147a122455940f5812e04a40f281e714d607ac4b388d50176032432890811242278442583c10be21b6c04d833f0ad21e840ed81450296235c46c88a5084e134426b8aaf15721a4434680f4829715a4832414583ce07ac4b38129012e2354065804f155a0134542829d0cd22ae2065c1e503ce04a405d80c90ca2420449089e11096025c53585f103d6259c36d809b11aa0cfc2b487a10cee076c06581451572052c1f08297151e1a443478aaf14162a620a5c1e703b623540f5896703ca29ac2f8814515720f040ca84d10296265c5574145853a135c0ca40cb825202ec0649081012e16142c189091a1d03260f581e7012e04a4064816912ce23541fd8633028a17142e185c10b062a64559877d019601340d88a84819702ec0948097019205a40f381eb12ce032c55c84d7053a026c46a833f0ad219dc0cd81af02a2289c3fe41b183ce2abc49081eb12ce013c022803d155a28f47f784230da633da0cdc1eb03ce259c26b829d019a1fb445e8338828b07ac0f38097025203240b4896701962ae42f8809b11aa15a43d080bb0cee076c30d40cb83ce025c09480c902d217c404d88d50ad21e8405d81db0372032c54281450c4207f40f581e712ce235419f856902a6013c3348aac828b025c09480c902d2079c0f589670136235419f87a10176079426884cf155e2ac43488a8f0d4a0a5c42583c1028a052a065c0bb0252025c0b481b903d6079c4b385f10136235419f85690f4207940ed819b09a2133c5578ab10d1a2a640d8873b019506c60b481e703d6259c0ed88d50be206e40cd84d1155e1a3454c869101ea013414c867702961db40d888f10ff605420dcc1e70b8a170c54c868d155d066e0268299032b06e431085630199052e0f581e712ce19dc0ed861909a22abc348868d01ea2a6421388f70ed903260f281eb12e604a405d81e701922ebc14b829315ee2c043488b1d09a21a9c0a540c9812e07940f38a6b0b8e07ac4b9809b0252235419f87a1017619dc0ed80c9109605140a584d109ae133c58e8b27163e1a4434686a915ee2a6458083930eda0efc5af414b8252025c0f281e7109605142f78a6b0b8e026c46a85690f4202ec33b86390c5610040ed83fb0c660fcc0f488a511ea179454c877d210a1d7436a86d30f9204741948553177105161fd86330e721df484b40cf83ca07ac4b981db0cd2033a091c04f09aa040e33c86208193025c0f281e714d6171c0f58973013604a446a85690f4202ec33b81db01921af4067c61b164d032609480970176079430a867701921adc35e8b26819307942f68b1f0b16079c53585c7125619dc1fd8633116e0cac2f28a990efa2234429409b812e04a405d867703d607940ed81e703d2) (ReplayFast.packedGroup 6 0x9bc133840a8b8f1e0c38d457781e618ea1adc28306b5156e35486a083bb0b5c2e340c78592156c00c8641018e387c71086491c3a077470b8a8910ce1f0c3318e0305ae0a0c62a81f883bb192470e8e211c3e104c32080230cc62f5470182d703ba1844299856b0aea09342bb8e2305fe1d8415c89df0dd107763208e210cc6380c0118bd51b9200e416b8019140a00645d3841f08ea111c21c844d08e22f346949091003608a42b88066818f0b242ad81dd018d12063c6871a818f192401180190c86031c70c8e251512218c7c0905b09ea37342c783831bb5031e32080190c92120432180c70cc303841ca461d904221042e3c66703ed0ebe21e88d2818f192400c80c7075e0b5c1da8841118e0ae437382ff0e4619842bbc6410e3a1c6c2b58586875f171c6e2847d174d031e324801917960ed44108841118e15dc16b8f6f03ee07e43738b3905720e2c14a87230f420bfc1d780c7142a1874330ce270cca0cc230ec6410e3a1c6c2b885878c0e15422bbc0191c02171c6e28dd700721732240c0e50cc60b2c7138e1b062e2a246e7847d90c63e0482d41dd83ba156a198c2d7003213cc3df88811032217c0fc867f174d07760118bd5003207741f28dcc83bb008c5ea8019082619040ee86110a6615ac2bb85750cf20cc416b83b51042210446381f703f20ae415d86e716720a5417f83af07161e8438e80c70cca285a1dac21f1f061872198c6490c8237147028e07007214f482d824d0e3a1c644418885110238243bc82ff0f06402c471885f0ec204cc5d38c070e8611f42408587076907760118bd50c822f2c0ee85350cca14f421c86631b7e371416b8bc5099e19841268dd083bb008c5ea8bcb003213cc440888b1032217c4218ba7083e11d4226847108de17fc0e986790cd20b5c3df82b9057607dc0fc8b0d0f3e0ebc1c58331052a077438f46798c863e9a334c3e51b89199e10a8b5b0571199629e8dce8ab7156c6f18de50c8620b46e9858f09ea2214439846908ee19246f3466381ca18ee18c82ca8c3708a4033455b9bca37a420986410c3637ac30885330ae619242ad856b0aee15d46f3824d0e3a37b43bc83230ec2370429e8a5b17fe301c5e78337089a1ca440081528c3737ac5e58dd30c36222c13584f51bda18a62bf84898f1a122230fc88b10ce18762798439083d186e30c8d210066004c3e046198506404230bc0f3059518561bd83fc8c2714cc2bb81108c2317542ee84708bf71d841af87468bf311dc23145f78f82222c45945f582ba019a2f9c58f08d50b261648dfa8be3008c08b45ef897a124423745ed8a8613fa2f5c37b029517a632184868bcb16ac7718a4308e5174640c883b1edd173e13a853f209e09322e6c58f1ed5172e43c84688abb0de447043d9856e218a164c3d90592157215bc641107e22a415b43dd8ec21a1a15bc6e90dce1d7c39187570e360d5c17f82b6859337e42e5853f07b6377432486410032142c6f98c691bee2a24433886310863e041648def05ae0ae427982ff0a6a09d2164cfbf06f60a1c1ee82c88b9737e46ee8649003217122e3ce0108ee38122e2c50b1be637f46fb85c38b1a2a2423b85c195f221822dec6491bed16ee0f481e70229160e32086ad0cba1c6a2b2c5350ac70bfc391871c87b30f642aec643075a37d225dc78d097515663b086e9118e230c464821f1146238c3e18ba70d0619f40fc44898df212221ecc3d903c1154e29a824c89131904244847089a30af43a482ff0f061c820f0c3db0c8237746fc8def0032142c16b84d105ae142c00c8643099e37540f08dc3135e348c226841f10ce218c4218f8111523dbc27a873f0dd114fe12e90028a3b126c31f4515848609742058a3b0c6614462db803c89ab0b5c26744d19bfa1e3426882750e3614d439184f318be1b9a268c2d718d20bfc80789c90572091c42090031f06102c279830f0a7a370a267c35f0b223e1225dc5ab1dc61be4244c49b14fd11460888fed0231109e451886087d71f04445826a87c315fc1f043e98a160f9e00c83e5807214f451543d987b60f621f0c47508e10f7e2c88ae904d50f6606486411b86377463483d91bea03cc0a582cb06de0d941eec30b08150f6e129827904810f666fc864103c237f4324878d06f61d5c121875d0bb227321ebc1bd09e9078628580190a7a13cc3248885110237dc45188e31032217c4508761083e10843728683088e19f439186b50fd607d2063c1e1018d0efe00f867a876b07845ef43b18cb217a21c9c3c520450e26011851c870f1254553438581de3fc21b0c00f13b90d762958d9686b73ffc109433d8c9a334219cc01b184101162b48044866b195c015853102f10cbe36b8b888657115428a42dd80462f5a160cffb02750a5e0758be684f7193c7f542758d9a3ef2126c6cd1df1086e14186b283830f2c42e40c981d6032204bc655012d06e632a907483630f54831419b9f9e415a0cac56f1b2505ae0798f7682d3178c67441518dae2b1a0a5c6d714a905162f388ec82530ea42ef877e82071af433740f58b7a188c2dd40cf84f6084a065c32304250326368831b059502ee2ec877c81370e7c3a6877c812f00941368204808b0cfc394403d83ca079c05d86770252025c01e816b02da032442580cb008a184430a85ed14e2026c53e838b0eda23cc28881e703d6)))) (q (q (ReplayFast.packedGroup 6 0x1d2e072874a882f034404640858c9e0212149c0370f81021614987650526021423784b708e21d8c325853d0afe00dc03584f71106222c7ab8f9720161114225844d08921f0420b81fd035e04d409880a9101e02b2149c2930c96006404284710afe1d8c01b87c1111613d428580e1192239443768e76852714f400c808508e215fc3b18037039502163258763010a0a4c3b2c0e10ec9204600480e1105a38b23b2ce4119021bb472242938a7a1d8c325808508ea00dc03581fd035e1d9428584f3110622044458f972016217c3e08131026a106400985670666112421a80ad052602a23b2cef719861bb476441fd8a7a002400281fd0a1613cc7c0888310c6402c20c8447089a20b473c8d350452084430d82ff0c43052409941fd801220b474240858c42006423a8037010a10e451e4085803211d401b81fd0a1603846488a3d088e113404287648c4314f400c8475006e01ac0fe85070c4206bc51e83f50f6a113422484350fea3f2c3f18131026a02a4407c33305270a4c40a4621801220b423a81fd0a16006401b8cab147a111c22680851a7507f65cd8ba682a71884098813503fa054a401c30d0425021600287c10f7a072c44588210afe13cc2398505098614740af806300ce021410a811505a207da3fecf9720161ff20a9c33302a51ff605689d702691fe681c80aa849b151412647638c961d8a3f9c0e11c8d0b067e282c08fdb038472747d581c239723b1c7d50f8a069c24887628fd71f0c4218b148ec70064263865f08e615fc23a87630a163564070901d1ca2218c29e8a1e8fab192c3e28475034e12443ea47e9a1160a243f3cdb501791f56263865f1a7a1f4e019844d15bd197e147865f0af51f2601c8e4c8f8b41740d347ad8c9a192476e476581c234ca3a5c0e11cbd0cc628583308ccb018c0308447042a157a0d3c64b01ce069c32687c4834f190c41680c7092203943a58765034e1eb424b8e111a4a0b5c0088c6f1be2199470947ad81c211c42bf864d1a4a371c01980110f4714f40e541a7834e125c24e8e111c2a3764707835f0b223dbc3d985bc834f039c002847108de17fc2db862f034d1d963268dfe8d030c8c10844918922417406880e10c8620b43b287a308e607a40af87ac8923039c07087c908ea125c24e849b09221f140638e111b8e383c29e87d316ca130c239857f0c02169427b86ad1c2a221435a876111461a023e9c00502be116c30d8df08f93038423880e70afe193407287c5018e37846ff8e111b8e0b5c29e84f71116210c6f882b904522d6a0c0c46d030202da3b2c46d0ec91f160638e0c8f67210c47447ad898a14723d1c00517691e8612387688b071e342c1479f807214f42fb479d889a142c23ec47d083d1e261bd824287af163c1eb47798b1e3e723b7c53d13a11db65e488608ecb03443b28603016d1da614482408ecf0c64346476581a23d7405b83d103a91d8e239846f0afe11d47d2475b85123d723acc64d1c1906f62c781bd09e11d3e18c8f5e8e9719346f0474384ba424a3a0c6230c5a154239fc253048517162058a3b0c72154225dc4bb0b891cf60ce811287db18bc2ee8cae834f069c65742b185560ac404843a38c820dbc16783cb0489025604689e90129078617e83a30225031e06383ed03c11cee0ce85b88e530d2c2b88fe28e4f079c0f5808c8e3f06440b9471790823dba355c3a307421aac38b43ed978e0fb238bc3f907460e8406e808c8e2b00e43de45158c761452387c28301951bee112840a8d1f163c7ed40fb8b1a27f207bc02301ee03ec2e283f907420e6404a808d0df6124424d85a501ba18fc22d861a87db008c1f686430a7e002c2e2c0e50a2b41dc17e43ed8c860fb41ca44bb87420e6412143eda0ee039407182fd07da0fe41cc8514856f416c009844d1f1107860f084bb056d16f63b08746897712ec07385051bba37cc2de801908ee1904280857f1bf6362c6e180391ed515660fc86871146207225dc0e70a0a190427f85010bfa165c634868f1bf50ade06384bb1bba19241688df9003237dc6f98a8910ce218c6fd87c3115207e437482470ec2090c6fe837b0f1a0adc6f744bb83c2192406382d11bba37dc6fc80190c8237ec25d85591bf907860f08df50a1637e21ecc6410901078632480c703c237746fa8df905a21c3c00c8df70b8a37cc6f78dfb0f1a0f64544470f8e1e37e20f0c0c71bba37d438a81e11bf51c5600c82d10c820ed46348df91bee231c38a86e90ec237f238ac0e505c20dec7df8243059e1c461e580568e1f006432085c51bf60dec3c68b528e1711342df46fb8c8211c43ad849b14b90b2607d8094818f0b2437d80c68e13069c04a46fb8de60d6a0d2c023034a097404646f788e211bc2bf84b709ee3e3c22246f58f8228f443c843508cd09fe18f827e8de318d435bc4ab195d19965aa86650d6e32f2377c3d30e351bb65aa86a48d6f091c12e82531366102c17f827f84fe084a355c09509ca0232352c63b05060f6c10982450d430f0c205451d89221472347c5410bde18fa346c22904211a263a7839f0ef91a0e23990831ea519fe3c687548cfb190435686890ea919ee1e881d88cf307a40f381108ac7219c431884311520ae42b186e685470a8c06e466985fe0832063cbc7018d199e0fb8bd9103d199629f8a35081518ee141901484cf) (ReplayFast.packedGroup 6 0xf5c01b84908deb192471c43b58a160f92042c0e301c22054042858f039614f4324864b1ce50ebe32780650532038428583af20b63e0c41586491dcd0ebe3248e6a853319243258f4883fb193c37a801700320ed423b81fd10220ebc3b280e705311d962c78fd90f910ebe23b876501ce0ebc461481188ee104c25c846710ea3e043b286db0f92039c76285151b1d1f262858be48ecb039c07088c313a214f43b28d768deb193c0fe83b508ee41b437a80e701c21f2423b84350b9a0a6237ac47701ce038404284350b9a230a1dac3b50c9e006403288111d86019442743b58c9e1bd433b883307691bd637a88a7076b019476186f500ca20ac1da80e71e29229e36d80650582031c32f882b109f32ec0af46f58c9e1bd432580650cee20cc78c48118032005c6c646f580ca192c37a80e71e8d1bd620984ed00ca192c28a8f1883fb193c03281fd1022038c73f8d7f08ee005c37a8037109d204607188c91022039c00c88ad114e20aa408c019076a20aa0fec8d501c6192c0328e7f08ee204401c80e703fa3a0246bc0e71d590ed600c83b491ab235407188c891ab038c03286db119e00dc01c80c7003220ac160821f1d1e38bc54480ed0a163a42467c019119b1ef441548c980ca232421a80e1010923263258eb08f931f24285885c810b00dc01c8084886b00643e0886710f211dc233843517c1019607380648f9300e43e442999d8a0b046f240658c9e019414c88c7997e0d6c76248c38c96193c77848bf8c9236da44ac6490c963cea248c64911290216325849080cb039c14c8065010a22f607080e51cb522d645a80e901d63a7245ace3701de396a127c249049d22b607180e11c6d02164568085002a019414c88b5105522de3268f0a8f9300dc3e448b581c2197c3de87c99b920b043e448ad85320194070864b1ce102160328299010a039c0708d7a914b18340ea406581ce0192446c2491eb1019603282990c9a33dc1ad8f0a902b19243258eb68fb3192c7a840658072229444680e705322054410864901ca0064001885f0f6a1f640028f39090a092451e901d00fa267c22380651ac1229e00c8714914b22340738085053203946d5488d911a006444fc7151055223644f801900720a64002864b0c92039c7a88485049228f438a87b5088e113441087d9111a35a244fc299010a192c0738db89133038472b487f8c96399a14cc0e50c9a21fc14c8ceb06b63bea43fc29910fd225e285905a912b372c1608e4e91271214525488d80fa01940fa487f810a0394070887f0c9e1924325888d0a16224c643835b0fe5224e00b83e4911b20cc781487f98960d6c6cc485d888610ec82f485380c2237c033484f9cf20b046e94839890a28f214cc299010a20e442780170c9e1934429484f8532193c326884f10a732dc1ad8ec0909f0a64042864b10a6213c3278839090a038428588cb0a7a32041ad8e4090a7193c7648cc306b5213e324864f1d8e33041ad484b87c2072a41dca4b0f8211d44458aef08e120e63278c4106b6361a14cc29900320054042864d189a0d6c6cd483585720d5c17f82430422091c10a89d28f8b3dc415d44d38c92368214cc64d053112466e682c11ca10a6607082990cbe3e0c10f87bd0e2a110c21d84f70afe11c423a841d1c920b046e3429981c21f14169882b115e20843258299092220d214cc0851072134c12481f51076394401c87c10006219c3eb8298907708541dc44d38c9234441ad8f268533092424281f50d0a2f8480e807d05320f8e269821907c622fa41cc64b18b20d6c6d1483785fe3d7a1dac50b076920d6325835b1e1d20ce141863b0482083c1538270810b1934042482f9f2e02a2413c6491e6520260ba88091081205600c87bc8c3b1ef430e408581ce02120d3c65f104102160d3808519ee057c78541a78c9e069c0428cbf02be3b120d3c0e303da192c40a8515010a00640f681a701ca209a415c2d70f891456072815f0a2a07a431981e70c722162413c7e91dfd20560428d0b02be3c823f4c2d70fd1203e2d884728ffb1d7c2ac4065842a02fc03247e98cbe1f16410884116291d8e01b8df0834f069c37b81a70f8a131c144849b08e602f430185b68def131c845828908e61d4c35946ed87920e02042c0e101091a9632586491e81197e01b87bc8c5312440af864b1e1d12463258cfa82bf1a941418a40810b193c04240f78fd211ca042c0f70f8a125c0d3815f0db6124404284c708e6197c2bf8e491d8228242c1c53d0072072a0afc497010a192c78784c70cbd03de3278763010a038c32680f71c9239a464486ec81ef021401b80e5101e193429e81af01ee11cc2bf84f71106222c8058293026a0bfc0af8ecf1df6004410882291abd057e32688171ebe3c442c18f1281ef021440784b7035e14f432680e50db600dc04280f71df63cd43fe888320e213dc3148f3681ef026426181d30bde12dc0d7853d0c9a1b6c01b8085000a205407b8ccf1e223b0450488171e2612242bf846d0b3613dc37b863f1106111c0af8f9700c602fc054481786be3f9207bc1af0c9a192436d809909da1ff4441907109ee15fc40b8cfd1e8a3b842aa80f705ae2c3a40bc64d0db62d542448cff0d4920560d781cb0f6215fc2c887fd1e261224788480f8c9a3a3465086ed1d551d8e32580850c9a33ec7a186ed1e1d)) (q (ReplayFast.packedGroup 6 0x6ce2c8853d09ee221447188050ffe0c0c1af89b70e8e2b2c00b881702e606cc4238a8d1f712b2e2c8858289ab164400c84d50b062952563c6c50e5a1bf255ecf5f0c760a0c55e824495870a0480a8ac28ddb0a2484590150dda1fc2561c8fb02762af61e1838094ef298c12d8a7695771b4436e40978466025a55cc7710d352ade00b883a956b097c559c36904852abe13688508593127413682c903712ab615680dc95571e0c3f84aa781c63a7a551c0e1190d2a7e35e8670953703846e14a9984c2127434f4a9581c239da547c00903412a2e72080e91cf128ce0708a32950b1dc43824a7f94fe324c5314a7f81c239d253ec4791b4129ee74780e91c9529e60028b6094ef0fcc1fd8381048512a613084a894e7176434d49cf8026273a536c841106e0af2535cf5910822c0a3e4c2d714ce1f2226ac50b09a907f60fe88f50b1a142c16b84f514cf1fac4454a63800a096c818451187e618cc1fd83810a2129862c78f1c94bb038c75049ad81ca26b24ebc035035e275c1fa4a5b81c2395252ac0e11ca126d64da88f09097212c51e48f581c223d2521c0e31d7128ee0718ebc9467038c71f4a2b8ebe1d1a513c59106be229e01a81af114e0fd250fc0e31d7526ce16889b29433038c74c47fd85a21ff250ac0e51d7d28360708e40940b338c50248fd81ca23f2505c0e501c23982502d04b1b491fce07287f293fb005c3de49ed81c239b24f4c0e11ca523f667888fc93c7038c0708e3c93c3038c0728ea293bf038c74b49dd81ca3b624ebc7f50269274e0708e44939b0d7c5e049c58e5a1c6a4dcc25713c526d60708c8b06b526b60718e8a933b0e0401e42219f9e08824cbcecb0d8a3b224c8cded203237aa4c0c6c512dd25ce2bf84708347068c657496f8e5a1c0a4b3c25910a124ce07280e31d4924b616889f69127005c449492b84b20822490c0e31d0d24760718e888e331b14396871891e70384479429f8b2611a2094c70302521bfa110d01f16f208845d28211040e0a7c1e5907708150ee611183b892272b74111820720aa0812481c5e30969240682582590e4d23fe0328009203123f68258dae886b039421a48f7848e300247ac0e31c7523ce0718e2c905707a431983fb03ce100431c8533105523c60708e4a82cf059c15d48ed84ae400a475c64b1d9123863248e9291bf1f0c42181dc91b319243258e2491af28345f048d588ea2f82464c5b10df1230e0718e789013202415e45c18b82108245ec5b108e104c60a48130916f07a41fd81e7080220ae17e8114904f209c41548b587521d5a459c0d1011d22b601a8a3c914f201c0ba4899835e40021f0c3e10841225601a883a904f087c7c18ba707c30f8427a40f7898e03da3eac0350f810fa6242815f8492272a032c64f00c902162c78f6080cb057c032808501ca192476a415f80ca057c07280850c921f520afc0e502be0194042864901ce3ce20afc06501ca021444a864d07d2209a032c0e502be021403280e71da50196032815f010a3b4444c80e31cf52266325864d1dae3b3c3d6c4770ec9057e326815e8e9712e41498ff8886b038c0708e3082bf02140af843501ca226221ac74b114e11dc21a8765010a1eb221ac085086a22d407880ed01e638c221ac0190a16217421a48a781ca019404280e11cb11d2e042864b0e951eb607388bc82bf19dc3d680e5010a33ac0af8efa913f14f462147ad8f5a00e421a487f81ca038c74d47ad8cee0394042806519da057c77e44bb86ea0912056c64114fd021605680850976193c3d644bb8c9a19dc05680850c9e32dc0af8ec0815b12ec05680850c9a03840738e64909f0384419c0e71c9912ee32684ba902b1d7c37447e581c2038c71744bb897602b404280e11c9112ee419881510ee3e0c25d80ad010a01943f2858f106b22cc21e846a897702b404280e3097520ce3268085015a038443f47e581c2398a25dc0e11c6502b625d80ad010a193432480e71e7d16ee0718e92897712ec05680850c92193478644bb8fca1b6c0f6881509763e0c82d85050b760a0c31d815f048a084c1e18c9c8fcb02b404286a58c9a1a923acc4b7017918a629e88b28a2b039c57040ad810a20cc05680e7116d02b60428833106a18a428a867703da0b0440a87e510ee02b40738758815b00e400284b9035e119c05480ad08ea02fc1398241048a4054109820f054e09c41a18537011d20d632680e301ce3aa2419c6290a2a021429e8833116627444458f830972210c40a8f6f06ae19348458df09067021441980e30c9a3a32419c6290db619dc0f684bb102a3e0c82d85050b76057a40ac2d71042210441a8f6e8a2b193431486db03da02140328815002a36c478480e70a29205604280651056197c78482c11c15204625c87e282bf057c41946298cee07b4042864b0c9a3c3c31488328eb712e44e844918c92124237ac6490de910fe07188d6875f10fc45941fd81c6038471a40858c9220440428013002e00640fe83af0c9e039c77743af875e1d6c32788148eb71dbc25b84b90c9e36446a3875b1bcd20560708e42875f01941d74811810a00640fe86490c9e038c74147d985122e2a248c64f09211bd63258f268923192c77a43af8c9e3b9a042c1fd010a039c0708649075e39bc327889f1ddd0ebe32487d8810b07f41d780850a16038c07083b50dea) (q (ReplayFast.packedGroup 6 0x289c3ff8bb11a4d086e0d9815303820ed4160879f007214f46b18e19089a0a4c513886b1e9a111425b878d0435082e41b89d6836718640e04153881e070401c853d11a2054c0cd8223209a15ec16f850b0f3a22540d98d2c82a7103c0e088d1007214f44f182c102a6082c285879d099d082e4098d4882a700e429e88130416141c2848827007214f46188c2d1a5606bc1fa81cb10961fd42c48152899f225469042df8396212c2c8844d1add082e413853d112a211c2268d2a8383070410583e70c9e006400b82de87cf0064765420b83821e7c78d80390a7a0f9c765864f140a2adc26a850b04150f9e0e0879f1e3600e429e88270f82082e207888b20e20f9c79841c18416004c00c8017001a27b4505864b0382274c11989671a35070639686c50c9604741598ec31b0e18a426788851d9a21cc0428ec70f1a2e2c08181c10e35282e0098019002e0034505864f141a240468d4a0d8c9e08cc1028bb304b636746d187ad1b41282e7648ec31b0e1eb43b784b91d8e1f646ee49ed841600340988fcc93d3139c2b6845c841727a4362864b0dba1e7c01c871507ca2104282896f05a20bec15d8ec306ae082c7ac49e993da0ed44f480390a7a204c6ac49ed93c627a61da879f1e31278e0988449881e1b820a9c44902a5244e32789129077142c41d49e1881e28b24efc7ff13ae38aa413c50b104d2776119801f13a70bec103495d8482091c2ac49338c924062267c64b0b1e133a461cfe30c5a06aa267c4cf0a0a192c1af88c2924308cc00f82068acb142c16b86e709e6159415c491d8af60a041458ff687c3222c43383e091fb0b4408c48f3881e4062444c75f1111209e00c88268e8b0bec2e3c2330f8d133e39686c506be164413584cf110a222c16888e3108605cc15e875f05fe171c3a248df835e24c244cc35f0b222262461c6c512de2b1c168875f0f930aec3d9c7b30e8d06ce5ad87fe82e71b144ae4131836605cc09889e28b2b1dc4351417383fa04c40b942c9800a0b220b9c065001205cc80c8a0a83fb1654098817300ca002480c89ed026205cc032800903fa274c46187ad0f9107f6098817300ca00240fe87c983422a522cac7c9026205cc46f8065001240644f480e10b29237e03280092032274a461c0e114fd227e7e2828111f615ec1208375044e3fca423c01920bd1f260b98019108e04c403280090342002480c8a9483fb00643e44131826207f444f459580123f0c53c41fd8b2a0064098811d00ca0acc0d981fc8b2b1654098889f836627822cac1b3056604c408e817300ca00240fe89df145a237c521441984b63002098c4190262142c0b98065113d106609882b30b2a142c08e817300ca002480c841914f228b477b489f801240643238a2d0daa3cf22cac419001201940b99019003214f401c85f70262142c5168f4b0b2a08a46b68813889a212a2cac2110af60bfc4eb8e28883304c40d9850b02e6019400481a11e590f9e5168f2c82630f9400b800900ca05cc80c83e7113e04c43b784b907ca004c004806502e6204c80c83e7023a0acc461413187ca005c004806502e640641f3889f0566416c440885f11063d5c1f2800900ca05cc409901907ce047453c813114be10646428eea8263019408e82b314f2416c441900b002600e429e8005088e352c2ca861b035e04c2461ca790b2b352c2ca8dea913f23f44ee481387ce416c445803909aa019416f81b391fe05ce0b981b31466204c0d981731265204e0d9817300ca001450c8813123a244c0718cb0902706cc0b98a1914760194004801911be223c50f41b380ca05cc0d9801700320394002889f1202204c21a489f9026230a43fc4410f8121262b5871c85170c7c14582128b7700e43e041fd93be29e449041b382e616ec0fe81b311e60ee43f245bb82e6039408e8a0d01ca204c0fe81b3109205cc0328009000a223c57188c30b76227c4808485086b038c6c041fd909205cc0728aa713c205cc07284350012234452e889f08ea11dc43f89ad08e22af41418185048906ce0b98065001206cc0fe888f13c506ce0b980e5023a06cc506c9df11eb2af47af8283048a083c1b989ee836705cc07280650012191c362881303662b8a424c06501ca05cc42488131186038c53b484982e621244f08173086a03940328009210e29742858897113e220423a881910be107c22386bd0ce22e3c34f484982e6002442481fd210e278a424c0e51026212246fc89711be222a424c173001206cc571908713bd07f60fe88f5108f142c413481381c62af20b9c0e502ca2af40b9439190ba0f5a0b9c17300ca0e4440980171d9a339c4234813872205cc52d817302ca03940328ecd19ce29dc7958813108f412c6d3481382e601940048485113e3cc44478f2e87230e440b98a5a872305cc0728f0702e6006403280091e62223c79781b3912e0b5c5334173836605cc07287f3072201945658017199628548258d988723006456587f2836703940d9417381ca05cc0d9c165157905ce0d9817300ca002444789e882e70d7c2c8853d007213dc3ff888511160c0440288e31086135415d8a0d02e50b7e5028eca82e71b6c2c8874707220b7c4248813108e05ca506c0390fdb00643e044d5802e1f020d9c35f0b22059426a81b314aa142c135888511c6039403285bd0fda29dc5064a5594aa) (ReplayFast.packedGroup 6 0x19e256bc63903d618f40f48ad708b92c2e27c814095f307940f381889597079c0f485211f310c9e2c480ed056610040f283f303d2226c09f854b064d28de0198037182d27ee1ab85bc8b1316241598a3719aa27ec56585108e17142c3854a819ede00445404af583ce07a416890591f09162651b82b30b120024074806513ab4064288458993aa0acc2c4802b15ed162657c8588959707940f48acb064604fc547c065203128de0708b0a93ab28dc0748b0b146e27ec66a81e503d203a409f81410a6a0bfc4ea4a37856614445478b0b0566144454781e503d204fc19182b30a222a3c32586c70dba18ac31985b5007a0d5c0f481e5028214d409f82ff15ea28dc7bd4a8f80ca2a3a585c6390c5607940f48b34961332842c78cf493ab07940f3818713aa0622580c87b0a212be633c850505a207940f4813f02820bfc29a870693070fcc20083fb080a2d4465f8cf703d618f43198d0904e212d4242824913052bde31c86330a66079c0f48113005220aa288c62b0a212bd60f281e9027e0c8c66a4ae383ca07a45714af38c5607940f38633001210442d9818895df31cc61389cb18a12ba629e8d0c95cf11840e54ae3863604fa570c06318312b7e071818895bb1b4c8034a3799a633542c78c9a908b07ac0f38a36814b07ac0f280a510892b6e003864695b3018c7f7806095af08a40304ad58c5607940f386330312061c1bf85b2952f10042028a96959718e431581e503d20024208813f02820c8c2a747db88020fec20283f31595100e1fd84050805010623a863d0c66104c824804101c2091c33287db01ce04c466a47db82621f6c56a80e719192b560f581e51f5604c456a80e718e92b5600c813101ce30a422688ac8fb704c43ed46658262001433287db81ce32fa020cad5081e1b840204691806a320a161c01903d607a451e8003088e20645c880688083091c209863d0c66412456a82c308da2b5c1fd840504e21a5c34881eb03ca010460e80b7182e006460a87db0ce208540d3899e8fb7104c31c863d08b9010620984750c7218f43ed89bb008220847b2821508ba19c23edc40107f610141f98c4513962694633404180261f6c10f87bd17c200bc020807d186d2b5e56a840f07192b5620988598c7a18cc5d184aa8587103c1c682c28cff1b3433f42c3882618f4319904907f61014138869703ca079c0c4803d08260fec1f98ad307021b7431c81e70c6607a436582c30dae2162569c03d06f61b7436386d310552b2e63a89cb16a126560b280f1132a26244e58c28958f00a417d8678958707ac0f48062956f15fc1ab803c8ccb07ac0f48664954f149c296863e952b1b441654a8d8d962bd253fc0cf04260f442054a7988f2170253bc5750e6d16663bd87810b32177c50546638da2198a533c2230f8d298e15680de8a1f193c28741d3879a050c0e94a618e3a1e6252fc3671dbd036e32a820481070e9c04180db0c5e06aa06dc08301b52976128822b04090ec61b9824485d71b2c17583b082730d1409c4a5b8e4e18fc28e87088d430d04350471186821e243888fbe94ab1dc484087570c0217542da430b86160b84165431d851a0c72529c01d02aa41ba521c111022e17840d54a3b8d960b3209cc571027128ce83d84f4876b0a1c1da4a27944e3a24740858d1cfd289e77985930b223b92405c02d1015287e78b8f09090a367250cc641059928365068f251d22164c78a4a0d941a16442c68e8e941b298474c4a0b8dae03cc28049498c222522502c0f30a960c6c0a349ef9f1a04d20ffc1ff030d27b6154808304e1229605a88a50171185e36b861693cb1b4416749e38bce06aa0a2c1450bce0ff40d549df86de0dec3cc43b187620b324e9c6c90a010a961e582a5081526e632486bd0d3e1a6c1d485df0ef925be3269018929315ac34148d591aa05e2381c9e50e05247623c846891f706740c448d5886624fc280489f892e10ba44ac591114d18de7e586369097192c44348378da23f22409c23320e5200e28583e08feb103c7c8478f833a02523aac40f1f251c562078fc28713039c1c441738c9605ca37dc64b158d186601489b88aef195453141e38d9e15da081c6490205048e0f181228b1307a40f381128a1309cc0554507833a061a267c34b05f9063e2bf818e843704ec2bd88fb04360f0c4f743b584f2102a16fc7710ea90a2e22388d484370a047e288031239082e12d8850838315fc45341b389721dba0a9c1530026006400b81c1041606cc29e821b0c9e088c5d9857b1a3a1d6c68b421b9a863464314888510e602146638d46841704c40a9800d1f99054e0a9879f038214f410583b51e96086c6b2844d0c9613b408e85550f3e00e429e87c1039621ac2c884451e9e12dc0d0828314a6252210dc2290d1a15ec17f89d71c35082e0a981c1007214f40b282b30416278456189df05fe1a340e5884b0b2211346b8420b82a6278c01c853d07ca212c285844d1ad9054e0a981c10366086c32586c505be113423e850512de0bec0e0821b0c96054c0d982df089a11f42828ac70d8a25bc1d2828b0f3e14f4267820b1bc5133e10d864b0382054c0d982df089a11f428286c512de0b4401c871514d50a2e2bd8fc50516089c37d42df8e5a1b14325879f0a7a309c16f8d672032227c69389d707ca0bfc282871b04221e3c112880c85bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32420a6c29700a632443b8845f10f601be0f581e70c7a18cc3dc84ad2059014e14b840103d6079c1fd86db00a601bc61c80230f72023c39382fd08ea01044c58f87191231fc282810f10d232343478c8a80df0a5c0f581e500de01e66318fab190501be0b3806f00f212dc02982d1052e064c64481a7029a0a5c0178ae0834f0a5c0f581e9034e00bc60c801d00c2018c0dbc215088e16fa0d3c297029b292c23a814c8327059c0378079096e014c1688297006e043c64687c10f7a222c42084f50afe00f41ab82bb190e262c2398c7f07ae322a0b3c297001e0054519410f81ce2b2a037c06f00a60b4436d829708020fec282810f191a142c644803700563e1c64382fd03da246423a8a6900061ef43eb8841160601f2087c50500f212dc02982d10db610040f383fb03d210440738113001a00a400e82fd13161b5c0878a0a829b11e42378c8a821f0a5c60c802f190201ac31586331eb2091c3c485b913b211ba03cc10f03da0a5c534807881ff061c0c483570afe2bd203cc297029a322c087807900a603fc3fa414d852e043c0a68c7f03da01e4282819302ce32220c9c505052e00dc29083d71919059e23c842114962c84433414d852e043c7d78c8700f2014c07f80290a0a07940f38af90afe061c1ab8af5191a14840b68c8914f2322a087c0530db610041fd82fd13160a5c0878c81002a014c16881a703f1043e14b8c7f00a601e436d840107f6320417e82470492323c029810f01ca141436d829707f618cc3c48c950efa0534430888504d632342908c89174e11d40c9414d852e21cc4df8fcd191501e6037805305a21b6c14b840107f601e464082fd002a3e1c00e8c19005e05343da8fcb0ff1053614b8c81002a091c7ac4079813201ac029829703ce07a403c824703f608047d78113190e038c073906f18fe323460c81fd1396322423a891880f301e431e80990c56132c207829703ce07a47d780290226038c07380650a2240646494079806e01bc02982d1052e07ac0f281e703d226144b5897900f23ebc0148c870226038c3de8c7f1082059a037c0530db60a5c20081eb07f607a40608c19003a01bc7c3851305f901be037805301fe0a5c06084491831030e00a8f5880df141414b80c101860264315840107f618f420283f3191606dc01b85210996171425c82d902ca01bc0a6807513e9053614b8c8d1916303431581e503b6079c31981e914e226a456685390ac205343fb87fb0f3622740df858107820ecc5678ad115621d4c2d9406f80d60a5c0f3863d0c6601b4038801500de2b246408a9304b612c216cc297191a322c31581e70c6631fc2da858f07ae01b456741b7852e322c02985050182306400e82d103d607a4644801708f2108443381b7131e17220dbc2971fd21a443e0416d83ca079c21140538db605b40298029036b18e40f3863303d22c6c08a405382da2ca4596829719122c7461c8485191e11d436d863903ce0fec31981e9022a14cc0298ee30efa064e32486a280a70a5c0b68b29165a11d46448b1d187218e431986db03d2079c64081150a662eec63f847f09062c9c63186f3181a07ac0ed824708e211bc25b84f909f619e400e8c190182014c0db819312ca25644b682d90ac21f344364193805e005c0ed8f5905b2064a029c0c1005e005c0f581e503d202a44ad87df1032217c4cf8053083d064e0c9802f002e06d40db84d50006219c40c841f133e113c10b8630963b05b436d8b1c965b11d414b8c8903d6079c6458b2b88f211dc61c8c8f04c2024a594c297164e318c379816d19121b6c31c81e70c6607a408a8b1d0a6630e407380170cf2108400e88671403280460c4b2783d6079405a8297051e320a592c08f163f010439344238b5a06220b6c29703ce07a4015811515d614142908c7f191a05b40f6865b0412091c0f98c39163e2c9427a857f0b1e322c2388fa30846318a592c29711161f045908b239f46318a590c29714022b867f4869088470a5c0f581e908ea108c4e58ae0963f0a5c0b681f3187207b4534c00f14673fa464141f383d6079c3dc416d852e00ac33c80e5190e07a40f381150a4232345758c7f0a0a320416b8b1f02da07cc0fb8247002a1c9c61c416d83ca079c410881f1f0620fc27a8a33057605b45344b1f852e103420083f3042a320c326821113aa0ca258ec63903ce18cc0f4811500462c6e29980e70cf12c6614b8ca118de229c64440db84b6036a56cc1eb03d22b6258ac37f0b6200f2589c6d506f60b3a588c37b02a1286e14b8a1b15d23232587c40f0012104456a8ae2961b0dec8454ae38c5618cc20784110b690c9e83c8054852f0c9c14b832701d62b8a585c40f0e012b0e0988cee954707ac0f3801b011d0c9e193811d154607a40f28327199604fc1918cf09583008422b8ac29523003c3de4a37813e028c59e4297852e338a4b4c6390c7a25a24c9c679205e044a4b4c45d12d1226e23a8a3c8b1307ac0f38a911582264c0398ba0864f2c2c00e858901da2c34585832703ca07a409f889b09f23f1417f800d03ce28dc49681149617162458680ed03ca079c0f48b0b02252c362c480ed08220acc1fd83f3007a2c3c1c086d316220c9c20083fb0c8e28b45864b118b1203b4369841107f6101432390070c9e0e541389012961f07940f3858901da0622586c64f05fa) (ReplayFast.packedGroup 6 0x343416886790dc22bdc0148c29210e03044c1412581c6077204fc1e503ce11c40c480f102623402037c071013e01bc006801300320804052cc1518823f3c623406f83ba027c22f807100a607ac0f2812508ee01bc1358c4b057a311c4208fab0f7a00d461b406f83ba0294579807103d6079c17f806f012609840c28cd880df014c20081eb03ca0fec319840507e6312c62b8c4718ba3eac8438c370efa316401a806f0f7a1c5c622412588be02940f581e5024a3eac09582ff030a41b461b418583d6079c04981f303b608ec54b412b83d607940928fab00a6113c0f581e5024a3eac0f38c370126091c224409f83ba117c052807103d607940f381e9002e11e4092818505fe04ac4d389bd12be01cc4f8823b0892027c4ff412b83d6079400b8479024a3eac029847f023e04aa23fc1eb03ca005c23c81251f56014c0f3897714de01cc224844f806a04ae541812a889307ac0f28fab00a6079c63682bd108221dc4e78469182e15fc7e78665031106160f581e503ba01c400b8479024a117c052805303ce0614227812112ee29bc039844915f5113e0f581e703d2269c4af807313e2112611d82128257014c0958c6d0faa21e2092c29708020fcc19281251995061602981e503d22c5c50e811f0f6a21cc0c2812b99e611a40f281e70afe16340c480f119dd049602981e503d2339c0c2844908d221e43e08125025626f2224c1e503ce15fc2c6818901e233520c2c05303ca07a415e8b17143a210408f87bc80e301c466740a58c5607940f38633007a270c0c340718506014c0f581e51f5631bc01a807119ea33fc0ee8af30c5618f426584b9014a33dc0788af90afe11ac43c8fdd0f810296315863309da16342d980a480e333ac02981dd08e22694637803500e209cc1228185199e09141ab82131f9a0bfc0068a8280e311c42bf846f03ba16b44d28070876718dc3da407180a631bc01a8cf7096e0a5c20081eb03ce0fec20283f30b8a14f40e584f7001a220c667808f1f2e0a0c62680ab00e22ef20eec0530c560fec31983f3070200f42bf85b908de091425b827303ba33ac6508cff06be2f0417ec9a518dd07761f983fb070218ac319803d0b720914139846f096e014c0f581e503ba327c17e80170fc631b47d58cca85fb09ac62541dd87e60fec1c0862b0c6600f42dc824504e6090c23784b70afe14440ee86c907660bf403586dd07830fec20288648767014c23784b7196209ac63080170fc60eca0eec3f307f60e043158633007a16e423781dd078209ac63043c1848a09cc23784b7007a15fc17ec9a504d6014c61d89cd186d077602983f307f60e041228273096e07ac0f2801703ba32ac3f18c791f56337a0eec01700a60fcc1fd83810c5618cc01e85b9048a09cc25b851105fa269463280350f7a1ed441088411f9602ac0608c1b19363f3c0ee8c9685fb005c0298273096e10443f180e705fa0d7c1d9c9a518f90bf64d280530dc2305c0188a811f22319a0b3c50f184902865618cea80f31f542e5405380f200140508475052e014c64880e7191a04c464486570a6210ca03cc0a108ea0a5c0298c9102ce195c1db82fd052e059c7d18c6300a6324432b840d00f2322c31586330a0a147c6468ad518fe16d42c7803d0476029425b8a39192a3f0c58042fd852e059c0298c910cae103403c8c8b014211d40f581e7012630e423d8c8f0d461bac14b816700a6324432b80a108ea0eda0b3c29700f2322c050847503d6079c5958c8880f30a5c03c805319220bf432b86dc80f30bf414b83b31872059c0298c9103d607940f386cb0d8a1b2458081890afe0f0401b807887830a5c6468a1b03950bf614b83b3187202846448485191e103c02982fd19210ece050847504d707ac0f3897481430a5c1358c39164e318c1d98c890892272c60c80a1006e0b0a050c2970142322c207805307823242224c2970142322c2078053192211241e0cc810cb2223c1e04449852e09ac61c80a11916103c0298c910492323c17ec65105f905b6078816c8847091c80943c1852e324a1d9c29700a632440508c8b081e195c17ec88f19250b6625b850884d70a5c0508c8b03d6079c4348c890497008c10042038d921b72100c1eb03ce2c920edc01b163e2a8a0dfc6c70c7a18cc323887b0ca212aa0d3c0070e4d05362068fe68143117c14b862b0c7a02845938c63099612e40a681bf192a069c0ed829708be18ac31985b90b66014c64886c915e6191a0edc63d0c6600f40528c03047612c425580270e4d06fe14b81e503ce06fc0ed824b18fd076e0df803d08be18ac319816503b616d20dfc297164e318c25c845f0c5618f426580a10c660dfc63f906d001a06fc0ed85b5014a300c11d87270961076e0a68f94837f0a5c0298c910afe163c4848c8c829b0a5c029864b1921028614b8b23052e053464a81a708be18ac0f581e50c7a18cc04c81bf0b72076c4988907099602844a741db852e014c648865107e60fec0a681bf08be18ac31985b9007a221c1c041bf88be2bcc071829700a63244328845f04062b520d3c2970afe164c2c68c7f191a03c457c414d852e3e8c631814d032712e4233414d852e05346408193191200647d18c6300a632443b886c70ca207ac0f4886f10f2206442f8ba7083a1414223870505a207dc10a80691401064e14b805310f6)) (q (ReplayFast.packedGroup 6 0x15fc25c84648127014c01f806f00ee3e8c6378ca1035e00d467a826b189a18ac0f581e50c6611ec67c825b196e00543d88f9700e201d448280a7015209cc25b846112fa16d435886d30d16191a038c053006a0fd4403807080ef00fc1358c4d012601da04ec41115b9024e01f806f00a63e8c6008c6f035e328201fc03f001a006400b8013014a01ee0f581e7011d00fe037803f117a014c238846f1f4615fc2d584b700f631d4632815318da3efc1418c6880f7014c20083fb080a0fcc01a80510f462cea028c8a71fa61f8a01fc05100f6024c61d8201154600fa049c06f010b038c0f281e7010901ee03781e503ce01ec071808595fe2b5203dc051194a3e8c632807988f241b203bc077096101c60d7816f156e027a028c06f1f460494038807900f611e40288085149614143c488b6810b0494038806f1f4601e403d847900a227f442081e703d200a40428a4d0225021601481b505a23ebc073824314420282028c0030fae079c0f4824700fa292c282811505a228f47ac8447010a272c027805118ce07ec4ed4085810a307445b801d1f0d02160f481e7022a07ac01481fb022601a40738131185101ee037812500e201e47d1806b00a618e40f3863303d2341463981af00ee12c403d84851a06096c65d8f5905a20b5c08a8ced0bd614ca03dcc7300a607ac0f48aef115a292c00e84470a0a06d47c387a500d101de0f581e503ce01dc537807312ed01de0f581e503ce01ec03b896280f33e8c029808518e606bc049807910a212c468182491975024e7d1806b048e0f0404e825b01261214681409d848e1b1c029816503ce0fec20281e904e232ec7ac82d1022a148c6808a5502a60dec67640859f4601ac23c8085048e0f040498f951f46014c0b2862b0c6616d401e835706f602740a9858f114e31b204eccbf0fb60b0c6144093958e277407381310fb630a2042c4790d8e27f441084d510ce21e40f381e900f221445258a3d0a0a045416880931982021465f80e716b9024e223805303d607940f48f5903ee092410a8c7700d206bc61589bd009e25da03cc6510b2901c6038812500a601bc0f581e71f46024c3dc8c51186e1f04453887910ce163c62984110da6401c323806500f1024e0378fa300e20494029840107f610141f9824b18a230dc62288a70f7a15fc2c78841007a314c1bd841118963dbc62c88d118b901c6092806f06ae3e8c0388c69007a1f0443388790c5618cc0b285b50da607ac0f3809d108a024c1308cd916ba334a04ec09d007a18ac31981650b6a1b4c57183fb080a31440918273090608fa091c81100a502760f581e70f72311a03ccb5d18ad01c61ab8ff480df01bc038817100f20274091824b00a607ac0f28c6118a2164c0c288a7186e3eac623412380f205c40378123024e061600c8184824f048c03c809d00a611c42bf8071114e417461b412380de05c403c809d02ca014c238857f09f61b5c079807103d6079c04987b90402076c00688a708fe00e400682471eb2000c1688819059a07d411d82151f36083c634409d80f205c4037898b187608040ed803e80f301bc0388171013a144c7d1862b0c6616e400b805300f211e46528c73006a06bc093890f01e61b5c281807b0a6a275c7d782ff19760b2c08fc2d1018501e631586330b72005c029840107f610141f9811f024632946588c651676163403c412383d2049c6398c7d0246164c523412780a6049c680851f1a1d049e02988a7112a163c683412380a631cc63a88d3024e173208fc62b0c6616e400b805303d607940f480f30dae140c50585350a0a047c6078d07194a31cc0d788a70faa275c4de89770b16161443383330836159c091411f8c5618cc2dc8a0b0a0a005c02981e503d214242888c650b262d04523811f1ed5144600b85108a3f164c4534509802e014c2848c7c8a27262c037451180a6142601a8a4a813b01bc4c5905d013913ee31586330b6e11c204ec62b0c6611c42db806f0dae103c035809d050609041fd84051f5e120e8038270813b326c029840f02e2005c038806f0c5618cc238857f0b6e229c07980390f7a20847d78c7b18ce31a437081e309060b4404e417180e201bc4c58509189a05c428884710afe262c0b884fa8a23328467f81eb03ca33d42c98b191f56333a284c06f1316328467f80710c5607ac0f281e70c66024c047800d0a1233d42dc8593007a2c6411d80b48a1307ac0f3808f001a11c42bf84fb934a2c62258c1eb03ca079c57d8a6500ea25c20b8c01502e1120e31c863d08ba305c226858888ff25a460e41dd803a044a0c2cfaf188105c67d78cb680e30d5c0378faf00e209ac0a582d10486091c7fa812502e231340618cb682e311fc09287bd104207e465941258072014a04fc035035e05c2038c03d0c5607940f386330b6e03bc0c3406f83ca079c0ee807100de0d5c0c380f1026209141418cd480df01c40ee806f013e04940c2816d19da334c0298b0f0dc2309c4e78a6c830b04940ee807100de027c587857f030a120c57b88d119e1120e56a826b15ee2b1c227844908ff005c00c8c40889f014c0f581e5006200d47e6801d183e3eac60b444983ce07a43e087bd1116210427a8a9d057506160ee812515aa01c4037809f02ca09ac095c05319de2c3c0f581e51312005c66a8fab18ea00d43de88410576) (q (ReplayFast.packedGroup 6 0x13c63d4085809e18ac31e8085007a02243a88fa309961acc1418ce2810b18ac042803e8113284c01f406d8da2284a027c03f081a013c0368fa880f71634234406d8c9a00fa027c03f0c9a00fc206862b07f618cc1f989d50d9e1b7480c85b9133901061f98297011210040368329009e0034020803f00f6103408780a101c62754580842b116d01b67af806c81430224027800d007e10040f383fb03d2264a044c06d008200344c58089007a1c9c11d82131316022401e800d01450226020803f03ce07ac434862b010b18cc08785b480db0104006872700da00fc0f381eb10d218ac319810f00a216d401e823b01120214050408980760222051c2bf01ca19e2050c62b0c6600fc0f381eb008221a42da803d06ae014c0f28c271852306c0d7858f160e25f405187ba8113013c6598011183d0216560803e80db3e8c01f810f18ea014c0f5853d03ce01044348c73001a01ec23a805111a63192028c03f021e038c56a404f83e6010601f8041009e00540078ac11839013e020803f188200445608c14808300fc326800d081a10040f281e707f610141f981e9021e3ebc0208c4b16a231744ea80e301fe2baa020c3bf1f5e00fc087864d081a014c14b86390c56003c614808513aa01b42a880410a7a013c0284085801e30ca036c00d03d2079c07181130a0a2bac1688faf007e043c14b840107e60bfc1928fcf1852308c15c88411f0613d42bf8af880a307ac0f38aa900da2632027c05303d607940f381e9025a26ac03689608083014c14b86390c5614f42a88040809b141482d404183d607940f3897b00da29d201fc04f007e013402086390c5618f402881e503ce013c04280890376103c01f804d00820fec31e8633096a212c324877d01371af434e40898112038c0424089809e02140b68165007e013402086390c5607940f3863d0312061c1ab809b0112014409540898112013c0f281e7010a061c1ab81890afe113c2244089809a00341008088813700fc027857f010a05b4026804100a618e4315863d19de00e429e81cb00a20222042c04f007e013402086390c5618f4319808500a212d2042c04f007e1274029804d008207ac0f4803901121f0443380850136027c050844700d208a467140a1809a00fc23a8be11989027e00f850e810b0134027803f093a0224042809b809e19242078fa9007e12744ec86cf13a90216042844d1865022601f804d0082003400c8017002631042878c14810b014c01c804d113600fa037c09b0d3901460118a5a809f18cc31e803f095a092c026cccf009e01340f581e700a21ee465b8011184a00340f48ad700c50146027804d001a00fc31e8633189a00540078cb7184a4124287404f80a607ac0f28035199e3eac637404d809e15fc02684b700a211cc01f86390c5607ac0f281e70c7a18cc2568859145e00140464051809a12dc027857f007a0d5c01f862b0c7a18cc65087bd108201442568cf5095621645848593034e33dc67f86d3037e2e1c3238cfb196e1a4c33e8f6f0cfe277c6754051809a12dc5e8804e809b013c2bf81e503ce013456f8085194200fc029863d0c661f8c139904904810136319863d007e0134256804f0afe01bc3c2805080df013c2bf809e80a331bc65b86330c7a00fc02684ad0f6a3f2c0018819096a3134027857f00a6328403881af015201cc0608c25003a014467b859119fe07e416881b50ca22b4a028cc4d07f607a4073811f148501360378cf5009e15fc0f281e7134a013456f8ca0809b1ec480587b51f96000c40c803f00a607ac0f381e918de1f8c0d782730152014412380890f7232dc0fa8215009a0184612404d842a014c0268ccf0cd204ba037c03f08ea27d2027c053014231340278c6f007e048c42c87270036309401889bb096e33d4090847500dd048e17e804f814231340f581e70f7232dc0508c4d0246049c3938247009e33dc0b68ca100a600d404c812116323d641ab82d1007a052c2d58ceb06be33fa093c0a100463132091c053006a048401f84751ed633d2090c04f19ee029600680e71f8d02860278cf7007e18f4319806b095a028400680e71f9902860278cf70c6618f401f806b095a02840278cf702da090c1ab8fa31631028602980390c6618f401f806b095a12d41238697014233ac12d8cb7014a080c67d40a585ae030a050c6330c7a00fc03584b50d2e2a92049c6d70a460bb4382404f80a600e429e81cb009e024c01f863d0c6600548248cb68127024c0278077002a003c0b38cb6813f07940f38ade8127003403bc58300a501be7b4846480a3008c393404f809e313401f802310b21c9a027cc4d00a200f41ab840f09da014c14b86390c5607ac0f2863d03d2154429e899b14ae2d1c0908bdd1ef633ac1628487184a11740278bfa80a301440068727007e103c1c684ed0c5607ac0f387b9196e004461281df01ca20ac3638ad880a300fc2368051137631ba028c053006a1e8a01fc03f00a209ac626405180ee25cc01f8051002a003c65b8c251f9e333a028c03f012631bc0378077117a3284029846f096e0142049d05d00ed02167d18c6e80ef01bc042803f00ee3e8c63780530c5607ac0f2863d194206bc0498977013e00f411d8b05099628da04fc03f1942014c7d18c6f03d606bc0f2809312ee09ac62681e714de01b43ea887919ea) (ReplayFast.packedGroup 6 0x9ae00c8679002609ac1918d4a84d7061c17f80190cf2004c0f48d3f05a207f40068d2f04d63f1c6a2426b802600640fe81cd001a00040a9853d1a6a0ae40ce883d04d6402c31041e98026006433c81e90632352a0f4c0190cf2004c0c382e103fa352c36882cf019e18e20c3c013003219e40c386631a95061e00980190cf207f40068d3f030e34d400584111a8a054c697870f1a95061e006817b003219e40098d45003219e400981cd1796141400681fd033a002c7e686451a861a0c3488a391a9a2d5451a878d014611443ab81870646120c3b981e88d2312e4690828f211229042284683803219e40098d4a83fb104c07280e701c607f2146c28d04190f361e183cd030d0f4620d83d1030d19f6072803c85eb0bd40384679801a079a06ec7ab01ba139434f46718c6a40d2334c02f018220bc3d846658daa16fa31fc1ad0a6a051a31ec44509de11aa31cc41b042518de1ce817f13c507ae1cc81ea80b713a402d463384a24114038463185420ffc1f8812a8c571cb436289810bbe1bfa30dc3c30412081c1a181248c272a8450b85690c0f174c39245ed8aea21222f2c49720b90136206845700422894026800a8b9f11e446b45cb894e046a2e2c655001a082435182d11111170629a900c8b7f0dec189c2cd06260b3a2d7cb8b15321aa45bb45a18d9e140427f85970a8201d22cdc5170bd916560d7853d1fc905f636586570e0a103401580e5147604641cf817d13c5162e242901c86270d041228243201e015a163c0eb06260dbc16342a7805218641038209054e01c22c4c80b00ce041c21840db84b6036c1218241041240a4150841a8b0b40a42c0c23f04811366015842f02f2136410e41e183c2045a2bbc48504921562227c189089e06322b0c6491b7915762bf85c082172d8c2d7837f021606322abc6950ead0b6e242824905b5153e2d890368a4b19042d685250a0514e65b981128a4b19042d682010a01147e00783f48a3b1b2429184fe8a330cbc1008a0a8a2703ac0c190611409144607782cd1932015a0e8c6d503a207cc2ae41d587aa0752287c78d0d5d14261a7823889f70e041e2824089eb1dec1d48b6889af0f4c3cc44b58a320662258c3c3024912b61cf80708907002400381190bbe1044004840d000e184c08c40cda0ce23bc066403d807a2a3223fc6430ce219b4150835100e111961cd846186ea01c21fcc6c90a461fba0ebc4550f51037e0eb89af0361016e1fb83f900b6058c33080de86a70d4c2be8fe2889f0f1c0ec41d58c1e0752224c5dd09c201d201fc4e5007d10ae2be83530e6d033626b80cc88370e641e28070881720fc7c088e5057613d43718746821b0a0c1228f5f07860432202c6bd0d59100e4078b7f0b620dfc42b440189be298a0e6c013002e3462059c1cd038602cc122901507010fee3248a9e83fb34fc6a28d4103fa34d21f9c57909b601d21e0c1c3027d0efe30386ac876b13ac35643938c12153a1c6c6050c0e1aca1c2c609027e1552116c019045a07e20e9c1d303ad0a7600c8a88819b0a74066424b81ce00ac290824a830728142a5804103060cba1adc0650c8d0cce3018609065d0ca6448884d19710bf61bc82ce83ff0da40ff42eb83be3f32162c0e102aa0502161c4d9054b114c217429787ee0d24521426b8222044c16885050e0d09a625c901a8497092c27f42678bde166c03a4265859e0b2c7db839900e100f601e82ea849700f446a423f807a0ed210ec03d154d080e01e82a4840300f44a441fb807a1a0a0f9c03d0e2107ae01e86a083d300f453f41e7807a244a0f2c03d06b5077e01e857683b700f482541bf807a17920ddc03d0a3906d601e85ce834f00f41334185807a14920c0c03d070905c601e826882df00f4406416d807a09920b3c03d20d504be01e8fac825b00f449f412b807a3fda093c03d2065049601e8ff2824700f41c94121807a4102087c03d123d043601e8c9c80af00f402b40ff807a1682051c03d13cd022601e821c810b00f40864075807a18fa038c03d0815014e28585c080a3142c7ed404f80261e72026c0f90c35010618d89e4807f021c295403d807e079c0f5803d10d201c201ec07100a600e40268475009e00fc0f581e503ce05b40208357007a061c2bf818100a2090c1238403132a3f3c66a4041807e013424a808519c611d401f840d00ea0102042c03f009a125423a804100ee013c58a898b052e23d2020c04f162a262c0b6804100a600e43de88af108207940f38089010a0142044c03f19de34246878d0b0ec23dbc15d8687197e0b44123808911b901de20680758cae223a028c0530a7a01da026c04f00ea013422f8050810b15fc56f404d824a013c020803f00a607940f387c1111602142bf818908e200140328d01009a10ca042c125009e262c051805319de14f404240a38082013c3e0888b007e079c0f480ff09ee028a07fc03f009e014c0f381e90a7a028e05182d100562baa051c04113ee0bfc7af8cd481431b3c32340898cb600fa042c041039633ba03bc041039501d6087803e80e30144027c03f021e013c65680711a2a0104686859100ed01c60278cad010a2694038407380423f32038c053011206bc01f81e703d60214434804f0c720a5c31585570082079462e8071021e2ba44bd8075018201cc59f8c3315fa100c7e78ce28113)))) (q (q (ReplayFast.packedGroup 6 0x924061470381a21c9c37ec3c701691bae06881a48d1f11d43474115822e045407183ce89f713ec12146a78b2e01d2349c6430dc1147623b8a89083a1414223851c8963091429f812e830f00a432780e505d2061c8398a9509620822273c72d0c960c1433984e708b91a2601585210f511626179887c87ab00842c443d187e20f4206fc3d501bd1a0e20789a28cd310344b745298a521c0a27cc01509f115de00b85768c77003c334463384ae18ca0dac3db036905f6298817c821b18ec08642678b4a099a31ec40f111d061e07281868c57038c34942c9881e0b22135c64304d505fe073817e8be3008c38745eb8c9618aa06dc65501b5166e073859a830703ac0c141cd8032073217ec0ef05f90d6e004835a8587193416145db8ca63df22b8c019083d0c2e072830a8ad7009c44f4525803e2972110c01f044113a6325898089630d0c258444981e21492200c57308910efe2ec8688808303ac020428f8e5a1b1432586fd074a260202ec4e900ba2ab20f3c1df001504d620687ca814f007c7e64047911600cc02387c08097001478481e71db5011e00780470096029c032800501ca24046cc40a78096011c1df800f0a7a00ec0328005014e0d7c09a8595120235ca09ac0051116210c1af82bb05a2081c1048817035a0a2405e80b504b21002053c009000a24046d290191b4d012e02383bf002214f4032800900963b2c80c8ecd06be205c0d685951bba0a2405e84b7098e406c761404b80222852023c3bf0022220c7ab80330a7a402c7cb80e50ad6029c023821305fe04cc09a804b035a06bc22287591bbd011e0088273051e011c6ef40a78ad60efc44182830ae1011e0d78047014d15c629e801120163d5c01980650012084c17f8133026a1ffc02581ad035e111425b80bd132115ae00281e6877f038c0988011077e15ac032800901ca0c747439019157915ae00280e303ce39f21dfc0e3001e00440328005086a240473c43b588f616347b540b789820ed405b41138ae215ac08943a1803241b219fc605077d02de05b84c90741059e11b8166808b0cfc02243d39ca614f479143a1898201d21bac3c500ad095636387710d06194437e834d0bb60e8412a807106ea1d5c12283d300ad176e32887710135053e6ea8def1b86054c6f84045808a15a4400814e8a3b1bec49183bc83c70b5c1248f6f002a26c2034c457144a171c119806882a3078c18c81508a232c440f985ea870f0de45be851104850c7e3e0886b10f218f430f42e7863e0c3403842e385c60b9c038417f85da28ec28e8523121204542f8817f0bb62dba083c653092a360c1c381068b931b3c2814107876e2ea426d821c80d3041c03442c9804a0b2400541238caa0ff40918b8a8aa7006472080131a62027c00c8e41002e09646bc426388ee0142051c643081a392405182630026006469889211c81098e2078e4b04c6393c2068e49082239342a986eb10ba2cc22c3c37f0315154e2068e4904c6393c729840f1c9611dc05184111c9a190c39689810a0a170c46585531ca9098e2c38e51081a39242088e4d04c6028c2078e4b0c86394c396898102e622442828771088e39545ce841e8b0f103472484111c9a098c0dbc50b0b0d028e2088e4d081a39240db86eb0146393c131858790ba16063e0861e84c7004c00b80191a621ca46bc40a3882239340db8e51081a39242078e4b08ee1eb471785810026005c00c80511a6235e4720857f0b1a027c13182ef118a028c72a4581881a39242078e4b08ee104472681b71ca2394c37582d100a62a242bf858d10c6395445488150cfd06de0db82fb1c8106de168840d1c92103c72586450c860064729872d036e141437e875f074a0bb41798e470b0e393c23b8559048e16022c3c4110c8a040c10a866705fe1c7438d856d0b0d06de39682d1081a39242e48e4f112206dc08145c98e5a1034724801905a2103c725864508ee2a242e48867042a1f0c18281f90d82091c121824103d61a9c38d477388f2014a3a9c019045a07e421c88211f062e323a0c85f11b51ca604b8e40817303bc3688379062500fe1448241007e02e2393c0d111491c5e15583048e2300cc548470f833a0232383c7710f9d028620880a082171044085800a80ff1f5c42f807f084206447f047058b521d721c2c41100120e1215ac941128e0ad44a246f380322042375cb2f1c991aae0a882ca8adb15b42b788908d53193c7ca46a3891a01d2341c6c70ca22a1230dcb6b05d2186c6d442df8d8e0b7a0a8c68302a11a86078869d80563f3234bc59f0a311a0e1cc8fb7019e1a0a34ac64d04951a4e0ce8cda89f3121412489a1084105fe27c817f02291a4623b8b9908d11a0e83b80708a9b1b14396871d0a8a153403a44bf897e11ba33cc6d3049518e60aa813e8c4305e432087ee89d7123410e448385ae27da18ec02d03cd09ae032800a841b0bb406441fd8d8a192c39683bd0e3613ac1ea807500e20be431541e985da010a0c3c2e91589025633c8019002607f40068fc70cf2004c00c81e91a7e351418e8d2f001a104c0e681871a96054c69a819d0a7a09ac0fe813b019e348404a84831a9a09a46a1840f050623443d2820c89071b3413a878d0e821ca438d81130e621cb4299431d803219e41358187001a073483b80cf063a04ec3558070859f163c43b8f831069) (ReplayFast.packedGroup 6 0x3ac4747804d1a720044326840d1f52191c74d82d7052a0bfc3868667042a040a109c16f00ee3aca0b7ce7f1d1e3a9c759816f1d5e084c75882251c6a0c8c14a42258266142c747853d056e0cc469c87671d35084e753827f0d8a3a3c00c81330e5a08a41138225054e1f0c30f8505051e0b9c03886ef042509fe00c821504533a3c3408e3502660c14396864b0ce6111c23e8505051e13a417986c105ce0a34038416f9d1e04cc157821502de3ac41148d390e160b4416b86631d3505be1578e8f0ca21cb41148227044a421c35e889104fe05bc03880c50eee1a6a157ce8f003204cc3408e35055e3ac4285847d088e0fea157c6bd06090a9e74784231ec90a66123879c852b3d7c747427b85f6214419a805f0229088e17482c7054d04560168531022a24620fec6bb0a6a04c431c801d03fa111c22c88470a9a141437d85e7126907f635d86090a8a055400e83bd1422018c157823703f9088628282fb09d1084628284e88337141417684e8826704cc108819b1d1d08460998e8f063a34e475380131d1e04cc3fd8e8f0266084469c8033125a299a099ce7f04223ab475981330a1a3ac416b86cf0d2a3a9c00c82191c6a00e4747870f0d1908662088700826710fc7598d391d5a1b3c09984ff0a0a3acc1088ead0d9e39fc09983f90d2a3ac475382d70ac606520b5c32f02d60c6c5028275066508467598e9b04071d3c7474195889a15c2099c2111d5a3acc74781330336193c5ac81950b6e080a108cead1d66150474781330cb20884111831d09cd080e111866f13d209ea099ce7f1d5a3acc36781330d2a3a9a099c6ab1d1e0c6474d8ead0a9638d401c830d0e26151c2a082110a6a0064241803b045240441018eb105ae272415c8667052a20f4420900b043e04cc14c833b04321f4441442038c960c14339820308b2146c14744838032104c3558e8f06323a6c756854b1c6a00e410887f709063ac23fbce8f1d5a1504273822505ce148c14746ab9d1e0844355868d1d3634e400887f71d620b5c50186668fef3ab4364864b0fee092c753421184223a3c3fdc2ff16b108461088ea71d5a19342db8eb28ff31b3c50942119cfe0bfc3558e9b1d1e1fdc75882d70d1a34e4019801904211fde747868d08263ab4759854109ce08543fb82d10a4613a23fbc68d1a7200cc00c8f5a8d573ab407986ab1d1d1f6e36b86948d571b5c35547d585de40923e7c40f11a11f3600b88388e6311c484189028cdb1cc422d866c84ef09dc78446018c021aca0e9c601080905060e9814080ff000c7ac82d100fd1e56367850104021722234c4750a0a11a47eb81768eb30b5c3ac433386662db22d0c6cf0b42167c280478f8ebe1a6a2edc35f057502ee32985db211a02ec34f477f89b602121d4c69f0d3602ee1d480ba8edb00ac29080e70866190427f471f88de022423846f588de11c425e84988c4300ac29086208d8700b406d46a7804205ea1d2c6d701e60c4a151c4e5054505a60b4877f074a27aa341d0450d051a9629080e709f91a8e010800a86df0fc413841278dae0c4c30b836506de0494093469380e208fc36186b08d171c7c08c461d89261a8a2fcc6c9172d15766c5854b0a0a15742e444ad90f212b22dbc6cf0495073624281cc8b6b1db420e45618c9e076a24cc59f0d4d123e24c848f00e9134e6a78d311aaa054c69b41cd839a107216cc2d9047e0ca6399823702050b663f887950f2e2134194807106a20fea066c0cd0d090b0627487fd0df506a623b8686833f04640d4819f0b690a1600f8204839f41743c284c70bae261c05e81cf0b6d09de789858d1e15077623b8f630bf1054613b828500ae106c1214137826e02d2067c15503b9013e2698151117e192402a861d05820b640678d7d009e347c34683190ac11876324869282a31584269815105820b62225cca300e10b0632482c08743007422542c18d4a36843c783a105ae18743458d1f005e0b02108c211042a3d6a352c68b1a3e00441d0468b9b420e843268db300321a2c352868d05fe00e44fb46a59b4235f411486811b791a4e3268db28d170e8416b80548a37146c03a4599853a11dc4d0450d882223421bec0f30b320e9452f417d85da05f2084c00506fa24542d88108892303c40df444b8c8627e221bc28904821a2c35843a18c9e19246c842c19b420b046ba42d98c9236b214cc50d0896107a107c31f082a187a02ac0650c8601541ca87d480ab015414c86a508f2015414c87cd11b212441d086a4832f10dc23340558f9e1a4c3ed80330d4a124400c87b11f2e000c0cb80650c86002c1ca801d0faa1f6c060844d0fa6015423a821508de1bd416c820e8fc7045c5b881108fbf006c7e647c58f8a208a349c0650d251f6e32586491ad51f56324878f8c9636ea18bc0230f1d033e18b80ce8f9f23643e6c2c10de91f2e032864107460e1a3e4c0650c821ee600c87ab8f6a1f0443984ad90ce2d721e2c3c509591e8e12e8242810f021c572469987521a6484a461786860d2430b40d989ca0362156c3f105591e763248ca68f370194320834506960b2a132c36f061601c2067c0cf00ca1904132907705951e268418471093201d2308c0331a7913160328f8b0ad62edc3088573098a01d23acc35f0ec2164c3e442ad855a2292394c0351725075605e81d50d651c3e17f89f68187)) (q (ReplayFast.packedGroup 6 0x9d631686250b65022e045827485c711bc23985a70c39080610085028213042473c404385c6010a2a5c40f0ed515262a585c889330bfc31f43b3801e0eca125c6570d92092a195c02b0d120cac22984b500ea12642a486a4877f0efc1fe444b847e112a2d0c48f0de9156e2078d8b084a03221dfcb77093a2e2c37c8261077e156a28bc4990a2e1682252c0bf011d068e01384a5034510b60c2842c8d33038c09a418f805e18ec0c78f9c847b0da411e4305802e0c12347c12f0489080e17f82028d1b005c81f468b802e1dca340c019002e361a33dcb3314f9199e00b86668ce3121c6ad4025804a24aa337c0e70269135e65c84d7080915c600b8570850b005c53c422b84560a12333c4791ec62472331c5ad0a31197616b87610aed18e60088ecc8c4f3b0400a8d9a812b02546a8800f1b3517a650485e88c1f377400c8df08aa7154c72446099a62003c6bc45f99aba003c6d34095802602522facf11002e369204ac017012a346a2f4cabf1d81179e3678fc88bcb0bbc3e345e38ec206a22a7c0f30dae15c217ac2f5041113462c989bf06be21d441f88e509a110be23b8a28852b1b4c14a43e381c6153a1e8c71f085d073603581cc8177125405d426586ca0992156c2a105590a6e14d83e2869f0fbc1e84297869e0a5a1d5c00110b90b0603282c08307038c39e41698bc605a206fc60f01bd05161d5814482d7060c0b5427b84f62bb2093c0f3024d12d624984b48a0f038c28345d981c218e2049c64b01250e9e1d389ec874701941d141e981ca07a2185c6d1061502de31a80b68797142c3a94387805e233217ec2fd070e0f2c5be45d181e61b5c3d545cb8c4e1ada2dfc0e70dc1042e078810a8b730dfc024442b8856040a2d4c01d046e17d22ccc01d033a22ca138c6c104e108a63e088671eb208a47ad45718f8221e423c8a4f12390ee616b83b88ad71b042874565846a1c5a258c249090a01fa230c53f08c212c22a7c37f0a9e2dfa2b1c8f71eb105ee011817a831f06b40c7454f918a141c2d4867a87b310341ec42df8d9a1e3445a854c825b19243b8871905be0ef4096869a8383103435140dd86ae0702048c0dd012112ee11f84bb00e113be08d84ef144915363c686cd0316151e3ab85d90f0115161fd88910c620d448028071047e1e4c3f8451b84a601c2288c58f0e950f5e1eb8505086611d42e644ef8a0a1a3a262c6cd029912fe23d85cc89370bfc58943058f820c12241c37b1dbd11fe207882c811722f42a7808b1801022601380890ad5100e2f2837c821303bc08443d981d21a8a13ac275117904262078109001509d65bf8c010d32100a01fc4c7007e41720fdc40f203209d41ec856f04ce11c424d81fa88d31414277868a88b3039437041598a6228920a0c159028110fe24b84bf0989108e0118fcc877317440fc437d804e125c5db84710c9a0224217433b8e2a0194332433381c203da198c75500ca06fa197c0151f390c8e07688f886231cdc52c834d059504ae188812a863b01942f44319878a026a186c037060f16347ce430590f22472173c44d063d0abe12389ca84df1b5480341a18d7e132a024c1e5009103ee20886c9202d014e20885f88093013474b8049008a014c73c80771d3209bc7498e950c9a10347d48e8b05ae068407d80110a0a289469b426f834200540088d810b9634da0d0c58d0342141451281991a6e11d40198f6a834305dc51c887f1115014e0228e970ff23a42022ce791d1a006402680491d323a5c0d084ed0b1a04c407a80451d2a142c02985c308ea11e474988e11b021af44dc879d0d36091c137877d0bce1d4c01188fc808b39e47468e990032011474985c3051a14141238249051e13a46c082f3197a0a0e1ed8070808b1cb474c858d210e0a0c14e811d0e5a2554022891b02aa056428484e6853b333465142838b1a38bc29e89530ada1edc35e833e834339e47468019009a012474c8e971d221b3c15c8e9308ee143474a876103423a2c16b85590aee091c6c082830a0a145401187ef0a02151c2dc8cb50e110a0e14e8c6b0dd10686026816b1c5e00e407986cf0f71012674b80490cd23a32024ce970d9a39e402682830262012474a850b03423a2c1538e93053a219c43188431f020aba0d0c1310d9a16fa024c13100321b34026864b03422b6c0248e9308ee0a3483682470ed23752141ce7900323a5c0268e910822027428882831d263a2c74a847705ae40648368dd50f1a0a2435782410cba091c52883d882fb1034072839502f90b66253878a859b2894234811a858f038409a42c187b61d0c1d180708573104441842af91521592153c6cd0c92401c56d8049a00a1e3435e84050fe20a2414382790ce211fc16c804882d7152c0b5429586fa3e7a146c47700320b042828599060e0a2e3af82d102e507ce0f98b128507192c7ca427f87f629244484229842a091c1fd828b0f39089e23b8192844b104436b900683e707cc0048fc283e71b541bd81f30599084e22387231121080e29a86ba82df1af432487510e9a27043f84133827e2d9c0a1411585f6214419a81630229032e17d88510a621e1a026c04d07723a3a026ceb302de103473f8e8f026601343268d390022084c75882251d5e406475a876104063a6c16b8283019638d429e87bf0a0a066423a895c844b39fc0b78eb30426) (q (ReplayFast.packedGroup 6 0x2fa1b0c60306c10b0e24f845310b5032e19a8aed0cd6032a042c0cf0ca600ac65c87f109920b0c22a808487ab08cc22b83d4892708fc2c28245091f09441b980708353003c1da40ab821e02ac0904087887a196c30c823f021e04840d4863309861aca034c11b013e021c034448b8cb6076a0b4c66b02d2122a03ec01500f911ae209867a805f003c01741a38c5e068a21fc1e50c1d0996340862684371b44132412b8256086a044c43f011111262ad816a8307008c0c1443d846217921f9c0ed0ab902de31780b687bf14641d2857f13f501160f280451bb90d862fe82c485c7188c2e540cf8ca6033a166c57f06fe4202157c53f06fe2e542a6426f8d9a1e3480c855705bd083e072866482e71634166413d8f023ea2067c4a30a5a0eda055c475055d011605581e51d8a079476581e5008a033c0b9887b1d8204c425c86c70f1a083c39687190d6e1c6c29a813d201a27442bf88fb1cf105ce02280cf03ca278476140cf808a0794766826f09721634765846b10ea23940678ebf0d720bb41ab8a2b02e5033e13784b90b1a11ac43c81e51d96011436d8997006e09a41868a390a6a14f428284d11c8239e4545807705c6033c2f4426f83ca01141378eca85c7079435b87c084df1f3c76141fb8e5e0c3c38d41d3863a074a084c3690f450366070869c808b02ac0f28ec501b201140f281091d823b2c25c820f0d6e14fc1ed84bb07de12e422f81790b8206d2084cec11d92142c01b8ec3081e0d8475f81091f8609bc7638893036e361c76582e303f6122472082ff0afe1b021b0cecb1d923b040db85b105c639e40a98e4085c72c2c2f441798afe163c2dc818a81b307947658669008b00dc05581e507be01147608ec51d9204c406c87df03ca1a0441d40d983ca02ac7628ec9008a3b041ef80370bd220ea060c7dd06c101161ef840f015601140f28ecd1d8a3b2432680ad09ea3b1c060802108ae289428287011c82226473c81790a4e0b8a060c76103ca0df46c380ab1d8a193401b8d3d001e03043e0888b00560f4427980d9035210f4261899887d71894171c4c305c505e61e884eb02f10f7e05581e507be3b047668ec507d63b221efc045056600dc0f283df1d923b34761858d097211ac51c88750a0a102c512835706be34f473c85031b0e1e8c26743eb9d86142c25c8a3887bf02ac4634045895202ac0f2804507d63b147608ebf1d9a3b2476381310a161b4405c8761062639e41ab83de87d712a40f2806d1d7d011625480ab03ca0fcc7628045077e152c7678ed71b12005c39e404583ca02ac2548ec507e63b0402284b91d9a3b242858a38808b0fcc7628ec1006e3ba47768ed10c921af428586d11f520bf40228a2701ea25441f589b9002617746a1866d0a650fce20686531f523afa18ec4c30d7a192408183fb0af20fcc2478a730f11074e23981d309ad06a6015848d092602fe10e81d700e902ee2618472815b1af405d40ab83ca02ac3fc8eca815702ac19881e51d82079476180ab082212a480c86d306b600dc0f284b9017e28b4056857f1f3a06a434040bf815612a4369835b054d02ae0f28ec103ca3b3425480ab0efa02fc367835b03ca104432387950afe112401b8ec71cf223ac1af85bd11ce27f432f8d8703530c742f440bf89521b3c055835b0822191c3be87950afe07942248ecd11d63afc7638e790ec2144c1d28e4106ae1dda055c77d0952079476186cf0822191c1ad803709723b344758ec70ec2089c3d5887110de1a042f48f9711561c040d48e41048e09041398729015602fc73c478186160b023bec411106212a60f28eca87fb32e43f884c3208a1e62037c6bd0c820ff413084a900dd1dde0d78fd48e9f16344db40dd8a3203741d24229803208a2398c40f10951b060d786c0815b1e3436980ad0a0116c62d8840f0d9a4064244867f200e1cc2279c4f709e615fc3a7477389861872133c53d20e106ee133847108e6130c0dd47718886406a1b6c36d0315083e01b87c1041e41b23b5c4b911810ebe43b8f830f7a0ebc2f94767881a20b23aac027094e26e442a47538d0e109c5f0430d89720c323a7c47308e2141426184d983ae187222ac45509b104b635e812c863f00cc226831f0fa610f457345df8e5a224205fc0bf0be102b633f85df015906961fa8f810b1a2e0c21e8f9c80b7016c0d2474d88ea1f4a28bc5170f29195e32b863c8e8710f40e5442f89721134217473d8526200a39bc2d70bb51c7e12383570f891b26123835712fd16fe20885be899f008c0c184cf179505d6403883f02e90806364820113a511a63da88050b220fac23481ca8e2f1ecc7b7407d8492121403e43b3896e0eca24cc7bd14d505d67c0835f0b2241c40ba82bc864f14d43ff402f805e0c9a0bac49902e916be2d78651077d1b9623a878f0dc91c562ee84aa819f0674067432781820c9a1d6c411075902260328bb7092e0224238424f802a093c25644b1802a12c2389c6cf0f551c3600c81b68bef17dc385c43d0ef115ee47185bc850312143e9413b839216ca095c281027615ec520812a8e1321dc7c187bd075e26fa377c0d100360182360c0390a7a27ba2a4c0ed0a910ece01783b280f3005c03c46b78d023b02250c4110cc10a9625082a48d5703c42d687948d47094c120463f805619341e845c98d960bf2281c00f1f39) (ReplayFast.packedGroup 6 0x22341eb8d731baa0a940d19019017e37f40e3858d0ec2141c1ab8716835310340d490191bf906a601980c71bea37cc0d4848b1ae515d66fd80c71bea193420689331bfa16342ba86c3008915d601980c71bea00ac00883d71baa1d9c6b987430a05155e0368dfa8a8735cc289c0c71bea0f2e2c683f88533031c6fa8131152a0b440dec0c71bea1634028847504c637dc14c83ca833737ec36580c71bea1cb42868df30336010418d83570e3a1c6c29a87830e9e1e346fe419b833614346f98413018e37d409885130d96370c01c853d037a0bf46ea4513801a00f421f44f99bf6031c6fa84870a9637dc368850b0262104c2078fa91f9217040228d7309f21d843328dfc829f053c286c64b0c7a37ea0a7c14f09c3031c6fa84b3836e121a0a7c0131a4637ec0638df50826103c00e87011b86053c01c87cf090e225c44587ed008a193c119843d0966124a03ec24900f9121e0f28df8818f37ec07380c70cde37c2063c50d090e348c36784e11bfa10446fc82b91bee191c3b0864f008a031c6b9858b090a09244d04487890e0e8402244878ff237c42708dfd08220ae46fb85430072121c6e18d730a2614346f7865d1bf1150e3fc8df1057237dc00c81ed0d9e13846fe84110e2637cc36e88d11bf21d842e0821b1ae5138627081e50a861d8c2a4c6691bf5150e0f284e10072370c2a185491be5150e0f284e10072370c00084110aae0fcc23b85428aaf07946fd45498a9237ea270c1e51bf6104454786d309c21a546f844e189c206fc6f94543926637da270cdfb082224cc6fb84130da61eac354843e8953195427041418c92169a076c54301da050205dc5a50175127e23282a913e503a607483c088cb261c82889f282970d94172814a88970fbc075830902b6050c810813e87fb0bcc254425f8486091412f823e8653081c12243199b4e005c7894287803e0baa0e9c1d306520a1c1229015040d074e1fe8287046e074a143c2870c92112c12f83190485081e3f883c9089608dc0818733093d0816014836b03b61614102820708c9151679382491b45131e78082491b3110ae2db8d5487731d8c466427f9dfe37d43f48f2084f30b5c263426f9df60ee478741e184de090a0b7c6bd0c92095455c87070a8a09843f0405f8c9207cc04e86bd02de09fc22d805f0aea078202fc05f0855078600e81e1022e08dc2ab416f803a0024802900702de01bc1228279047e08dc0ae88528aeb14cc2ee85e6825b1e34096427f803a0fec448827f046608dc2ba857d03c117be5128457112215d413f45eb81da1c0a153c8ff054d179e3ba869a8b4f026c7b9879c893f127c41245258ed21c7c845435985121da484589f3202a0dcc1548071061e149216ac35905aa0aea263d08b0d921da2261c4c30b4e11ca0e7c28921161bdc2638785039e1f9a2f2c0330dc235622e5c0330ce103de7278e550b96391c07b84031af1172e0368e5281ef03dc34c8e2e81ef39341af859101ee222c47490710b7a0f4c03b8e5081ef01ac07b8dc30526005430480691c81170e1af8f1c8b0300dc2c045c1818e37c21c3c3871be516e62118da28b6f1c0472645b186be164438b45ab88ee163c46984390d21148e789840d04e10fe6333843b060909c64688f2e843727f42428249115e1a1a02bc3db0616086c1218245158a0a1c02b41e98da22aec032831306ca0e8c18584eb097a1a4a0bfc7690512131c08c413984361ae208cccb904e21ac2066c505030501f624280cd00f9024e0f4809302fe0fe400e813881271ae417680e50126148c48486370231167e35e8cb90fe217ac3bf83bc8b331c9c7ae85991796130438a44d98f3601c2268c39d082d12367dd86bf01fd0c6613c8318830b12340c284d8896b1b1c32c8647000e2bc410288ed09750bde32280070cb21cb457882f70e3618cc2c243eb95e214b2178c2f1040b0944318820485e30bc412b84b485e31344104422f845e0bc219ec64f081e191c36c82318242095c087845107d608c4399833d0c3915e62cf80ba8abb19040ed41f38daa191c00481f2831b191c56d8009007903be1bc80ef0319156e0d7863a884f103c41b422b884e178a0b8c07102e208aa2abc34d02051536168870e8a9316ac2a445398a7211ca2a3c17507e914e62d384d68a5b137c22845178bde13ae0738516874310442f3435d8a0a170a14bc3a10c321f541ae42238c9e00a417482ef030218641038223052d114611f826c85df193c012429788a2290a103c02905de0a5c10344df84ae2aca247c619005210f4249435d825e09b205ec0bd016a137c1ae426d848a123c12041b984da13ac0dc452582ae0f0227ac58d05091146461845089e7193c270c02901ca186a25ac4650d1d10c630c85250faa01c217ac3210d750a462a3875c82db10f43278029052209f40b682f48587033c01582c3017e1e442648404838b0714283432b8d8e196c298833515da0bec5ab41e7847e1aca0b1c521086241f432d85b701ce00ac2068f7f0852079c0b184e1122e29120d5c29f1176176a0b1c52101ce00ac25a86a10a7206ac195816289c318843b684e109e506ae1fb853903560d2c08c44f38eda41fc35244eb8d7a3dd2205c5910816147a268c151048112a61b9862b02ba01c2251c0151199127e65c860b0fe1115616180be88a7039447c40bf8056))))) (q (q (q (ReplayFast.packedGroup 6 0x19c22380bf01660b4431540bf9e2a12e4514847508ee3c7c1308ca681670064066841f045a219c123884304860d5c15d903d1df902a602c815b00ba025e1a4862a811b020c02e805908220024206815d0c56060c0ce82f3089e188c3128532810701641ff83ef01a2010c206840f01661da4845828901b209842cc406180ba016419680d100d600ec0ae891b0c56060c0ce834d0f4e24944aa89570ad20e5c303405d80b20fdc1f780d1008610440f28009081e012407a8a0d0702422c122806102b6246c099805d06822502030c06901463ff446f405d81a2016402182d10012006c0a4811105a20fdc27d83ef0702103c20881e5141a03d4322864301060514030895706a20d0c37f8955056a1b7c781405987b610440f2810101a2103c50680f50092006c035803b017e097480a86eb04860f14022839d0732255c0468925128202a42e9805d00b2252c48d8567066e025a05fc071047e091405f8137079224c40f386af09ba101c0f28009081e01a426581af0c0a051c051410182120f6c11f83b100e1034606880d78a7e0f6c25d40d181ae040406b815b023a034402284110012103400d811706860d1c1a0806700c218ac43e811108b6178404185330db604fc0a181ef12861cac488414392161cac49c413f921a1cac49e411782b61044004801b028604fc1c983850c5a059a080c645061e1ccc24040d78a7e035c1ed815d0975035e29f81010976006c06b863100c1040620881e50146034403480450c8a103c1f78101022e01240d7814f0a6a1554399878d0e360bfc1a1834113ae249c0f88928829f10440da83d3125d045e06883e2820319147fe81b103b20dfc38240d1822e0404351846081670a240688f5d016602d209bd015048a0f1c03841258686050a08bc23702ba1bba080c01b025e09742688242818f097411f40bf848a405412083c30a3502a64a0893703de24ea021c40f017e01240f2840d0036031c080804500d2010c22580a9022e3c2400c81b71e32083478d4117881e02fc02480c7020201140f280690036010c22580a906ae10342c7811709721eec78881ad0636176208bc0a900321442054c41103ca1034321840f00363c2c00c8f15097200dc3a587c1141a21e41b3837108ce089c03884751e3e0ac40d3869e808701a41ab8411081a103c7ef80a3006e06bc0218f0b1e2a006425c85bb121e1ec443c81911f2e119c05484750949010e207840d001210441ab80a3022e09cc0d781b31e1200640db853d0b2a3c644eb892f1e3a0bfc2aa83710ad6010a08bc11703663c2400c853d0b2a275c24d8f1c822f3c2c3798f148203031c05f814f07e2040415f813707fe0fc4068800900360ab4150812520d2055405a84090c1a0ce420081168203031c0a780bf00121914165823507fe0fc4377810106ea0554393416988ee3c7a080c01b0202105a09bc6ef04fa034409b8726829f002432280d90596053c1a283430ddd053e1e1801b0a6e01c41cd841681b303441cc80d908361bf403840d986960d2437740c78c8a002418940bf8c8a0bf201ac03500d1025e1c7872480d302fc6f880c71bea01a4243814f01b206dc21f8013012e348a034c0691bfa03640968dfa80d301a46f980bf1be2150c06c8261017e37c40638df502e2142c243850500d237cc0b48def1bf60364274872d05a22244081879d00ba11d42f881ab1ba905c60638df500d237cc6fd80d9017e37c40bb888110be1af40b88487077a111c20f8aaf087d05c606c86490e7205a46f780bf1be201a46f986db0372011416b81bc82d3036405f8df100d237cc0638df502d2121c28581711bfa163427a80511ae611d46fd81870616011414c879d062a069a0b8c0bf01b212a421f8df1018e37d42598169817e066c6f840d99bee05a406c80c71bea02fc6f880691be605c402285ab1baa0f6c0848dfb051a091c65e831704860ff40384171817e37c40348df308ee1f4c3a28d2282d337dc0b480d9018e37d405f8df100d237cc23b84870f5a098c6ea857f0b1a37ec6fe81a30fa6348c1b6818b0faa0ddc0b841a3818e37d405f8df1090e10fc0db416981b202fc325864f0b81053e05f8df11ae6005c27040d99ae602fc6f880691be6031c6fa85131bfa0fe42bf858f1bf6062c1bf8dd4817f02fc36d81a31bf502fe2438069017d02b657682fb0a620edc0b4833480d337ec0348df101b2053a034c02b035237f40638df51bf6071c243864d00d2348c2018abb015a00cc6b98def1bee0f4423a823103c6011419e840b1ba908c60d48dfd0ec201a469184031ae6003c3268abb1bde0d5c1af82431baa091c118804505ae15620e3c6571bf506a66fd81a90d9a284c0a78df0835337ec36a8a131be203663e784f880d3152406c811b08ea2894282864d018e37d46e18069008a06a46f9849518b637dc6b982491bf623cc6fe905b110a143445183dd090d06a60638df50a9205cc6fe40d99bfa031c6fa817301b237ca0d1c077090d02fe6fd80c71bea19342068df30aae37bc05f80390346348c2ba8df70352011416b8011111a1e7c6b9882d1ba9068e0638df50a7a19342068069144a115c022850505ae416c3df8881114240643738dfd0e461d844488df6817f370c54d81c1018e37d46f985571bde37ec326802b081a348c01985751bee06a402282d70022) (ReplayFast.packedGroup 6 0x35640178f2709da103c76481cf00d2029c787813107d20e546d140a7814e0df46d140a780d2057c23a863e812f103c04b8ec9014e02cc3808e508167316c5128da30a0a02a600a83e4814f025c764808d005e3c9c7878131003a12c42dc409787aa3c3c09880a6811b13b4046402f89da00bc046c03700bf073c034402f820e19dc276840f00aa00bc6ac8287039e074c80c805e805f0efc6d181071e1e005c276844d039e01a40178a3d042a11d418e846e81071aac796405b8cde3c3c00b8331081e198c34b8e9508b2016c6ac874d08dd016e2078f2f00b614642bf84590b2e049c0418e51114e00fc03440838dae039c224859b00ea0c4426d84dd0ce9016e1ab835f074a3c0a02cc2470a8a0484764404d81520164784804d01fe3c5202cc04d011a3c52026c059019a013202cc05b00b2284c784405b82ca020c77e80591e12016c53d809711f2367204bc0971d86005403580831dfa02cc78c805b1c96016478483d91aa60e1c068c7690512127a066c0591e12036450940b380b2044478440a9812e3b0a041c059019a3c2202cc0971d86020c02c80a90212172402640a9812e02cc7614059812e3b0c0548058812f025c78a85611b3a045c78480d11e32082c08041178ac2367404b8f15005a036c080410384b6027a068c1ed01a2049478a410183da04047848117002e08cc57681b71e31040678b80ad1e320f540808d52815b193c0564101819a3bf4014843d0c9e13b430c871111ce124c08081030b86013206cc0d902663c7206cc13f1aa6036477e805b1c9623c40ba81430a8e147c0088d9d0aba3b0a0a1cf67027f059427681331e3a283406c8efd00b60d7c7258137826e06b42ec82c505fe0c9a09bcfe504062022099c6cd1e35040e78e8a0d0b79016e322805b1e1204c4370805880b7016c0818f1a80b714f401c86451d863c6c36286cd1e32016c2518d9c80b73b0c78c8f1d00560acc3aa8f170ec21efc2d88505009a1ea4267805b0305040e01583d51aa6157421e86cd09da19046ce800f0b06283430c849281533bf407f8f150032040c72580390f8202a2081c0830032040c3e0861f1e3614140fe854d09d1040e01b80690f42020c00c83ab1e3614140fe84e905fe26ca07fc0fb010502ce09b80828153020c09b80191e361b1407d835b1e2a187c282828f09d2162411f82d104821c7c12240838152392c04180b302663c5205fc043135d02ce3868f1881073c6400c81030166020c07f8d9c810702fc041813e815300e4054813f9e32233c77e40ff84923c5c15c8f1a81533c6400c81030166089478b824901523672059c0b301fe3bf2059cf1905ae02ca07fc1431c963c6407f813f1e2d050e05982d101923c6a09fc0390152367406188930dc6086a07fcf1901fe142c78a80b305ae089477e40ff9e32006407f822d05a20b5c77e8f1b0192392c23e82251e2903fe00c84470c921af41fd8891042a1c8c0fa8821103e087c45486e5174d02ce78c801903f2208440f821f11523c6c059864901423c542858bdb04261b9a059c01903f23c6c40e88a310363d5c41080bf1e323c5c09f85050a163c5436784ff1b16140429a85411c9600e407f84150166111478e84b7091903fe78a86870d0a1d8435a8f1d1f7603fc260865f00d104fe78b801903f23c6c40f88a9107e20847c18f19045a1ba421c875f0ec23c74366878d0cfe1d5c2bf835709e23dbc78a82951df904de78d864b00b2028478a413382d63c6a02ccd53002606dc02c8f18822f3b0c0998125022e3c52099c13710ce04ca09bcd5300263d9c3e041339aa63c6c22680130442107a092c0971d85045e78c80d1836e005c0688d9c821304c400d81091c960594098801d02aa0bb43f186b88213059400c84ed007214f432581cb03e62832081c1b71e2903360368f1a8153039402b8f1a80b304246a980591dfa05f41768f091e3608347258211056d016678d8ec301520f6c01186c500ee23441ad8f0902060b4417982f90a4a01c411f80cd00b2392a081cd531e121134362864b1d8613a4294850509ce0adc42385090472392c29a81248153354c7618d9d02223c24098844d1e36040c78b82db051602a2081c6c51aa611345cb80070ca21b143968103053a085411c802f05e601a429482890b3d044603b8f1a8213354c4b3865904160424056c32b015904267848a1f0fa50406206896f1e3503663688f1a81a304c40db80130036354a066c069019a00dc78d85050a163c640688d9d09d21bec16882fb0ebe3b0c2bb82291e2d03462858f190a0a00dc78d853d01a2197c42084e905a20bb477e81cb02a60aec2bf8a310099034600c80131d861d146a940cd80d203346ce85810032158476140cd806e3c6c00b889308fa06dc78b84470bbe3c6205fc0e702623c52059c4130cee287c01187390a0a142c78a80e71e361b3c6c5850109fe17f42a0801b07121cec65440a99e1219dc6ce8a1f04921d4a04bc64f01423c6a046c7f91e35020e7b3801b8036010c005406182d23c5202ec71b0e4215bc1c6855080b3191420783210f2e1c8435986af071a0682021c64303b601640ae804300ba016400d806100ce1044206862b03060bcc2b985d50a65018602e809700b1010e20881e5010601a4022805d00b20344021840d0c86103c00d8061011a056c13b80190152)) (q (ReplayFast.packedGroup 6 0x141c179859d015e14cc0478635095501f6074862b030611fc053819d01c60234041810906d20dcc03e862d0bba175429782dd01b206243d28071069a035203ec47f01d2060c041810906e60da4315817b033a008c071807d0be20b7407980d3095601c45c582f3015e14cc13a818880fb11fc0748183010604241b98369017e029c01180e3025601f4315817b033a094c130823b00e20d3417985330c6a189408982750956062404780b1072a191453086b2810702340748183017e11fc0bd819d0046038c1f6808304c20b8c075408382f603a43158023033a02340c183ed01c611fc05f80ef0a660bcc04140e981c6006c05f847f02f6067401180e30202098407483e305c6113c2d9827507da32a2074c10104ba094c23f817b150e03fc0b080e881ff2a1c07180ff017e079408082530a120d4c23f817b033a008c6548109047603540c485d50b6617fc30040d5804602fc0ce80e31952072406a410982f6231428385d5027503a613a807106e6231206ac02301aa023c07480c500ea138c33a40d581aa11741ca86430ce5040605f847f033a008c07185f105ba03cc07484ab17161da415140ff817e11fc0ce802301c6096409182dd01e6023425580e98c5a177465440bf820203fc05f847f02f6067401181830c560424129825d04c201c41a082f301d20fb43788532821318ac0c180bf08fe038c2f882dd01e617742558b8b054605441a083c0820303fc0ab810106d20a0a080c15701fe1e8c39f807081ff0dcc0e240f38be2139416e40a782f6038c21180a681e3041c02640ef8c5a1894075c5b3089d03660ce8023011e0aa416e40a7833a038c0e8837901de141c30185b30baa175c0c18bcb05ba0d2c172825300e20d3c5be4097836e00ba046c0e30035020e120824306d208fa03ec19d01c60f341928345068218aa02dcd3101462ff202cc013085d00be02c8f21011a190402c8f21010600bc02680550c9e284c76487c91e1d0166041802f009a0164034805b09720c342888f9d1e5e3cb474a857f0b0d016e02d807d1e1e005c2b08da280fb016c03e83d51ab1020e02c803700d101f6009800f1e1e122c6d1405b9e5a01f46d1805b1e5e035c1f7805900d200bc02682af036a3a5429a875a80fb016c7978ec9005e013402c8069006e12e419781791e59016e764802f009a163402c8069006e12e41868269065e004429e8da31ab23944070801a80b300bc02680591b46016c787807d01060fe4796858d02f23cba041c0591b4600bc026805b1e1e11e40108f0300fa04c4845864f0fa6356414b82050b8e3a5479782d1035501f6790807d21161da41cd828900b2368c017804d00b63c3c23c80171d92046425b84670b9e21e421d87c080b7016c1638e5080b7422c02d8e95005e01340418d590382019404684ef1e4102360508f2c81071da41cd805b1d2a00bc02680591b460084007879f1e423cb43678669014205341c0865b06dd016e017804d00b2368c02d8f21058e394429e908b05120dfc7978a3f203611ec25b8cb91e4d016e3fc8f2c80b3016c76480831e4201641918e5100721da4123808d1d2a1a9c6ac80111eb20b442908bca811b016c76480831e4201641918e510ed2091c144908b007205943818d5900223d6416885211eda0f3c0cc405981063c84017804d1e1e016484587690512098479384770fa635642f5801a80b3016478780831e4203c400d8d59089a0084781810b1e5e016c7648019005e013466e847706c6219c79688430d9e1284845876907b639441ab837306d2091c15e82bb00e2157c2da82d505fe0c0418182d10e662f2c10a82170d6a3ecc2f68675099a1172041c05b1d920084781802f009a422c3b48357048e098479380831e1e00643e285ab05a23a541bf8bcb06ba3cba041c05b1d920084781908b06ae0a24017804d081a009c0418e9506fe0e0c7978e510a7a2e0c3a7888b0f06210c35982bb09921304168821d1795020e010908b0ed20e6c017804d02ca3cb43348f2f07020fbc1e481e7096e05cc4e88d59088600443bc405b84b21da2010c0211d2a02e4796402180b63b24017804d00423c3c00c808d1ca21e7c79080f300b63b240108f0f005e01340468e51007200643cf8f210a9e368c36b85bb095a3c9c04186150b263cba046c0211e1e00bc026808d1b46025c790858f07f1025e0108f0f005e01340468da308f2016c764801907e63cb2046c0eb00b63b240108f0f003200bc02686651e5e164c041c02f009a1d2c034801b1ab21f4c23b80598fb23c9a010c02108a6368a010c7db0042356402d8ec9002a1034017804d1e4200cc02c8779097e01a425b8f271e5a10dc7d44021804210347d3405b81ca204c1114059806e00bc02684b90ef20c3474a81d11e5d00be0418f21005e19dc02d8ec9011a025c6ac80a71e1e043c24b805908ea368c059c9cb00bd029e6ac80831e4200bc22680b30f9a368a041c05b1d9201f61d08f2c805f00bc793405b83da016c0538f2080b7016c28b8f2c80b7103c6d180d91e4201f46ac870100b501f63378f0f05023c9c15c8f2c80b703647908e5100b6020c74a405b9b460364790805b002a3c0c1988f2f01ce103c2f2866f1e1e0d7c26a800311621f5c79682b90f2a3c9c2bf8281114e01f206cc1ed014d033617482ee81673c842b080a7812e) (q (ReplayFast.packedGroup 6 0x9142d480c71b4d012e0f2804b005e029c16b80e100de14f401281e501ee222c42187eb1ede176c00a8357086a422c044806904d2013207bc0e100de14f401281e500ca001407b404b81c201bc29e802503ca0194002804b01ef416c5c184f70a0a01342bf80e58866075c06ac77308e5012e03780e1008e0024032888f004a07940ac8d5a804b038c03781e502623a3401281e500de04c40538065001203da012c1e500de04c474680a700ca00140f6843d01aa012c30c81df0b0a3c34128802509763c4a06ac0e100de0794098853d1d1a019400280c911a5029e0f280e500ca00243238f050d9a3c1c4d680e103ca039403784ed01aa00e40828ebf04ce222c02380a71a9e36642778106820b079403784ed01c20394032800901aa14f478290191e0e0f546a7804720e226b2073c46b16663c32037c0e701c60794070811d01ca01940048005007201bc7858111118e036c78f81db1b3e005c26a848510ce28f480e844709a6171c1198105141d044600481e500de3c2c00c80e10072044c08840a7802a1f02037c1e5014e231c0708039022200240378d9f002a044e4668113005d01be0f280a700120224026806f02272344791406f80ca00240f28647118e1454088802f00de3c7c791875920323c92053c0e103ca00e428a811100ca029c1ea8d55001e076c6cf411181ca079477f410f84f60452083c089009903de0748f1320323c42070c0e103ca03dc72481e50262213a07bc0f7136a079408780e501c638bc2c78e47020e393c0328009059e394c473901900ee39542fd802e821b095c11e410780ca0024083901903ca394a083c1e5020e01dc7294107820e077c02281e501ca1d547238dc3005e35e401b84a2820f001406d800503ca043425382d91c8203f44598d3101660044083410d83ca35e40f28e41002a041c0598e5301ee392c03280090142406472681731ca9041e07b8e4b00ca001472980a11c9a0f5c3f240f783ca394c08680650012079480c80a1020e03da086c10d021f0794419410d82620794724410b839e011203dcec103a20de47898f0d00461ae46cd8b33005e092403d87610f5d0406276845f1d82040413b80f301fe3c44845876906ae091c13786c506b60426788858306b23922080ca8701ff01a47888763097203cc22f83071f3a05e478940f380460992077cf1108be0a9a064c1db1666036c786408381063c342078f1101e603bc064857f1e2623cc516848881e70acc213803c81df020c78680c91e2614f427b888b10863c442078efb0d9a23447e4802f1d823dbc1ab81e08107103c24e86f91e221f3c32486bd12660ea201ecefb00ae3bec760804d007a01a428881b3141209943f9801a807b013401e8b0d1e2500f6760803d1e1a163c3b48289211609841ab8265075e239c5558748807b163c78886d10ed20d6c123803d0b060ebc7248821010503a639c8ec102ca0acc0748f0d01920134788875901de00bc03486c521161da41cd838107860f244e240e985661ce40b280e9009a03bc376806881df0d7c2c88ec10a22165450481371c9103a676084ed039e1d8c2d78265119a00bc06ec7cf1e2103262078efb06be13b401281cf00d21d8c2ca8e4901c21c042f48546804b0d7c2c880c9005e16f447388e90052193c7c1884320e2099c2ed84431c920b440708b0b004a025423440c98cb218f4788403d801a032401e80dd04c9032606480cd01bb006c2f440c981923c2c017826503020ba42798e8d1e2616443b080dd06ca286430c40dd89e619dc3bd80e9009a03d42578b331809032606481871e2103261328411027a3c4202bcf111576193c03286d106260d9402b803f003605fa02bcf111576019402b8f1100d21d8c55d864f1d82152c78682651b36092406e8e49023e032206ecf1115760194368831306ae0cec78980b91d1a165406e8f0a81d300a429d40d987461362069c25b0caa026c2d383f7073e097a062c9b9018a22441fd835114ed027621e8450811b034c324808d01b2043404e840f11924064074802f1e223694075c017036d03a606c810d13c2027206cc10d03a2034c77d80231b32005c046809703a204b4782408d8c92079406c809d081e124404640d983a219240f28f951dfd035677f81311df50276011841901a619dc132809d1b3603546cf81b7005e04b46d240d5809e3e5204ec04d01a6099406a80d9005e027454383b8813b09940db809d054e3c8a06cc0d9025a034c78840d984aa1414166828481ab192406982651d820354017812d1d9503560db8f95118d034e0f280d310f600ba069c1d103ca131478280d303ca1b6c26282d7058601a401b80d50022158a06ac5ef1ab5034e36182c30089016e206805b00560e0a05fc5bb1c8d02ce01c8a228163013423c80610246367a057c7cf1e45029e1ea8d550cb600b4206848b1b3e1ef442080a704120b442ed8f25209a3c8a053c247014e013408784750165029e32d825b1e3e1ed4439840d08f60a7c792808da0323c8a010c33b1e4a01f4785808d0e620082047c08f1e150236046808f809a1ce40728f230da2015c17e8d9f141a0fe2046c40f1e46061c2a5813d039e231c78f8d9f00d21d8401b821a810722e4064407d80da3c8a011c0e311f211fc0bd819d004602fc07481830c5601f41f18b7f0a7e2e541bf812f118a) (ReplayFast.packedGroup 6 0x93a062c005031d030600281c080ff001403f40bb800a0c4205cc0050f5502be00286e0815b00143ca40ab800a067a053c005095902760028a42812f00140ff408b800a10a2043c0050729002e002800a80a700143fa402180060794029808700423bfa043c00303ca014c05388c70566073c2d78d9f002a02bc13f405380a6192400281bf0dba1b3c0e986bd0af2168406284d70ada13f423683a88007079427681cf0006103c425802f00d2021c055809700321cf2001c0870156025c00c80030115025e04b80a900ad025e00180a91df500f601e8e8c810f025c0438057012e193c55d80cd09da103c6d2884b039e005c017873d00d1025e2b08003010e3bec6cc80170117103c78288d1012d020e0758d7902a6360402ac4df0139011e3e98d5a800700147e6802909da073c03480370156020c05480f3119a00bc2078023015a000c4688da4800700140558083015203cc3de8821008e091c7b2821509320b4c466802f0006217c45784c30116103c05c8055111e1a0c794831d080902e62c587cd090a0a6c34240ad8156020c05480f3119a00bc261802a815713b40854083815213b40e780ab010601a41328e8d01d200dc00488cd017600ac01740ab904e00bc20780ab11a23a5a055c00509da073c03480370032209c017815305260fd447483e10a0a02ac004835f0b221d1c0ba875f0df6394a055c9e1005d020e0548e8d01d2020c0048e491e2206ec06b8735049902a600281348057037401581850775011e002876900d2011c2078827005e008c01b88d11b4a0fa4258801d1ab5022633b8d99098e353c24280c1039901ce0118da4808f103c600824306d2011c7e880730ed2022478f8f2911a200bc0548da1080615847868827008902a6034803704860d5c0548d57013e128c02240a980d200dc540800f008a06dc0908f0c81131da4034840f04860da41208273180216bc0e9900702821b140448da50766356a039cf051e021f3c0a04047800a2eec35585ad04023dcc0398f28804f00142b8401f8046367a004c0271e2600240138f13000a007c02384231b4d007e766800501523cac00f8da70fbe3574009840f1e62193c0508271036e3c9200fc485003d02a61648da7003e121479580a780520baa00fc0050fa635747e6801f008e3b3204dc479002e087c43b87bd032e1a32023c0471e6100c602680311e250266086826c8113203c29c40858056115203ac0cb015901ce324809a80df010c06f4065803e08ba00dc0050035018e009831e80bf117c0bc403188be00260048f30804f01946ae803300c6017c0188f251d32013432680270bf2019e01583d6804f009c0ed863907ad017e326805f1e4a0284798405f89da017c0328d5d00661934206809906fa369c2fc8f31157609c478388cd01563b32032c00500ca01cc0264065944a01942908f2480cb018c2778e9880c73cc40188f25082602e42918f07004a369c03183d9144a0f5472a850501523b32031c005004a10346ae85f900662334766802d001500c63fc8f30804b001447c4009809a009401780311b4e00242b08ecc804b104c0318da706320092031c96700123b32012c025006e01a40198d5d009a1b1436d908b0ed2091c0318f2b04e2192c396828d0aca04a476681eb05ed018e012803700d20a2480a803306523572012c04d08f201ac36d83050f8209c443c8867116203ec28e80070326119c5068f2b00d212dc06d8ab5051204643b44009804a3c1c031801900ca0014019800880cb001402687c110ce019400d82891aba2e2c22683631e5501963e0887907b601340348193044e11d479590870ca2098400380430121018e00c802f05ae1494025c7e900d10096026801900c600bc01881b71b4e3c940b580250ba2012a031c6d105fa3a6402680190db609c407d8f250f3e08340514047808e103c1384047802e011c025cf2b036e0ae47924031800a005c23c81b71e4a1b3c1f980310ae1011e0028017090a09243e981b71aba3c9400e821900fe00c601c8e54804b001472a80310013006c6ae400580ca0024025901900de13b4002802503ca038408e83d301c60194031804720b613dc282857f0866075c74b862901aa0132031c1e51ab6012c0048a2d03ca00bc0338025144a149c08d85dd08ae001407c806309ca01d40718085009607940378e79017613bc0264067804a115c0028a2501f2019c10a80fd0012109403780e1014e141482d888b1086220445088190a7a00ec02584ed023a01947b78a0705ae1efc18086e703ee0e2c00a861320321552042c3d50049012e070806f0a7a0394044804b004a079407180f104d201a407b8d3d018e05b404240f7809600940f2806f07aa13bc73c40f181c607940258025009a03c406383d506660112063c0e503ca031c0178089014e01bc0708d371aae099c1af85910af62212063c0c701cb022403780e1008e03da063c04b004a079406381591a79031e002802501c20474578810e8113038403781e5000a009429e804b1d9a13b403280e307aa3574023905b09ee14142bf80e51419012e01281e500de029c09880e10072012c044905b0a0a28946ae80111e622334291408983ca012c012806f01c2011c6ae845701120cd40174089804a012c0f2806f01c2011c6ae84571116210c05382d71ede1fac1ab80150486)))) (q (q (ReplayFast.packedGroup 6 0x104c00980210047000c047820f0011006600980210046231c00c802f1dfe09e413f40238026008400180231e1602c42b08d9f002e00a40138861083a10ec3da4027802600840118f0b000602c402688731146064c03482890ed2036c12382591e3e1a146cf88c10d6a12dc3584013802600d40178041008a39e4845876906ae00ac760864d00563b040608d3d0c22000c026804b004e361c0078066809710342c78ecb059e406447385bd001100ae001804d0b1e1d94345802a8083004c01a802f0046014432781db00823a346c08017009501060ed8003009a163c020850b0eca1a2c0db847500561714235404183b6354402081031e1901066a88003009a2ccc46980850a6a14f4020843105ea154a028c64f006600ec0118013005e000c02681db012a012c2e681b700520322025c1b71d19008e016806c8027004c011840d006a012c02840558006013454380090b1a160c1da8e4e80a3000c026806b008a030454382890ed234f4004849f001e16342c18e40804700d4017805501e606dc7604013806a00bc009802300ae013a011c003009a014423a802b0f3a008c23540518a16000c026805108421634430800910e6064c02d4013805e015c079804f002601cc0c08233013e193c5d98d99052e294c0414057806a1934011848f1b0d00d60f680350022005402b80f3018201ce0118d1a80db10340054057806a004400c802f03da000c02480570012000c0f68049009a0b3c04288410e6e01ec036803c80af000c0268035005e163c008801900ae27442f985350a7a21d441f8f8117ca141403980850d9a00d40088019001a0084001804d0cd21e340c58d511c9203bc5a9829106c202aa042cd5b09de3c4203dcd4f09de00f2039c011000601341ab837b0f763dbc0d68d4f058a391a02bc003009a12dc25c806921160a2435987510f1a014e5098f10806b07b4001804d006a01242c7804100ae274201ac03500a6016e543806880a700d40e8837f1802023401782df0fd23c12027c0231b35011e0118d78806b00d40198003009a00242c68743000601340178009006a013c019858d03da1de4024830d0a0601a402380a900b1013e2858b9d032900d60278003009a00242c6802f00a600d4131868b1aae006c6d0405980f6040201ac003009a16340f680350092010480d80578882072a020c4430e1500d60f68041006a0162020c003009a0de43e5807b081a015c1ec80411ab5015e7d48e5280a7013c001804d001200bc029830d00d1014e001804d0b1a07b402982792116015c1bc805980b63bea02bc03d081a03043298d5b1f52353a029c1ed00060134345850b0722011c024404f80060134004858d0b05011e13c908b0ed20de4023404b805a002a023c2611b3100ae001804d08ee009c6c3825b08d5009e12c82611d8d008601084110006013407d802f004e00ac32783a11f2a00240698f29008e01a43b5805910de356c455809f048e178a023c003009a022c3b48d5b048e08ac2c540278042029420880271d961b3c15c8ec7015e000c02686110171009e07d802f004202940138411008e012c15c80351e02000c02684770036353c80e88670cc202fa025c0351e09011e07d802f004202940138003009a011c7828da508f209e401f404781f600bc01080a5004e000c02682b9008e422c3b482890736046425b82791b3216fc82385ce808f11ac01fd06d00d10086052802700423bec78880fb074200bc760803584f2012a018c00d001500ae32781db07423692013c6d70822401c0108003009a0bf432380fb0c9e00bc0248031004e05ac2cd8f111e523b2c05d8477007e00ac01a8da4807f052c1ed82c101b20b8430b830906a900c6132813d07ce3c42013c003009a1b5c20890070042009c09e8f111e52033405c402780061b5c17e84110c8e193c02480fb005e401c010804d004e3c347608e491b362ccc01c85bb018621e4168829f01ae00c2013c6d700060134235803f1c9e013c01c8026807f000c02686d7014e16ec7208d79018e00d612482d101ae002414f8bf70bc500ae7888f291d96031c6d240218fb6092c0178003009a1fe4782864d0d1219e4290845700120edc6ad847500563b2c16b802103563ca474b80cf0d7a02142d1833f0d4900ae509855d02c500863b082d7002215643ac824900e63a5a001c00303ca014c01a866f0056024c0f48057005e36940f28003066200240108d5b1e52162c3a083de8057000c04385ad03ca014c01f80690af200d4015804708ea11bc37a84b7097a03b42758e531b4a3a5c2ad8d5a8057000c04385ad0afe014c0f2803f00d200dc2bc80350cde0254198800900423c347468efb0f8200ac1af88e90b7a00ba023c1e500a6000c04385ad008e1f4c69b404783ca00d4029803f0006021c2bf8069006e19bc04a8331001200843de804711ce13ac0508635097a193c37a804509c61ab43c1874906be3c046a7844d0111021e02980030cde079423880ad08ea011e0238f1080a7103c0574035875a000e00181e5081e00d40438d9e806b000c0f280211e3e00d424280de806b000c02988c703ca008478f840f039e03746aa842b003a00d406580df81523c2a06ec00303ca073c0348053118e00840af8f1e800b001408440d7800a120a06ac00506b1033600285ca8197001425840c7800a) (ReplayFast.packedGroup 5 0xc026803700d200340038a870796002200bc03700d200e40068017003635e406a8da4802f00cc039800c801f003c0098659001a001c001804d03b6005c03484df006e12e42288065012a006400e8003009a12e401b800d00423544062850306fe09da00ec003009a001c00780130cb2076c00b8069006e12e400684df08a2019403c8019812a366c1738d1a802f004c32c81db001e00340038003009a2a1c14487690012026412d82510b1a019423280950166160c02a8d78801f0034009802d07d50036009800f001a12d4004400f801a0024003801300060134024887b001e01a40228511002e2822007c013001a002443d800300921b1c003804d21160a243b4836b001e006400e878d0a1e0aac0fd84ba803b000c0248013001a0024363816f000e000c026858f0bee014c21d844103ba3ca2007c1d5096e1dbc0518a2c801b00540038003009a1ce4006830d003a01a48458289202a0e041e486b3096e1dc2006c013001e01d4009800f0cb2076c010800d00061ce407a804d000e16342fa80db0d8a191c25780e71299007e003800302e60132007c00f000e004c001804d003e006c0b98264803f17a403b8d5a801f00ec019801d0022003c00f85e9004a361a00fc01312ce01d404a401d800e000c0d2804c802b004c36580150cb2063200ac0130d960bf400a8003009200740038003009a14440348b0d00121c24473858f00261ae41ab87490f060a243b486b30d5e12dc1558307027200cc6ad401580261b2c17e801d002a0acc00380130006013401e80490f3e163c00d83f91b4a08346bc401d802a004c006867d003317a400bc265008600c200ac17d0025001e010800700fa00840118007802600840038015002e00646cf4017802e01d478540198026259c00ac0070042231c0088015004e3552003c00700da001c01080031e16006406d80b1003a1f4c6aa401d80423c2c00180b1002619640268065003a41b4034800b00360bc42578a0d01ea253200ec01300ca14b200cc019003a008400f80278036367a00fc021118e000c0268479007e004c0108003009a422c1448769150e0da41238f23051a081c78f401d8032008446380070006013400d8d9f08f2026c836882100d20a243b49015048e01fc0fc803905a239340aa809c803300840038013000601346aa87d308ea11e40308d9f0ca20f6c13087690121001e0108013000e3a4400c80771e4500660108f0b003a0084001804d1aaa1f4c23c801e800f059400380130042000c00c908b05121da41cd8007145a0e041e483c7016a02dc040801d0a5500660b2804d00d21d2c5168a0c8027004c01080df0032)) (q (ReplayFast.packedGroup 3 0x4c36d8021000601340058ebf150e422c1448009000a0d5c2c68e410a7a26dc7bd8ecb132e1e0c17f805c80170004006800700260084001804d00162a1c845828900120d5c2c680171a62028c008801900aa072c84383d28033011c00640178b1a14f45c189b7110622143c18f5710e61acc25b84c109920cbc222846300e6111c2268475085a013a005c00f001a004c0108003150e00160e1908b05121da404b8373017a2e2c4f9898707b60e9c4e384c900e22b7c135800b20a616cc32285d51ea90006006803700d2005c035800101a202ca000c03700d2000400680070042000c0608019150e09dc0024019802e) (q (ReplayFast.packedGroup 2 0x1400080070026000c02687c1060e3e7443c80090afe119c3638a8706fe02343ae900901fe01bc23540058002003c00680070026000c026800500d2011425c800b1ab60044183800900c6023443d80588017001c0078003009a001403484b90002004c03b85e9060e3e7402f8008800b003c0068015000e) (ReplayFast.packedGroup 1 0xf28005001e0034001804d000212dc25c80690036422c144876906d20462000c0050026000443d801f00110006007800d01e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35702 : (runProg 6 (evenMask 217) (s35702,get4 s35702 0) p35702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h35 h50 h51 h57 h67 h69 h74 h85 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4971,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5787,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z7120,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3697,Z285,Z285⟩,⟨(R u85 Z1186 85),Z5075,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1941,Z6238,Z1941,Z1941⟩,⟨(R (R Z2755 u50 50) u53 53),Z7404,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3885,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1363,Z5224,Z1363,Z1363⟩,⟨Z2134,Z6602,Z2134,Z2134⟩,⟨Z2995,(R Z7583 u19 19),Z2995,Z2995⟩⟩,⟨⟨Z657,Z4803,Z657,Z657⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨Z2300,(R Z6933 u19 19),Z2300,Z2300⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4995,Z1018,Z1018⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5980 u19 19),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7156 u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨(R u96 Z1232 96),Z5121,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1963,Z6310,Z1963,Z1963⟩,⟨(R Z2784 u117 117),Z7441,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,⟨Z1405,Z5261,Z1405,Z1405⟩,⟨(R u74 Z2171 74),Z6734,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3051 u115 115),(R Z7615 u19 19),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 Z704 74),Z4907,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1556 96),Z5464,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R Z6966 u19 19),Z2333,Z2333⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z148,Z3560,Z148,Z148⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5019,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u51 (R u35 Z1784 35) 51),Z6046,(R u51 (R u35 Z1784 35) 51),(R u51 (R u35 Z1784 35) 51)⟩,⟨(R u113 Z2508 113),(R Z7307 u19 19),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3842,Z354,Z354⟩,⟨Z1284,Z5148,Z1284,Z1284⟩,⟨(R u119 Z2013 119),Z6382,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7491 u19 19),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4452,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6796,Z2218,Z2218⟩,⟨Z3121,Z7760,Z3121,Z3121⟩⟩,⟨⟨Z749,Z4930,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5588,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z7054,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3327⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3635,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1131 85),Z5055,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1873,Z6098,Z1873,Z1873⟩,⟨(R u116 Z2668 116),(R Z7351 u59 59),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3868,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1336 74),Z5194,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2067 112),(R Z6440 u19 19),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7529 u59 59),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z607 74),Z4745,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1488 u21 21),Z5344,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2249 48),Z6832,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3163⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4946,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5711,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z7085,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u81 81),Z4976,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1657 96),Z5879,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z7127,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z292,Z3704,Z292,Z292⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5080,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1948,Z6254,Z1948,Z1948⟩,⟨Z2771,Z7410,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z502 74),Z4056,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2141,Z6634,Z2141,Z2141⟩,⟨Z3026,(R Z7589 u19 19),Z3026,Z3026⟩⟩,⟨⟨(R Z666 u69 69),Z4828,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1522 32),Z5376,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,Z6948,Z2308,Z2308⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3514,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1025 116),Z5000,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R u112 Z2475 112),(R Z7170 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3764,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1241 96),Z5132,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1970,Z6324,Z1970,Z1970⟩,⟨(R u119 Z2823 119),Z7446,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z522,Z4204,Z522,Z522⟩,⟨Z1409,Z5265,Z1409,Z1409⟩,⟨(R u74 Z2178 74),Z6741,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7625 u19 19) u59 59),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R u74 Z716 74),Z4913,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),Z5511,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,Z6982,Z2337,Z2337⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z154,Z3569,Z154,Z154⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨(R u35 Z1819 35),(R Z6052 u19 19),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7322 u19 19),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z372,Z3849,Z372,Z372⟩,⟨(R Z1302 u81 81),Z5157,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2023 119),Z6400,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),(R Z7498 u19 19),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5303,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z6803,Z2228,Z2228⟩,⟨(R (R Z3131 u53 53) u57 57),Z7809,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z765,Z4934,Z765,Z765⟩,⟨(R u96 Z1602 96),Z5612,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),Z7061,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3335⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1138,Z5060,Z1138,Z1138⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6118 u19 19),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z7360 u59 59),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3872,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1341 74),Z5198,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2074 112),(R Z6448 u19 19),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7543,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4758,Z622,Z622⟩,⟨(R u85 Z1500 85),Z5349,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2261 48),Z6866,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3176⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4950,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),Z5720,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,Z7092,Z2401,Z2401⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3455,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4981,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5943,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),Z7134,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3715,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1194 119),Z5092,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1954,Z6282,Z1954,Z1954⟩,⟨Z2776,(R Z7416 u19 19),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z506 74),Z4072,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1397,Z5242,Z1397,Z1397⟩,⟨(R Z2161 u10 10),Z6678,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3032,(R (R Z7595 u19 19) u59 59),Z3032,Z3032⟩⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u32 Z1532 32),Z5390,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,Z6954,Z2314,Z2314⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z5006,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1762,Z6019,Z1762,Z1762⟩,⟨(R u112 Z2479 112),Z7296,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z335,Z3817,Z335,Z335⟩,⟨(R u96 Z1247 96),Z5140,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1974,Z6346,Z1974,Z1974⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7465,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4236,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1418 32),Z5269,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2182 74),(R Z6766 u19 19),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u116 Z3086 116),(R (R Z7632 u19 19) u59 59),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z736,Z4922,Z736,Z736⟩,⟨(R u32 Z1574 32),Z5542,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2341,Z6993,Z2341,Z2341⟩,Z3319⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R u85 Z1122 85),Z5034,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1844 u52 52),Z6070,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2553 113),(R Z7329 u19 19),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨(R u48 Z2045 48),(R Z6412 u19 19),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2934 113),Z7514,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z590,Z4656,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5317,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u99 99),(R Z6808 u19 19),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3144,Z7824,Z3144,Z3144⟩⟩,⟨⟨Z771,Z4938,Z771,Z771⟩,⟨(R u96 Z1606 96),Z5653,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z7067,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3351⟩⟩,⟨⟨⟨Z260,Z3663,Z260,Z260⟩,⟨Z1147,Z5065,Z1147,Z1147⟩,⟨(R (R Z1922 u69 69) u117 117),Z6132,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7380,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6526 u59 59),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,Z7549,Z2985,Z2985⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4769,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1505,Z5356,Z1505,Z1505⟩,⟨(R u112 Z2275 112),(R Z6883 u59 59),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3189⟩,⟨⟨Z897,Z4957,Z897,Z897⟩,⟨(R u96 Z1645 96),Z5743,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z7097 u19 19),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1014 u19 19) u52 52),Z4991,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5966,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z7149,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R u32 Z1218 32),Z5103,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1958,Z6296,Z1958,Z1958⟩,⟨Z2780,(R Z7422 u19 19),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z510 74),Z4100,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨Z2167,Z6717,Z2167,Z2167⟩,⟨(R Z3046 u115 115),(R Z7609 u19 19),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z693 u10 10),Z4881,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1546 96),Z5405,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,(R Z6960 u19 19),Z2327,Z2327⟩,Z3260⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3540,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1036,Z5015,Z1036,Z1036⟩,⟨(R u51 (R u35 Z1773 35) 51),Z6038,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u112 Z2483 112),Z7302,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3829,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5144,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1990 35),Z6364,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7486 u59 59),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z548,Z4304,Z548,Z548⟩,⟨(R u32 Z1426 32),Z5274,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2200 35),Z6785,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3105,Z7713,Z3105,Z3105⟩⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5546,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2345,Z7019,Z2345,Z2345⟩,Z3323⟩⟩,⟨⟨⟨Z184,Z3618,Z184,Z184⟩,⟨(R u85 Z1127 85),Z5044,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u116 Z1863 116),Z6090,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2557 113),Z7345,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨Z1322,Z5184,Z1322,Z1322⟩,⟨(R u112 Z2058 112),(R Z6430 u19 19),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2942,(R Z7520 u59 59),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z595 74),Z4733,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1473,Z5332,Z1473,Z1473⟩,⟨(R Z2241 u99 99),(R Z6815 u19 19),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3155 u117 117)⟩,⟨⟨Z775,Z4942,Z775,Z775⟩,⟨(R u32 Z1627 32),Z5667,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z7072,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3375⟩⟩,⟨⟨⟨Z264,Z3670,Z264,Z264⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5069,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1931,Z6158,Z1931,Z1931⟩,⟨Z2748,(R Z7398 u19 19),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z489 74),Z3880,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1352 74),Z5212,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2110,Z6550,Z2110,Z2110⟩,⟨Z2990,(R Z7566 u59 59),Z2990,Z2990⟩⟩,⟨⟨Z647,Z4776,Z647,Z647⟩,⟨(R u85 Z1509 85),Z5363,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2285 112),(R Z6919 u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3205⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4967,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5771,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z7104 u19 19),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3443,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z930 u81 81),Z4972,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1654 96),Z5791,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z7121,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z287,Z3699,Z287,Z287⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5076,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1942,(R Z6242 u19 19),Z1942,Z1942⟩,⟨(R (R Z2756 u50 50) u53 53),Z7406,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3886,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1372,Z5225,Z1372,Z1372⟩,⟨Z2135,Z6610,Z2135,Z2135⟩,⟨Z2996,(R Z7585 u19 19),Z2996,Z2996⟩⟩,⟨⟨Z660,Z4804,Z660,Z660⟩,⟨Z1519,Z5373,Z1519,Z1519⟩,⟨Z2302,Z6936,Z2302,Z2302⟩,Z3211⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3496,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1019 116),Z4996,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1749,Z5986,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z7157,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3761,Z310,Z310⟩,⟨(R u96 Z1235 96),Z5122,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1967,Z6312,Z1967,Z1967⟩,⟨(R Z2785 u117 117),(R Z7442 u59 59),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u74 Z2172 74),(R Z6735 u19 19),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R (R Z7616 u19 19) u59 59),Z3052,Z3052⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R u96 Z1557 96),Z5466,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z6968 u19 19),Z2334,Z2334⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z149,Z3561,Z149,Z149⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5020,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u51 (R u35 Z1785 35) 51),Z6047,(R u51 (R u35 Z1785 35) 51),(R u51 (R u35 Z1785 35) 51)⟩,⟨(R u113 Z2509 113),Z7315,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z357,Z3845,Z357,Z357⟩,⟨Z1287,Z5152,Z1287,Z1287⟩,⟨(R u119 Z2017 119),Z6390,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2876 119),(R Z7493 u19 19),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4460,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1444 96),Z5287,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,Z6798,Z2219,Z2219⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7766 u59 59),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z761,Z4931,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5603,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R Z7055 u19 19),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3328⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3637,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R (R Z1892 u33 33) u53 53),Z6106,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2670 116),Z7354,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3869,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1337,Z5195,Z1337,Z1337⟩,⟨(R u112 Z2070 112),(R (R Z6442 u19 19) u59 59),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7530,Z2965,Z2965⟩⟩,⟨⟨Z616,Z4751,Z616,Z616⟩,⟨Z1489,Z5345,Z1489,Z1489⟩,⟨(R u48 Z2254 48),Z6860,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3164⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4947,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1635 32),Z5712,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2388 112),Z7087,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3451,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z967,Z4977,Z967,Z967⟩,⟨(R u96 Z1658 96),Z5883,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z7129,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z293,Z3706,Z293,Z293⟩,⟨Z1191,Z5083,Z1191,Z1191⟩,⟨Z1950,Z6262,Z1950,Z1950⟩,⟨Z2773,(R Z7412 u19 19),Z2773,Z2773⟩⟩,⟨⟨(R u74 Z503 74),Z4060,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨Z2144,Z6642,Z2144,Z2144⟩,⟨Z3028,(R Z7590 u19 19),Z3028,Z3028⟩⟩,⟨⟨(R Z668 u69 69),Z4839,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1523 32),Z5377,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6949,Z2311,Z2311⟩,(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3515,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1027,Z5001,Z1027,Z1027⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,⟨(R u112 Z2476 112),(R Z7172 u59 59),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3810,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1242 96),Z5133,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1971,Z6338,Z1971,Z1971⟩,⟨(R u119 Z2833 119),(R Z7451 u59 59),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z529,Z4212,Z529,Z529⟩,⟨Z1411,Z5266,Z1411,Z1411⟩,⟨Z2179,Z6745,Z2179,Z2179⟩,⟨(R Z3078 u52 52),(R Z7626 u19 19),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z721,Z4915,Z721,Z721⟩,⟨(R u96 Z1561 96),Z5537,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z6985,Z2338,Z2338⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z156,Z3572,Z156,Z156⟩,⟨(R Z1116 u21 21),Z5030,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u35 Z1820 35),Z6058,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7324 u19 19),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z377,Z3854,Z377,Z377⟩,⟨(R Z1304 u81 81),Z5160,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2025 u99 99),(R Z6406 u19 19),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2928 113),(R (R Z7499 u19 19) u59 59),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u10 10),Z4572,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1451 96),Z5304,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R Z6804 u59 59),Z2231,Z2231⟩,⟨Z3132,(R Z7815 u59 59),Z3132,Z3132⟩⟩,⟨⟨Z766,Z4935,Z766,Z766⟩,⟨(R u96 Z1603 96),Z5618,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z7063,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3337⟩⟩,⟨⟨⟨Z247,Z3651,Z247,Z247⟩,⟨Z1139,Z5062,Z1139,Z1139⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6120 u19 19),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z7372,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5199,Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6494,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R Z7544 u59 59),Z2978,Z2978⟩⟩,⟨⟨Z628,Z4760,Z628,Z628⟩,⟨(R u85 Z1501 85),Z5351,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2269 112),Z6875,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3181⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4951,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5727,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7093 u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4983,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5951,Z1712,Z1712⟩,⟨(R u48 Z2457 48),(R Z7135 u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3716,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1209 32),Z5094,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,(R Z6286 u59 59),Z1955,Z1955⟩,⟨Z2777,(R Z7418 u19 19),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z507 74),Z4076,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1398,Z5247,Z1398,Z1398⟩,⟨(R Z2162 u10 10),Z6686,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,(R Z7596 u19 19),Z3035,Z3035⟩⟩,⟨⟨Z679,Z4859,Z679,Z679⟩,⟨(R u32 Z1533 32),Z5394,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z6956,Z2315,Z2315⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3531,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u116 Z1031 116),Z5007,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1763,(R Z6022 u59 59),Z1763,Z1763⟩,⟨(R u112 Z2480 112),Z7297,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z346,Z3823,Z346,Z346⟩,⟨Z1254,Z5141,Z1254,Z1254⟩,⟨Z1975,(R Z6350 u19 19),Z1975,Z1975⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7466 u59 59),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4260,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1419 32),Z5270,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,Z6776,Z2183,Z2183⟩,⟨(R u116 Z3087 116),Z7692,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z737,Z4923,Z737,Z737⟩,⟨(R u32 Z1575 32),Z5543,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,Z6996,Z2342,Z2342⟩,Z3320⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R u85 Z1124 85),Z5035,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1856 116),Z6074,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2554 113),(R (R Z7330 u19 19) u59 59),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z3861,Z382,Z382⟩,⟨Z1309,Z5173,Z1309,Z1309⟩,⟨(R u48 Z2047 48),(R Z6418 u19 19),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),Z7515,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4676,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1458 96),Z5319,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R Z6810 u19 19),Z2238,Z2238⟩,Z3147⟩,⟨⟨Z772,Z4939,Z772,Z772⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z7068,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3352⟩⟩,⟨⟨⟨Z261,Z3665,Z261,Z261⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u117 117),Z6138,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7389,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u74 Z1349 74),Z5203,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6530,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2987,Z7551,Z2987,Z2987⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4773,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1506 85),Z5357,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),(R Z6888 u19 19),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3191⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4958,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5744,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z7099 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1015 u52 52),Z4992,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1734 u33 33),Z5970,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2463 48),(R Z7150 u59 59),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z305,Z3756,Z305,Z305⟩,⟨(R u32 Z1219 32),Z5104,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,(R Z6298 u19 19),Z1959,Z1959⟩,⟨(R Z2781 u117 117),Z7436,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R u74 Z511 74),Z4104,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1402,Z5258,Z1402,Z1402⟩,⟨Z2168,(R Z6718 u19 19),Z2168,Z2168⟩,⟨(R Z3047 u115 115),(R (R Z7610 u19 19) u59 59),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z697 u10 10),Z4889,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z5416,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,(R Z6961 u19 19),Z2329,Z2329⟩,Z3264⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨(R u85 Z1070 85),Z5016,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u51 (R u35 Z1775 35) 51),Z6042,(R u51 (R u35 Z1775 35) 51),(R u51 (R u35 Z1775 35) 51)⟩,⟨(R u112 Z2484 112),Z7304,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3830,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5145,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1992,Z6370,Z1992,Z1992⟩,⟨(R Z2866 u52 52),Z7487,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z554,Z4352,Z554,Z554⟩,⟨(R u32 Z1430 32),Z5275,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z6790,Z2202,Z2202⟩,⟨Z3108,Z7724,Z3108,Z3108⟩⟩,⟨⟨Z741,Z4927,Z741,Z741⟩,⟨(R u32 Z1579 32),Z5548,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2346,Z7028,Z2346,Z2346⟩,Z3324⟩⟩,⟨⟨⟨Z185,Z3619,Z185,Z185⟩,⟨(R u85 Z1128 85),Z5045,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u116 Z1864 116),Z6092,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2558 113),Z7346,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z403,Z3865,Z403,Z403⟩,⟨(R Z1328 u10 10),Z5185,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2061 112),(R Z6432 u19 19),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z7523,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4734,Z599,Z599⟩,⟨Z1476,Z5334,Z1476,Z1476⟩,⟨Z2242,(R (R Z6816 u19 19) u59 59),Z2242,Z2242⟩,(R Z3156 u117 117)⟩,⟨⟨Z777,Z4943,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5669,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z7079,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3378⟩⟩,⟨⟨⟨Z267,Z3672,Z267,Z267⟩,⟨(R u119 Z1181 119),Z5070,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1934,(R Z6162 u59 59),Z1934,Z1934⟩,⟨Z2749,Z7400,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z491 74),Z3881,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1353 74),Z5213,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2116,Z6558,Z2116,Z2116⟩,⟨Z2991,(R Z7578 u19 19),Z2991,Z2991⟩⟩,⟨⟨Z648,Z4778,Z648,Z648⟩,⟨(R u85 Z1510 85),Z5365,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2286 112),Z6925,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3206⟩,⟨⟨Z920,Z4968,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5774,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R Z7105 u19 19) u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z4973,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1655 96),Z5809,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z7123,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z288,Z3701,Z288,Z288⟩,⟨(R u85 Z1188 85),Z5077,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1943,(R Z6244 u19 19),Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),Z7408,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z499 74),Z3984,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1383 u59 59),Z5226,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨Z2997,(R (R Z7586 u19 19) u59 59),Z2997,Z2997⟩⟩,⟨⟨Z663,Z4805,Z663,Z663⟩,⟨(R u32 Z1520 32),Z5374,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,(R Z6944 u59 59),Z2305,Z2305⟩,(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1022 116),Z4997,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1750,Z5990,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z7164,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R u96 Z1236 96),Z5127,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1968,Z6318,Z1968,Z1968⟩,⟨(R u119 Z2821 119),Z7443,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z520,Z4172,Z520,Z520⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨Z2176,Z6738,Z2176,Z2176⟩,⟨(R (R Z3073 u52 52) u59 59),(R Z7617 u19 19),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R u74 Z714 74),Z4911,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z5467,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R (R Z6969 u19 19) u59 59),Z2335,Z2335⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z152,Z3564,Z152,Z152⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5021,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6048,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2518 113),(R Z7318 u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3847,Z359,Z359⟩,⟨Z1292,Z5154,Z1292,Z1292⟩,⟨Z2018,(R Z6394 u59 59),Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R Z7494 u19 19),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4496,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z5293,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,⟨(R Z3128 u57 57),(R Z7768 u59 59),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z762,Z4932,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5610,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z7057,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3331⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3639,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1134,Z5058,Z1134,Z1134⟩,⟨(R (R Z1893 u5 5) u33 33),Z6110,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2671 116),Z7355,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3870,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1339 74),Z5196,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2071 112),(R (R Z6444 u19 19) u59 59),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7539,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4755,Z618,Z618⟩,⟨(R u85 Z1497 85),Z5346,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2255 48),(R Z6861 u59 59),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3166⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4948,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z7088,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3452,Z35,Z35⟩,⟨(R (R Z984 u81 81) u115 115),Z4978,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5891,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),Z7130,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3708,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 Z1192 119),Z5087,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1951,Z6266,Z1951,Z1951⟩,⟨Z2774,(R Z7413 u19 19),Z2774,Z2774⟩⟩,⟨⟨(R u74 Z504 74),Z4064,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1395,Z5240,Z1395,Z1395⟩,⟨Z2150,(R Z6646 u59 59),Z2150,Z2150⟩,⟨Z3029,(R Z7592 u19 19),Z3029,Z3029⟩⟩,⟨⟨(R Z669 u69 69),Z4843,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1530 32),Z5379,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z6951,Z2312,Z2312⟩,(R u119 Z3248 119)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1028 116),Z5002,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1760,Z6017,Z1760,Z1760⟩,⟨(R u112 Z2477 112),Z7293,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3813,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1244 96),Z5138,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,(R Z6342 u59 59),Z1972,Z1972⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7461,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z531,Z4216,Z531,Z531⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u74 Z2180 74),Z6747,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u116 Z3080 116),(R (R Z7630 u19 19) u59 59),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z724,Z4916,Z724,Z724⟩,⟨Z1572,Z5540,Z1572,Z1572⟩,⟨Z2339,Z6987,Z2339,Z2339⟩,Z3317⟩⟩,⟨⟨⟨Z158,Z3589,Z158,Z158⟩,⟨(R Z1119 u21 21),Z5031,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u35 Z1822 35),Z6062,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7325 u19 19),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z378,Z3858,Z378,Z378⟩,⟨(R Z1305 u81 81),Z5166,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2030,(R Z6408 u19 19),Z2030,Z2030⟩,⟨(R u113 Z2930 113),(R Z7500 u19 19),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z587 u10 10),Z4604,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1452 96),Z5305,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2234,Z6805,Z2234,Z2234⟩,⟨Z3138,Z7816,Z3138,Z3138⟩⟩,⟨⟨Z767,Z4936,Z767,Z767⟩,⟨(R u96 Z1604 96),Z5632,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z7065,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3339⟩⟩,⟨⟨⟨Z258,Z3658,Z258,Z258⟩,⟨Z1140,Z5063,Z1140,Z1140⟩,⟨Z1899,Z6126,Z1899,Z1899⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7375 u59 59),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1343 74),Z5200,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨Z2979,Z7545,Z2979,Z2979⟩⟩,⟨⟨Z634,Z4762,Z634,Z634⟩,⟨Z1502,Z5353,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6881 u59 59),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3182⟩,⟨⟨Z883,Z4952,Z883,Z883⟩,⟨(R u96 Z1643 96),Z5733,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7094,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4984,Z989,Z989⟩,⟨Z1723,Z5954,Z1723,Z1723⟩,⟨(R u48 Z2458 48),Z7136,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3719,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1212 32),Z5097,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1956,Z6290,Z1956,Z1956⟩,⟨Z2778,(R Z7420 u19 19),Z2778,Z2778⟩⟩,⟨⟨(R u74 Z508 74),Z4084,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨Z2164,(R Z6710 u59 59),Z2164,Z2164⟩,⟨Z3038,(R Z7605 u19 19),Z3038,Z3038⟩⟩,⟨⟨Z680,Z4861,Z680,Z680⟩,⟨(R u32 Z1534 32),Z5397,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R Z6957 u59 59),Z2318,Z2318⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1034 116),Z5013,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u51 (R u35 Z1771 35) 51),Z6026,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,⟨(R u112 Z2481 112),Z7299,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3826,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1255,Z5142,Z1255,Z1255⟩,⟨Z1976,(R Z6352 u19 19),Z1976,Z1976⟩,⟨Z2840,Z7467,Z2840,Z2840⟩⟩,⟨⟨(R Z538 u9 9),Z4276,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1420 32),Z5271,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6779,Z2189,Z2189⟩,⟨Z3088,(R Z7695 u59 59),Z3088,Z3088⟩⟩,⟨⟨Z738,Z4924,Z738,Z738⟩,⟨(R u32 Z1576 32),Z5544,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2343,(R Z6999 u59 59),Z2343,Z2343⟩,Z3321⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨(R u85 Z1125 85),Z5036,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1858 116),Z6076,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2555 113),(R Z7331 u19 19),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3862,Z383,Z383⟩,⟨Z1312,Z5178,Z1312,Z1312⟩,⟨(R u48 Z2048 48),(R Z6422 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2937 113),Z7517,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z593 74),Z4700,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1463,Z5328,Z1463,Z1463⟩,⟨(R Z2239 u99 99),(R Z6811 u19 19),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R Z3152 u117 117)⟩,⟨⟨Z773,Z4940,Z773,Z773⟩,⟨(R u96 Z1608 96),Z5665,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R Z7069 u19 19),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3359⟩⟩,⟨⟨⟨Z262,Z3666,Z262,Z262⟩,⟨(R (R Z1173 u19 19) u55 55),Z5067,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7390 u59 59),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z486 74),Z3878,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1350 74),Z5205,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6538,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7558,Z2988,Z2988⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4774,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1507 85),Z5358,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),Z6896,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3192⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4960,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5745,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z7100 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3491,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,Z4993,Z1016,Z1016⟩,⟨(R (R Z1735 u33 33) u50 50),Z5974,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z7153,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z306,Z3758,Z306,Z306⟩,⟨(R u32 Z1221 32),Z5105,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,(R Z6300 u19 19),Z1960,Z1960⟩,⟨(R Z2782 u117 117),Z7437,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨Z1403,Z5259,Z1403,Z1403⟩,⟨(R u74 Z2169 74),Z6723,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3049 u115 115),(R Z7611 u19 19),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z702 74),Z4904,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1548 96),Z5454,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,(R Z6963 u19 19),Z2331,Z2331⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z146,Z3555,Z146,Z146⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5017,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u51 (R u35 Z1782 35) 51),Z6043,(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u112 Z2485 112),(R Z7305 u59 59),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3831,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5146,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2006 119),Z6372,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7488 u59 59),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z557,Z4360,Z557,Z557⟩,⟨(R u32 Z1431 32),Z5277,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2204 35),(R Z6793 u19 19),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3109,(R Z7730 u59 59),Z3109,Z3109⟩⟩,⟨⟨Z742,Z4928,Z742,Z742⟩,⟨(R u32 Z1580 32),Z5553,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2347,(R Z7029 u59 59),Z2347,Z2347⟩,Z3325⟩⟩,⟨⟨⟨Z186,Z3620,Z186,Z186⟩,⟨(R u85 Z1129 85),Z5046,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1866 u99 99),(R Z6094 u59 59),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2665 116),Z7348,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨(R Z1330 u10 10),Z5186,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2064 112),(R Z6437 u19 19),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7526,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z605 74),Z4741,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1482,Z5340,Z1482,Z1482⟩,⟨(R u48 Z2243 48),(R Z6817 u19 19),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4944,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5693,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z7082 u19 19),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3380⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3675,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u119 Z1184 119),Z5071,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1936,Z6166,Z1936,Z1936⟩,⟨Z2750,Z7401,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z492 74),Z3883,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨Z2131,(R Z6562 u59 59),Z2131,Z2131⟩,⟨Z2993,(R Z7580 u19 19),Z2993,Z2993⟩⟩,⟨⟨Z650,Z4779,Z650,Z650⟩,⟨Z1511,Z5366,Z1511,Z1511⟩,⟨(R u112 Z2287 112),Z6927,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3207⟩,⟨⟨Z922,Z4969,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5776,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R Z7106 u19 19),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z933 u81 81),Z4974,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1656 96),Z5860,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z7126 u59 59),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z289,Z3703,Z289,Z289⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5078,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1946,Z6250,Z1946,Z1946⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7409 u59 59),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z4032,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨Z2138,Z6626,Z2138,Z2138⟩,⟨Z2998,(R Z7587 u19 19),Z2998,Z2998⟩⟩,⟨⟨(R Z665 u69 69),Z4821,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1521 32),Z5375,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2307,(R Z6946 u19 19),Z2307,Z2307⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1024 116),Z4999,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1751,Z5998,Z1751,Z1751⟩,⟨(R u112 Z2474 112),(R Z7165 u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3763,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1238 96),Z5128,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1969,Z6322,Z1969,Z1969⟩,⟨(R u119 Z2822 119),Z7445,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z521,Z4192,Z521,Z521⟩,⟨Z1408,Z5264,Z1408,Z1408⟩,⟨(R u74 Z2177 74),Z6740,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3075 u59 59),(R Z7624 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R u74 Z715 74),Z4912,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),Z5470,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,(R Z6970 u19 19),Z2336,Z2336⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z153,Z3566,Z153,Z153⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨Z1818,(R Z6050 u19 19),Z1818,Z1818⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7321 u19 19),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨(R Z1301 u81 81),Z5156,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u119 Z2019 119),Z6398,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),(R Z7496 u19 19),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z564 u67 67),Z4536,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1446 96),Z5298,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z6801,Z2227,Z2227⟩,⟨(R (R Z3130 u53 53) u57 57),Z7800,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z763,Z4933,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5611,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z7058,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3333⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3641,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1137,Z5059,Z1137,Z1137⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6114,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),Z7359,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3871,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1340,Z5197,Z1340,Z1340⟩,⟨(R u112 Z2073 112),(R Z6446 u19 19),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7541,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4757,Z621,Z621⟩,⟨Z1499,Z5347,Z1499,Z1499⟩,⟨(R u48 Z2260 48),Z6862,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3167⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4949,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5715,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z7090,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4979,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5923,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z7132,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3710,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 Z1193 119),Z5091,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1953,Z6274,Z1953,Z1953⟩,⟨Z2775,(R Z7415 u19 19),Z2775,Z2775⟩⟩,⟨⟨(R u74 Z505 74),Z4068,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1396,Z5241,Z1396,Z1396⟩,⟨(R Z2158 u10 10),Z6650,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3031,(R Z7594 u19 19),Z3031,Z3031⟩⟩,⟨⟨(R Z670 u69 69),Z4849,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1531 32),Z5380,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,Z6952,Z2313,Z2313⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5004,Z1029,Z1029⟩,⟨Z1761,Z6018,Z1761,Z1761⟩,⟨(R u112 Z2478 112),(R Z7294 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z334,Z3816,Z334,Z334⟩,⟨(R u96 Z1245 96),Z5139,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1973,(R Z6344 u59 59),Z1973,Z1973⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7463,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z533 u9 9),Z4232,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1414 32),Z5268,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2181 74),Z6765,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3082,(R Z7631 u19 19),Z3082,Z3082⟩⟩,⟨⟨Z735,Z4921,Z735,Z735⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,(R Z6990 u59 59),Z2340,Z2340⟩,Z3318⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨Z1121,Z5033,Z1121,Z1121⟩,⟨Z1833,Z6064,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7327 u19 19),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z379,Z3859,Z379,Z379⟩,⟨(R Z1306 u81 81),Z5167,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2039 48),(R Z6410 u19 19),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),Z7512,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4632,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1456 96),Z5306,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u99 99),(R Z6807 u19 19),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3141,(R Z7817 u59 59),Z3141,Z3141⟩⟩,⟨⟨Z768,Z4937,Z768,Z768⟩,⟨(R u96 Z1605 96),Z5641,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R Z7066 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3341⟩⟩,⟨⟨⟨Z259,Z3661,Z259,Z259⟩,⟨Z1141,Z5064,Z1141,Z1141⟩,⟨(R (R Z1920 u69 69) u117 117),Z6130,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7378,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u74 Z1347 74),Z5201,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2084,Z6506,Z2084,Z2084⟩,⟨Z2984,Z7547,Z2984,Z2984⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4763,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1503 85),Z5355,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2274 112),Z6882,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3184⟩,⟨⟨Z894,Z4956,Z894,Z894⟩,⟨(R u96 Z1644 96),Z5738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z7096 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3465,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z1725,Z5958,Z1725,Z1725⟩,⟨(R u48 Z2461 48),Z7145,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z299,Z3724,Z299,Z299⟩,⟨(R u32 Z1215 32),Z5100,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨Z2779,(R (R Z7421 u19 19) u59 59),Z2779,Z2779⟩⟩,⟨⟨(R u74 Z509 74),Z4092,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨(R u74 Z2166 74),Z6713,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3044,(R Z7607 u19 19),Z3044,Z3044⟩⟩,⟨⟨(R Z692 u10 10),Z4878,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1535 32),Z5403,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6958,Z2326,Z2326⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3534,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u116 Z1035 116),Z5014,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u35 Z1772 35),Z6030,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u112 Z2482 112),Z7300,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3827,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5143,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R Z2864 u55 55),Z7480,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z544,Z4296,Z544,Z544⟩,⟨(R u32 Z1425 32),Z5272,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,(R Z6780 u19 19),Z2193,Z2193⟩,⟨Z3101,Z7696,Z3101,Z3101⟩⟩,⟨⟨Z739,Z4925,Z739,Z739⟩,⟨(R u32 Z1577 32),Z5545,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2344,Z7017,Z2344,Z2344⟩,Z3322⟩⟩,⟨⟨⟨Z183,Z3617,Z183,Z183⟩,⟨(R u85 Z1126 85),Z5042,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1860 116),Z6082,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2556 113),Z7343,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨Z1316,Z5183,Z1316,Z1316⟩,⟨(R u48 Z2050 48),(R Z6424 u19 19),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2939 113),Z7519,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z594 74),Z4704,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨(R Z2240 u99 99),(R Z6813 u19 19),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R Z3153 u117 117)⟩,⟨⟨Z774,Z4941,Z774,Z774⟩,⟨Z1624,Z5666,Z1624,Z1624⟩,⟨(R u112 Z2376 112),Z7071,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3372⟩⟩,⟨⟨⟨Z263,Z3668,Z263,Z263⟩,⟨(R u85 Z1177 85),Z5068,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1930,Z6150,Z1930,Z1930⟩,⟨Z2734,(R Z7395 u59 59),Z2734,Z2734⟩⟩,⟨⟨(R u74 Z488 74),Z3879,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6542,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2989,(R Z7564 u59 59),Z2989,Z2989⟩⟩,⟨⟨Z645,Z4775,Z645,Z645⟩,⟨Z1508,Z5360,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z6918,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3202⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4966,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5746,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z7102 u19 19),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4994,Z1017,Z1017⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5978 u19 19),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z7155,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨(R u96 Z1229 96),Z5110,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1962,Z6306,Z1962,Z1962⟩,⟨(R Z2783 u117 117),Z7439,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,⟨Z1404,Z5260,Z1404,Z1404⟩,⟨Z2170,Z6726,Z2170,Z2170⟩,⟨(R Z3050 u115 115),(R Z7613 u19 19),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z703 74),Z4905,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1549 96),Z5459,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R Z6964 u19 19),Z2332,Z2332⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z147,Z3559,Z147,Z147⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5018,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u35 Z1783 35),Z6044,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u112 Z2487 112),Z7306,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨Z1281,Z5147,Z1281,Z1281⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7490 u19 19),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4384,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1432 32),Z5279,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),Z6795,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3115,Z7749,Z3115,Z3115⟩⟩,⟨⟨Z747,Z4929,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5561,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2348,Z7053,Z2348,Z2348⟩,Z3326⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,⟨(R u85 Z1130 85),Z5049,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1871,(R Z6096 u59 59),Z1871,Z1871⟩,⟨(R u116 Z2667 116),Z7350,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z405,Z3867,Z405,Z405⟩,⟨(R Z1333 u10 10),Z5193,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),(R Z6438 u19 19),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7528,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z606 74),Z4742,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1485,Z5342,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z6829,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3158⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4945,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5710,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z7084,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3382⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3677,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1185 85),Z5072,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1937,Z6234,Z1937,Z1937⟩,⟨Z2754,Z7403,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z495 74),Z3884,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2133,Z6566,Z2133,Z2133⟩,⟨Z2994,(R Z7581 u19 19),Z2994,Z2994⟩⟩,⟨⟨Z654,Z4789,Z654,Z654⟩,⟨(R u85 Z1512 85),Z5367,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2295,Z6932,Z2295,Z2295⟩,Z3208⟩,⟨⟨Z924,Z4970,Z924,Z924⟩,⟨(R u96 Z1652 96),Z5777,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z7118,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35702 ok35702)
