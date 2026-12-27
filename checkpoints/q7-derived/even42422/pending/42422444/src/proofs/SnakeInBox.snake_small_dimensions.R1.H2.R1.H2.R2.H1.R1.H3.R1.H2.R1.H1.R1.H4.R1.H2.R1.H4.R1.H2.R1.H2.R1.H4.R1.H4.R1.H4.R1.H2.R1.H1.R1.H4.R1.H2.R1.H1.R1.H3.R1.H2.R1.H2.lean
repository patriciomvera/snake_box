import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36688 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342663) (lf 747678909923115028) (lf 2113540)) (node (lf 1035927981128999046) (lf 8043708241229526974488) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314784459) (lf 9298276000423524368428) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608430249) (lf 909817293339967524) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 3416479) (lf 8781713111068560949270) (lf 43432789811215)) (node (lf 7583703087) (lf 9150422815860589019164) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 8855355991966666555450) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 1157552661676752978) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87421443301511) (lf 7379409277394614468624) (lf 8560181053094384680996) (lf 87421443301511)) (node (lf 16711622809) (lf 7822257243650597011486) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 9372081016405773746266) (lf 14564384981) (lf 14564384981)) (node (lf 138554170359994) (lf 1071946878649925640) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 17044242358287) (lf 9150296712871999160344) (lf 909835984299442246) (lf 17044242358287)) (node (lf 1548465) (lf 7379535391378320605224) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 738678859507204116) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 8560027918612425900046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1351813) (lf 3342675) (lf 6051225692985136201750) (lf 1351813)) (node (lf 128104984289447) (lf 6346391615862070296604) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504260) (lf 9371846805035894243374) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1958123) (lf 1157533967026012198) (lf 1958123) (lf 1958123))) (node (node (lf 6420178585566483398790) (lf 878297595049787416) (lf 8560036932408750424090) (lf 6420178585566483398790)) (node (lf 1491124) (lf 9298122869240100470812) (lf 1491124) (lf 1491124)) (node (lf 119861130453186) (lf 9371873840927309676616) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507192107217) (lf 141303217045614) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 6862999522521609830416) (lf 1071946879187402788) (lf 31337759301641)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 104575551798932480008470554) (lf 88521021014024) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153061708313116862) (lf 909835981346619400) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7010483411371519295630) (lf 9371702677753190219800) (lf 1062960570653573194) (lf 7010483411371519295630)) (node (lf 1459208065542299652) (lf 8855364989270316662824) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729121) (lf 141297177247764) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 1062927584633323534) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098951421956) (lf 3178857) (lf 8781388851895389683734) (lf 9740061028098951421956)) (node (lf 4094009381) (lf 6641584557038233780252) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 9371765743541136310324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 141301337702468) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559503) (lf 963877534318641198) (lf 891797396534116378) (lf 114910844559503)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 9150548943038434689100) (lf 65426915254343) (lf 65426915254343)) (node (lf 15369674933) (lf 81368424022024) (lf 15369674933) (lf 15369674933))) (node (node (lf 1270064574955225115) (lf 7896134284241535614992) (lf 8707809049979369701414) (lf 1270064574955225115)) (node (lf 4228341807) (lf 9372026940224896368670) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 141303216979976) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1071984262045827080) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418941878276) (lf 9371729699350954491928) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 118211393151111) (lf 9297942734051098345516) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 1062938032812687382) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260715) (lf 8781596013080202592270) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10537279621) (lf 3441009) (lf 7748524306153106620438) (lf 10537279621)) (node (lf 91277957943850287122137102) (lf 7600842270470639566876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648379043718479918) (lf 1062958374515998790) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136348821) (lf 5829873768000938803216) (lf 747687702660694052) (lf 117110136348821)) (node (lf 8120639543) (lf 8043564129339985739806) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 9372062995410194464846) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2039929) (lf 747682203089190920) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952621706) (lf 7600761203478323494936) (lf 1071967769371164740) (lf 981886983952621706)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1157533965415399438) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 8707538820807587446798) (lf 3326217) (lf 3326217))) (node (node (lf 1324087980348211239) (lf 7600896311467144855576) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 9371864818334892130348) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1062938033081122842) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1062930883168206868) (lf 1138823)) (node (lf 31338833174565) (lf 9371873814539030609944) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 7600878309163263246382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803241) (lf 945846090358997028) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014782356914191) (lf 3539325) (lf 738675005847797786) (lf 1216014782356914191)) (node (lf 7583703081) (lf 8043681221830785957916) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 8855419042361449857082) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762097385646) (lf 1071972170840522834) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488007) (lf 8855148803294062952464) (lf 7748542328248197529636) (lf 100615985488007)) (node (lf 12685107355) (lf 9150422816960100646942) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 9372081032898448162936) (lf 14564368585) (lf 14564368585)) (node (lf 1711438235534327868) (lf 909818389160312840) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 52228882915343) (lf 6641584554839210524696) (lf 8707908146763358076998) (lf 52228882915343)) (node (lf 1515681) (lf 7527172394363048755240) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 88520618704916) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 747675608032788494) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 7453178242589612261398) (lf 13355835527)) (node (lf 1044931881915957412) (lf 6862900449926877265948) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14832738507) (lf 8855364992568851546158) (lf 14832738507) (lf 14832738507)) (node (lf 68727060930637) (lf 1157540564095877158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842271574581174406) (lf 878304192388087836) (lf 891797393312874522) (lf 7600842271574581174406)) (node (lf 11363464596172608667668) (lf 9298140883638609985564) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429731860) (lf 8855401035659521736776) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507057660081) (lf 747675606019325960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84628054252200188107194376) (lf 7527109330774125920272) (lf 1044926379994939430) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 9150512888952648220702) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 10805084168) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 1071965570347876360) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843072142) (lf 6641611576436974796824) (lf 1044950570190569554) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 9150548923247225389096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 747686058896179222) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 7748524301755060109326) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171595) (lf 3178861) (lf 8560036930209727168534) (lf 1171595)) (node (lf 15906250925) (lf 7600815248872875294748) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967751) (lf 8043681235024925491252) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167084) (lf 129753177489476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 927851487487967304) (lf 8781559990880253329434) (lf 29139004497941)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 9150666036628746534988) (lf 52232641470487) (lf 52232641470487)) (node (lf 136354744402100) (lf 1044916484389896200) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 102815008792731) (lf 8855419019271705673744) (lf 1044926380934758438) (lf 102815008792731)) (node (lf 4228309023) (lf 6420241649148895789096) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 1157506477624295438) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 130849803452424) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447600132) (lf 7896017195049270280216) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8486466154191170060422) (lf 7527109346167288709164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 88520753332246) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 1044913186795225102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11611119749) (lf 3252619) (lf 7748542320551616135190) (lf 11611119749)) (node (lf 131404458746023) (lf 8043591149838238384156) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 7896161326730020814902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 108862456643654) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273109) (lf 6862891436130552741904) (lf 8560036937906308562980) (lf 954862087519273109)) (node (lf 3825541145) (lf 6862999530218191224862) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962077846) (lf 9298239993616737894484) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16712016089) (lf 945840589646282760) (lf 16712016089) (lf 16712016089))) (node (node (lf 10478020867438799962132) (lf 6346391613663047041048) (lf 1071972167417741380) (lf 10478020867438799962132)) (node (lf 516157) (lf 7822230227550390878248) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 1157540562485264398) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 693632412504244238) (lf 3375377) (lf 3375377))) (node (node (lf 161631833538599) (lf 7600959361861928157208) (lf 161631833538599) (lf 161631833538599)) (node (lf 127557845983430) (lf 7896161321232462676012) (lf 127557845983430) (lf 127557845983430)) (node (lf 1071984270166769830) (lf 84670314455066) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3522881) (lf 6125057704176870785044) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 8707754996888236507156) (lf 1089541)) (node (lf 26940786647049) (lf 9298122867041077215256) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 8043618181331607306286) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063144) (lf 1157554857613033508) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431687) (lf 3506559) (lf 8560027925209495666714) (lf 113809185431687)) (node (lf 11879702673) (lf 8855355975473992138780) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 9372026955618059157562) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 141301337997394) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191877664902) (lf 8855193839290336739344) (lf 8560235096289913225252) (lf 963857191877664902)) (node (lf 1564859) (lf 7600959365160463040542) (lf 1564859) (lf 1564859)) (node (lf 14564270233) (lf 141300800765985) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 91267384262664) (lf 2089087) (lf 2089087))) (node (node (lf 86441664234464075638292494) (lf 7527028270378879615000) (lf 1071965570885075014) (lf 86441664234464075638292494)) (node (lf 2105505) (lf 8043681228427855724584) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 1157536164841340948) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 8560036925811680657422) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 693636813906198550) (lf 891803995751956615)) (node (lf 3959808045) (lf 7822131141761518780444) (lf 3959808045) (lf 3959808045)) (node (lf 1062970472298815690) (lf 8855401021365870575662) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441600868428) (lf 1157555957258895398) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 44531361898505) (lf 878304192522305566) (lf 1062934181703090202) (lf 44531361898505)) (node (lf 1515701) (lf 9372080982320913285148) (lf 1515701) (lf 1515701)) (node (lf 119311307530389) (lf 9150666034429723279432) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445818463007429755056) (lf 945833992576417800) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320454294) (lf 7822320286348798918672) (lf 7453376409769309945894) (lf 972878685320454294)) (node (lf 12685107357) (lf 9298122870339612098590) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 111061479538696) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 1062960569982205960) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 7527055291976643887128) (lf 8781713156148537688168) (lf 270361)) (node (lf 179226167279687) (lf 9298275998224501112872) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 891801246972297238) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 891790799464349710) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624270987) (lf 3162479) (lf 891795194289618966) (lf 13624270987)) (node (lf 1062952877965025444) (lf 9371702679952213475356) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813078204559) (lf 8043618185729653817398) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 10805493828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182836931263069331460) (lf 1080981571400237142) (lf 8781596019677272358938) (lf 10182836931263069331460)) (node (lf 12819292327) (lf 7895981169550786134046) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907479) (lf 9372062994310682837068) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 693636807732150280) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073885339) (lf 9372062961325334003728) (lf 945864778902454340) (lf 120409073885339)) (node (lf 8523341855) (lf 6641611585233067819048) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1157509776159227918) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 7453151216593801478158) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 7600878297068635340824) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 9150485875051465343020) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 88521021358106) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 6051207677487115059220) (lf 3506479) (lf 3506479)))) (node (node (node (lf 774704907479498884) (lf 3449251) (lf 909809596020375574) (lf 774704907479498884)) (node (lf 1071953480082833550) (lf 8043600157037493141532) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448841) (lf 9372026953419035902006) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 1044946175029739594) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 7822122127965194256400) (lf 909817289648930852) (lf 30238650343447)) (node (lf 12416639145) (lf 7379517371482252951582) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 9298239994716249522262) (lf 5973401673) (lf 5973401673)) (node (lf 16980467931) (lf 84670314397704) (lf 16980467931) (lf 16980467931))) (node (node (lf 10537361557) (lf 6862900447727854010392) (lf 127551268520004) (lf 10537361557)) (node (lf 1056829) (lf 9371756729744811786280) (lf 1056829) (lf 1056829)) (node (lf 8523604059) (lf 1157554856136638478) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 8707556835206096961550) (lf 3490065) (lf 3490065))) (node (node (lf 100616656707719) (lf 8855337958876459368472) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 9298122878036193493036) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 747687708901818404) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227973) (lf 8560027921910960783380) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 2483200005) (lf 3457357) (lf 8781596016378737475604) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 9298275989428408090648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625469003) (lf 7896107279136445759534) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052578913616040) (lf 141298250989604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198697611) (lf 963877532305375248) (lf 747682205102555162) (lf 113811198697611)) (node (lf 11879653521) (lf 8043708243428550230044) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 9150503904843137646664) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 141302814392424) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 8707908128071660404772) (lf 1253401)) (node (lf 4094124085) (lf 9150485867354883948574) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 141296773742600) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711701987074490430) (lf 127550328700936) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87421577519247) (lf 8043537104443686584344) (lf 945866980341727306) (lf 87421577519247)) (node (lf 1728707) (lf 8855355982071061905448) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 1157552657516003348) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 891790796243107854) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 7453223278585886048278) (lf 22541666230281)) (node (lf 19998916652) (lf 9150296715071022415900) (lf 19998916652) (lf 19998916652)) (node (lf 61028197556295) (lf 9372026949020989390894) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 141300532297796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849072136) (lf 981891931754414110) (lf 7748524308352129875994) (lf 82209907429036952849072136)) (node (lf 1482917) (lf 6862945487022662680606) (lf 1482917) (lf 1482917)) (node (lf 990910679573217428) (lf 9372062992111659581512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16711852213) (lf 78073244532744) (lf 16711852213) (lf 16711852213))) (node (node (lf 50029859676187) (lf 9298059812248247402512) (lf 7748542329347709157414) (lf 50029859676187)) (node (lf 12684992669) (lf 9298140884738121613342) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 141302814277640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 1062964968028782600) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 8043564126041450856472) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 7527055302971760164908) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105561) (lf 945844442500841494) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 8781559984283183562766) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13758505099) (lf 3309935) (lf 1062931982679834646) (lf 13758505099)) (node (lf 7449468967) (lf 8043555121041219354652) (lf 7449468967) (lf 7449468967)) (node (lf 122609439662223) (lf 8855337975369133785142) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856700463) (lf 945864784204152902) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525703317) (lf 6346364587667236257808) (lf 1044919783864991770) (lf 117108525703317)) (node (lf 855785096552431766) (lf 6641611579735509680158) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441649815) (lf 9150666037728258162766) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1044917583901540360) (lf 8523800663) (lf 8523800663))) (node (node (lf 837756402579759242) (lf 6420169582758764707864) (lf 108859570569284) (lf 837756402579759242)) (node (lf 17114325179) (lf 7895990182247599030312) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1157516373229092878) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 675618013994729486) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284316102788) (lf 9150404799263056248856) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 7896125292435443646508) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 945840589646340122) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 6051225691885624573972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828892453683332) (lf 3187075) (lf 945838393039405078) (lf 918828892453683332)) (node (lf 1450033) (lf 7600896313666168111132) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 7896107285733515526202) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452495) (lf 1157555959674814538) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1252030385236410391) (lf 9297861653864642740240) (lf 1071946878650187812) (lf 1252030385236410391)) (node (lf 12416622745) (lf 9297978755151535980574) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 15772377275) (lf 909817289648668680) (lf 15772377275) (lf 15772377275))) (node (node (lf 12684861589) (lf 7822131139562495524888) (lf 7748542346939895201862) (lf 12684861589)) (node (lf 1564849) (lf 8043600163634562908200) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 141296774594574) (lf 6376054815) (lf 6376054815)) (node (lf 3227927) (lf 738668408778031118) (lf 3227927) (lf 3227927))) (node (node (lf 127005875364007) (lf 7600977376260437671960) (lf 127005875364007) (lf 127005875364007)) (node (lf 181425459003467) (lf 9371927868729675431980) (lf 181425459003467) (lf 181425459003467)) (node (lf 1621357445551554600) (lf 141298250580004) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1106053) (lf 3375433) (lf 891794094777991188) (lf 1106053)) (node (lf 1035927981531652230) (lf 8855364980474223640600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439435) (lf 9372062976718496792620) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388489) (lf 1157536165915082788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863553039) (lf 3441021) (lf 1062931983351250966) (lf 43433863553039)) (node (lf 3288702993) (lf 9297996768450533867548) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 9298077849736501100602) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1062964968028782625) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834823) (lf 7600770206279531741200) (lf 8707755005684329529380) (lf 100615582834823)) (node (lf 1531963) (lf 7896044219945569435678) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 9298276037806919712880) (lf 14564384969) (lf 14564384969)) (node (lf 139653681987770) (lf 90167872618504) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 8560235114981610897478) (lf 34636696870935)) (node (lf 1548449) (lf 7822257249148155150376) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 1157515274120101908) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 8707601871202370748430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 6125012669280108625942) (lf 11074183301)) (node (lf 128105521160359) (lf 6420178592157042720796) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323595) (lf 7600977388355065577518) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 909818394999078950) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 900827138058944536) (lf 8707610884998695272474) (lf 7600770206283894702214)) (node (lf 1523892) (lf 9371909845535072895004) (lf 1523892) (lf 1523892)) (node (lf 1744981) (lf 7896161336625625464904) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 666610811518697480) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48929945346057) (lf 7379508356586416799760) (lf 891803990382641190) (lf 48929945346057)) (node (lf 4094074909) (lf 7896134291938117009438) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955625000986) (lf 90170758299656) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105473) (lf 945864778902454280) (lf 2105473) (lf 2105473))) (node (node (lf 8191075032088930599054) (lf 6420241640352802766872) (lf 1071967769908330570) (lf 8191075032088930599054)) (node (lf 1459212463588810756) (lf 9150512894450206359592) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 106390194915959185433296928) (lf 725164212468531222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 1071934784022282254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277828) (lf 3211625) (lf 738672810179985430) (lf 9740205143287027277828)) (node (lf 7315234853) (lf 6715371533333206204444) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 8043618184630142189620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 127554154201156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845490254913678) (lf 1144021519950659638) (lf 7748542322750639390746) (lf 936845490254913678)) (node (lf 31339772698647) (lf 7895963155152276619294) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9298122895628379537484) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555109966036) (lf 891794094777597960) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1270064576834273307) (lf 8043708236831480463376) (lf 8781596026274342125606) (lf 1270064576834273307)) (node (lf 4228341791) (lf 9298275992726942973982) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 10805493768) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 127551268519944) (lf 3285391) (lf 3285391))) (node (node (lf 1315079681447624741) (lf 6715425574329711493144) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486466157489772093634) (lf 9371729710346070769708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 1157554856673509398) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 945833994992893966) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11611021445) (lf 3457393) (lf 8707754997987748134934) (lf 11611021445)) (node (lf 97318524477583) (lf 7895990175650529263644) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 9298077847537477845046) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13503584177088541343790) (lf 1157554859894734918) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136283269) (lf 6346382602065745772560) (lf 7305658340891777351716) (lf 117110136283269)) (node (lf 3825639465) (lf 8855220868584682405918) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 9372081009808703979598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259286072) (lf 84666958954504) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 111058593857604) (lf 1286173)) (node (lf 17114325167) (lf 6715425583125804515368) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 909815644944941070) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 675618017350172686) (lf 3211535) (lf 3211535))) (node (node (lf 1324087980348211239) (lf 7896044216647034552344) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874766045382) (lf 8855364991469339918380) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040911047) (lf 1157554856941944858) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7748326146669990330388) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1071938082557165588) (lf 1597575)) (node (lf 22542605918217) (lf 7896161310237346398232) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 7822239238048180518958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789159081) (lf 1157540563961659428) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014783430656015) (lf 3359103) (lf 7305649328194964455450) (lf 1216014783430656015)) (node (lf 7583703057) (lf 9150485866255372320796) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 9150566947541339553850) (lf 16174948497) (lf 16174948497)) (node (lf 9372022478413690945710) (lf 1071972168693039186) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782210711) (lf 9371657637358869921808) (lf 8560199067492894195748) (lf 118209782210711)) (node (lf 1548475) (lf 9297996769550045495326) (lf 1548475) (lf 1548475)) (node (lf 16711885013) (lf 88520216551438) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498287898684) (lf 945847186716147720) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 1044943973120802886) (lf 52231030431771)) (node (lf 2105529) (lf 7600959370658021179432) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 141297176838164) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 7305658328797149446158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 7748326147769501958166) (lf 11208417415)) (node (lf 1044936279962468516) (lf 7379409283991684235292) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906480331) (lf 9150512897748741242926) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930605) (lf 1157552658723962918) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842271574514024582) (lf 981891931620196380) (lf 909811792090791962) (lf 7600842271574514024582)) (node (lf 1387141674136010772) (lf 9371927859933582409756) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 12544200348022960848916) (lf 9150548940839411433544) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132506789224625) (lf 78069889089544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 828750302635278484) (lf 7600896307069098344464) (lf 1062940778772856870) (lf 828750302635278484)) (node (lf 8389107741) (lf 9371873817837565493278) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 17247535112) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056881) (lf 108859570569224) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 6715398552731947221016) (lf 8781713144053909782610) (lf 1318945)) (node (lf 1468220762757857351) (lf 9298122875837170237480) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 1157516373765963798) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 8560181040999756775438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1269899) (lf 3244397) (lf 8707610882799672016918) (lf 1269899)) (node (lf 12684992677) (lf 7895963154052764991516) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 9298239976024551850036) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 141303082745924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 1080973874818842696) (lf 909811795043631130) (lf 46731190542357)) (node (lf 11437260579666835849238) (lf 7379472335485979164702) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003847) (lf 9298239989218691383372) (lf 65426781003847) (lf 65426781003847)) (node (lf 138553767657652) (lf 1062930883167813640) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120407194837147) (lf 9371927853336512643088) (lf 8781713119864653971494) (lf 120407194837147)) (node (lf 8523341879) (lf 7379472340983537303592) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 725162012908371982) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 6051198666989325418510) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 6863008534118911098904) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 8043618180232095678508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 141297311465494) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 8781713106670514438158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13758603397) (lf 3375481) (lf 8560199059796312801302) (lf 13758603397)) (node (lf 131403384938639) (lf 6863008536317934354460) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 9371900852629469298742) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 141300532691014) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087250813060) (lf 7379400270195359711248) (lf 8707610890496253411364) (lf 954862087250813060)) (node (lf 8120639529) (lf 7379508364282998194206) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 9372026969911710318676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058409375531192) (lf 1044919782924828680) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164982626875818004) (lf 6420178589958019465240) (lf 115456640434244) (lf 10478164982626875818004)) (node (lf 516153) (lf 7896017203845363302440) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 1044923633766301710) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 7305604285601620901902) (lf 3408145) (lf 3408145))) (node (node (lf 100617059377319) (lf 7822320290746845429784) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045382) (lf 9298113870836938735660) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 88521021767706) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 738671707312914452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 8781541973183208931348) (lf 1409359877)) (node (lf 57727649128485) (lf 9371909843336049639448) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 7527172397661583638574) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855486620552901755048) (lf 1071946882073083940) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124972175) (lf 3539327) (lf 8707601877799440515098) (lf 113810124972175)) (node (lf 16174686383) (lf 9298077833243826683932) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 9372080998813587701818) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 1157554862176436328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870386419859607) (lf 6862963493724590800912) (lf 8707809048879858073636) (lf 963870386419859607)) (node (lf 12819325083) (lf 7822320294045380313118) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 141303082745889) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308969054) (lf 108856349327368) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 86441664369572614550798358) (lf 7600815246673852039192) (lf 8560235117180634153034) (lf 86441664369572614550798358)) (node (lf 9445588753034933305504) (lf 9150485872852442087464) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 945844442366623764) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 8707610878401625505806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 6125057705276382412822) (lf 13745036271621)) (node (lf 163831125229612) (lf 7895918118056491204636) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 91270270599206) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 44533509398537) (lf 900827138461597726) (lf 1071941381092048922) (lf 44533509398537)) (node (lf 12685058197) (lf 6346436652957855711262) (lf 12685058197) (lf 12685058197)) (node (lf 14832804051) (lf 9298239987019668127816) (lf 14832804051) (lf 14832804051)) (node (lf 974931) (lf 1044913185854963720) (lf 974931) (lf 974931))) (node (node (lf 972878685320454292) (lf 7896107262643771342864) (lf 8560181054193896308774) (lf 972878685320454292)) (node (lf 12685058221) (lf 9371909846634584522782) (lf 12685058221) (lf 12685058221)) (node (lf 14967070931) (lf 115459526115336) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 1071967769371164680) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 7600842268271616311320) (lf 1062977063327989864) (lf 270353)) (node (lf 179226167328839) (lf 9372062974519473537064) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 1157533965952270358) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 7748542316153569624078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624369291) (lf 3211631) (lf 909809593067536406) (lf 13624369291)) (node (lf 1433647) (lf 7379472334386467536924) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7822320307239519846454) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 17247944772) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 1144046259834699888) (lf 945840592062660634) (lf 10182981059645284720644)) (node (lf 12819292311) (lf 8043555122140730982430) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 82467935666184) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008776331) (lf 9372080975723843518480) (lf 1044943972181000260) (lf 102815008776331)) (node (lf 12819325111) (lf 7379481348182792060968) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 738678859104550926) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 8707529813608332689422) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 7822239225953552613400) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 891801247240732698) (lf 1908965) (lf 1908965)) (node (lf 3391797) (lf 675621312529612820) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918820095555354756) (lf 3473785) (lf 8560235088593331830806) (lf 918820095555354756)) (node (lf 1071961176731410574) (lf 9371765730346996776988) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 9372062982216054931510) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 1157552661139882058) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 945846087204765732) (lf 47830836387863)) (node (lf 12416639129) (lf 7600878300367170224158) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 9372026971011221946454) (lf 8120901719) (lf 8120901719)) (node (lf 16980467899) (lf 747687700647411720) (lf 16980467899) (lf 16980467899))) (node (node (lf 103914386186389) (lf 7379409281792660979736) (lf 1071986461069115460) (lf 103914386186389)) (node (lf 96718788214909369626001440) (lf 7379517376979811090472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 1071945231530573838) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 8781343811501069385742) (lf 3522833) (lf 3522833))) (node (node (lf 127005875314855) (lf 9150485864056349065240) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360290627659) (lf 9371909854331165917228) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66527500509225) (lf 1157516374705487908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 738671710668357652) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 4630683653) (lf 3490125) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 97318121824421) (lf 9372062965723380514840) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 8043681231726390607918) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 91270270189606) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 981891930814890000) (lf 7305658335394219212826) (lf 96217938911367)) (node (lf 16174686377) (lf 7896161312436369653788) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739748034) (lf 9298077857433082495048) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 111225898279995991730552880) (lf 1071986464491683948) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13745439023113) (lf 7600842263873569800208) (lf 8781695104366632828964) (lf 13745439023113)) (node (lf 4094124077) (lf 9298059819944828796958) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 88520618311688) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114718431) (lf 129749620391944) (lf 17114718431) (lf 17114718431))) (node (node (lf 122608365592731) (lf 8855193843688383250456) (lf 8707908148962381332554) (lf 122608365592731)) (node (lf 46734412161093) (lf 9298077839840896450600) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056861) (lf 1157554856539291668) (lf 1056861) (lf 1056861)) (node (lf 3359007) (lf 909805195021025294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 7748371183765775745046) (lf 40133852274697)) (node (lf 19998916654) (lf 9297870667660967264284) (lf 19998916654) (lf 19998916654)) (node (lf 43435743043599) (lf 9298276001523035996206) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 111061479538756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090458612408328) (lf 1080971123556745246) (lf 8560181047596826542106) (lf 10035389090458612408328)) (node (lf 1482901) (lf 7379454321087469649950) (lf 1482901) (lf 1482901)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 16980418773) (lf 675621309442588680) (lf 16980418773) (lf 16980418773))) (node (node (lf 50031738724379) (lf 8043699229632225706000) (lf 8707773021182350671910) (lf 50031738724379)) (node (lf 16980091037) (lf 9371927861033094037534) (lf 16980091037) (lf 16980091037)) (node (lf 14698569883) (lf 129753177489416) (lf 14698569883) (lf 14698569883)) (node (lf 3219847) (lf 1071972167417741320) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 8855220865286147522584) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 7600842279266732589100) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 1157540563022135318) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 909805197973864462) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11611119755) (lf 3342703) (lf 1071939182068793366) (lf 11611119755)) (node (lf 4228243471) (lf 6715398554930970476572) (lf 4228243471) (lf 4228243471)) (node (lf 131405532684431) (lf 9150485880549023481910) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 1157540566243360838) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516071190661) (lf 6862873421732043227152) (lf 8781713113267584204826) (lf 99516071190661)) (node (lf 1515577) (lf 6862972508620426952734) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 9298239990318203011150) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 1062931982679457800) (lf 8523800631) (lf 8523800631))) (node (node (lf 981871590655615114) (lf 6715317487938654404632) (lf 945866977925742660) (lf 981871590655615114)) (node (lf 12819292335) (lf 8855220874082240544808) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 88520216051726) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 7453160223793056235534) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682362613892) (lf 9297978751853001097240) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 8043699245025388494892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876133) (lf 945844442769276954) (lf 1876133) (lf 1876133)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 8707908120375079010326) (lf 918828892453732484)) (node (lf 3288719405) (lf 7822257242551085383708) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 8043681238323460374586) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452463) (lf 111061479899210) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 90167872880676) (lf 1252047977422454807)) (node (lf 16711622837) (lf 9371765731446508404766) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 9150666044325327929434) (lf 8120901705) (lf 8120901705)) (node (lf 139654890078426) (lf 945846087204503560) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 14832345237) (lf 7895918115857467949080) (lf 8560199086184591867974) (lf 14832345237)) (node (lf 1564833) (lf 8855256902879259574312) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 725162013311025172) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 7305649321597894688782) (lf 3277079) (lf 3277079))) (node (node (lf 819750800968704134) (lf 9371864807339775852568) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 181425459019851) (lf 9150666019036560490540) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361843598065704) (lf 891802896977936420) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227975) (lf 7748380189865518874644) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1138821) (lf 3424585) (lf 909808493555908628) (lf 1138821)) (node (lf 1384489) (lf 9150512885654113337368) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456770) (lf 9372080991117006307372) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 128108474212521) (lf 945846087204503585) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863667727) (lf 3473789) (lf 1071939182606008342) (lf 43433863667727)) (node (lf 7583703085) (lf 9371783744745506291740) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 8043735281518988918842) (lf 16174948557) (lf 16174948557)) (node (lf 8855513644349823500462) (lf 1062964969438281810) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118207768879239) (lf 7895918111459421437968) (lf 8781541981979301953572) (lf 118207768879239)) (node (lf 4094124059) (lf 8043618172535514284062) (lf 4094124059) (lf 4094124059)) (node (lf 16711885015) (lf 9372063014101892137072) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 91264028819464) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 9371657641756916432920) (lf 8707809067571555745862) (lf 52228882915351)) (node (lf 2105533) (lf 7896044225443127574568) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 747686058761961492) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 8781388847497343172622) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 693636810550755350) (lf 10134610055)) (node (lf 828759099802173604) (lf 6641539521041959993372) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432139) (lf 9298077843139431333934) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 1157536166049300518) (lf 1925323) (lf 1925323))) (node (node (lf 7600842263877932630150) (lf 878288799225069596) (lf 8781397861293667696666) (lf 7600842263877932630150)) (node (lf 1523894) (lf 8855419025868775440412) (lf 1523894) (lf 1523894)) (node (lf 46734814781461) (lf 9150539933640156676168) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 693632409685573640) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252200188107210772) (lf 7896026197850478526480) (lf 909818389160558630) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 8043708244528061857822) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955624935450) (lf 91270269943816) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1056895) (lf 1044943972181000200) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104918) (lf 7379472332187444281368) (lf 8707908153360427843666) (lf 8191210140627843104918)) (node (lf 1459212463857246212) (lf 7896161319033439420456) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827037) (lf 1157509776696098838) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 78073244975118) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300036) (lf 3309929) (lf 747680006079299606) (lf 9740205152083120300036)) (node (lf 11068532865974057410596) (lf 6862945485923151052828) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300615) (lf 7822320306140008218676) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127393965) (lf 127552006717508) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 963877535123947578) (lf 8560199061995336056858) (lf 1220629)) (node (lf 34638307581975) (lf 8043537107742221467678) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 8855419052257054507084) (lf 65426915254295) (lf 65426915254295)) (node (lf 138555109966004) (lf 909808493555515400) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1270064576834289691) (lf 8855364976076177129488) (lf 8707908129171172032550) (lf 1270064576834289691)) (node (lf 8523341883) (lf 9372062969021915398174) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 17247944712) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 1071986461069115400) (lf 3293443) (lf 3293443))) (node (node (lf 1315075283132653572) (lf 7379508360984463310872) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7896134315035445444742) (lf 7896026213243641315372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925349) (lf 1071945232067444758) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 8707908115977032499214) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13758505093) (lf 3482023) (lf 8781541974282720559126) (lf 13758505093)) (node (lf 131403519221927) (lf 8043564128240474112028) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 9371864823832450269238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740299874350) (lf 1071965573770756166) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 810733705035423876) (lf 6420169578360718196752) (lf 7453232293481722200100) (lf 810733705035423876)) (node (lf 3825639449) (lf 9150368773764572102686) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176150) (lf 9298122900026426048596) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955258445145505848) (lf 891797393312530440) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025429) (lf 8043483061248158040088) (lf 1044950569250865220) (lf 33537051025429)) (node (lf 17114325151) (lf 7379508369780556333096) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1157536164438687758) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 6051225688587089690638) (lf 3244303) (lf 3244303))) (node (node (lf 161631296618535) (lf 8043618169236979400728) (lf 161631296618535) (lf 161631296618535)) (node (lf 118761216090310) (lf 9298086849239174463532) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040911015) (lf 1071945232335880218) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 8707556838504631844884) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 81371779858452) (lf 1597579)) (node (lf 57727112241189) (lf 8043744270026546003992) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 8855256906177794457646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835670185) (lf 1044925284308811812) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430770703) (lf 3383707) (lf 7453223280784909303834) (lf 1216014783430770703)) (node (lf 11879702701) (lf 9371846795140289593372) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1157555960211685458) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 7379454313390888255504) (lf 8781559996377811468324) (lf 118209782145159)) (node (lf 12685107355) (lf 9371783745845017919518) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 88520619204628) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498287898684) (lf 1044926379994693640) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 34636696838159) (lf 6862945483724127797272) (lf 8781713137456840015942) (lf 34636696838159)) (node (lf 1450145) (lf 7822320299542938452008) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 891801246838079508) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 7453232281387094294542) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 8707556839604143472662) (lf 13355901063)) (node (lf 1044936280432255142) (lf 7526983236581629083676) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15906513101) (lf 9298086850338686091310) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 1157554857747251238) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 878294296917508126) (lf 945840589646626842) (lf 1187857)) (node (lf 11363464596172608667668) (lf 9372026939125384740892) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429617172) (lf 9298122893429356281928) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445818464107209818288) (lf 891790796242665480) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972865490711134356) (lf 8043618164838932889616) (lf 1071947978161815590) (lf 972865490711134356)) (node (lf 12685107381) (lf 7896161313535881281566) (lf 12685107381) (lf 12685107381)) (node (lf 14832853195) (lf 108862456250376) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 945866977925742600) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 6862972505321892069400) (lf 1062964968700084306) (lf 270367)) (node (lf 1468220762757857351) (lf 9298239969427482083368) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 88520752922646) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 8707754993589701623822) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1663115) (lf 3309933) (lf 8781397859094644441110) (lf 1663115)) (node (lf 15906218149) (lf 8043537106642709839900) (lf 15906218149) (lf 15906218149)) (node (lf 122609439695047) (lf 9372026952319524274228) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368015970476) (lf 130852689133636) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 1117004870861127756) (lf 8560235090792355086362) (lf 46732801155093)) (node (lf 12416639143) (lf 7527046288075924013086) (lf 12416639143) (lf 12416639143)) (node (lf 47834326425623) (lf 9372026965513663807564) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 1071938082556772360) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558603) (lf 9372026932528314974224) (lf 1062940779444273190) (lf 102814874558603)) (node (lf 4228243487) (lf 7895981175048344272936) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1157507577135939598) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 6124985643284297842702) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 7379517368183718068248) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 738678859909857306) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 1062927585304739854) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13758734469) (lf 3408249) (lf 8707773012386257649686) (lf 13758734469)) (node (lf 855780697969049742) (lf 7379517370382741323804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 9371909859828724056118) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 945866983227408458) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087519248516) (lf 7526974222785304559632) (lf 747687706016137252) (lf 954862087519248516)) (node (lf 8120639513) (lf 8043591150937750011934) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 17114833131) (lf 1062934181702746120) (lf 17114833131) (lf 17114833131))) (node (node (lf 10478164998020239958042) (lf 6641539518842936737816) (lf 1062977062656868420) (lf 10478164998020239958042)) (node (lf 516145) (lf 8043591156435308150824) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 1157552657113350158) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 7453178238191565750286) (lf 3440913) (lf 3440913))) (node (node (lf 96218610196615) (lf 7896107267041817853976) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557846040777) (lf 8855401020266358947884) (lf 127557846040777) (lf 127557846040777)) (node (lf 66528037642313) (lf 84671053348890) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 7305649324896429572116) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 2483101701) (lf 3375437) (lf 909808496508747796) (lf 2483101701)) (node (lf 57728185999397) (lf 9150666008041444212760) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688581) (lf 7600959373956556062766) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150634525732254580904) (lf 1157555957124677668) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198713999) (lf 878288798419763216) (lf 8781388854094412939290) (lf 113811198713999)) (node (lf 11879686313) (lf 9371864809538799108124) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 7600977402648716738632) (lf 6107619411) (lf 6107619411)) (node (lf 62129722695761) (lf 1071984265468428392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386017198214) (lf 7895981161854204739600) (lf 8781596025174830497828) (lf 963870386017198214)) (node (lf 1532059) (lf 7896107270340352737310) (lf 1532059) (lf 1532059)) (node (lf 1794139) (lf 17247944737) (lf 1794139) (lf 1794139)) (node (lf 14093889002893308837950) (lf 111055641018376) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664369572614550798350) (lf 7822176175558769311768) (lf 8707809069770579001418) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 1157540562887917588) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 8781397854696597929998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 738672806824542230) (lf 22541129293829)) (node (lf 163831125229612) (lf 8043492070646436053020) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535523139655) (lf 9150666020136072118318) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329504812) (lf 141298385207334) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10035244966473436872712) (lf 918841536971112478) (lf 84670314741786) (lf 10035244966473436872712)) (node (lf 1548469) (lf 6641584558137745408030) (lf 1548469) (lf 1548469)) (node (lf 14295916693) (lf 9372026963314640552008) (lf 14295916693) (lf 14295916693)) (node (lf 16980582613) (lf 1062927584632881160) (lf 16980582613) (lf 16980582613))) (node (node (lf 1269787) (lf 8043681215233716191248) (lf 8707755006783841157158) (lf 1269787)) (node (lf 12685058205) (lf 8855419026968287068190) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 115457378631688) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 111058593857544) (lf 3162371) (lf 3162371))) (node (node (lf 1319071) (lf 7822203197156533583896) (lf 1071984262582747240) (lf 1319071)) (node (lf 118211393167559) (lf 9372080988917983051816) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 909815645481811990) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 8560199055398266290190) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10537279627) (lf 3244399) (lf 945838390623371286) (lf 10537279627)) (node (lf 4228243495) (lf 7527046286976412385308) (lf 4228243495) (lf 4228243495)) (node (lf 131405532717199) (lf 7896107283534492270646) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 909835987185123398) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182981059645553156100) (lf 1144052856904466556) (lf 8707908122574102265882) (lf 10182981059645553156100)) (node (lf 12282290327) (lf 9150359766565317345310) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748167) (lf 7896161339924160348238) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 909809593067159560) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 1062958370958917700) (lf 120409073901723)) (node (lf 12819325103) (lf 7600842277067709333544) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1157515273717448718) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567))) (node (node (lf 810742502202318980) (lf 7896026202248525037592) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 9371846803936382615596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 909815645750247450) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 7748308132271480815636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918828891648376964) (lf 3506553) (lf 8707809041183276679190) (lf 918828891648376964)) (node (lf 8781505959783715618958) (lf 7379535384781250838556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 9372080996614564446262) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 1157554860163170378) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 8855139796094808195088) (lf 1044925280483311652) (lf 47832447000599)) (node (lf 16711622839) (lf 7896026205547059920926) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 9298276023513268551766) (lf 5973385289) (lf 5973385289)) (node (lf 16980336827) (lf 90164517175304) (lf 16980336827) (lf 16980336827))) (node (node (lf 12684861595) (lf 7526983234382605828120) (lf 129750291808324) (lf 12684861595)) (node (lf 1564861) (lf 7822239234749645635624) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1157555955648282638) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 693632415859687438) (lf 3277077) (lf 3277077))) (node (node (lf 127004935774343) (lf 9298059816646293913624) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486237360290627659) (lf 8855419034664868462636) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 90170758561828) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342661) (lf 747678906567671828) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 4630814725) (lf 3359055) (lf 1044916485330108436) (lf 4630814725)) (node (lf 101716168335525) (lf 9372080980121890029592) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 8855337970971087274030) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941739) (lf 141298384797734) (lf 1941739) (lf 1941739))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 7453232287984164061210) (lf 113810124955783)) (node (lf 16174686353) (lf 8043735265026314502172) (lf 16174686353) (lf 16174686353)) (node (lf 117661972979906) (lf 8855365006862502707272) (lf 117661972979906) (lf 117661972979906)) (node (lf 111225898279994892218925104) (lf 1157555961956515948) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759301653) (lf 7895990169053459496976) (lf 1044925281423130660) (lf 31337759301653)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 88520752545800) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114718399) (lf 130849266237448) (lf 17114718399) (lf 17114718399))) (node (node (lf 105014031999119) (lf 9150341748868272947224) (lf 1044946172144058442) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 9371864816135868874792) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 1071945231933227028) (lf 729169) (lf 729169)) (node (lf 3408159) (lf 945833992576860174) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 8560027923010472411158) (lf 40134926016521)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 9372062977818008420398) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823917) (lf 141300800766020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456911) (lf 963877534184423468) (lf 8707755000186771390490) (lf 11879456911)) (node (lf 103915996881045) (lf 7527028273677414498334) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 8855365009061525962828) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980418741) (lf 738671705165299720) (lf 16980418741) (lf 16980418741))) (node (node (lf 50031738740763) (lf 9298077826646756917264) (lf 8781559997477323096102) (lf 50031738740763)) (node (lf 1564735) (lf 9150666011339979096094) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 141303082745864) (lf 14698504347) (lf 14698504347)) (node (lf 3227907) (lf 115456640434184) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 9150368770466037219352) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 8855220876281263800364) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105553) (lf 1044923634303172630) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 8560235084195285319694) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13758603403) (lf 3375473) (lf 82471291486230) (lf 13758603403)) (node (lf 7449468943) (lf 6862972507520915324956) (lf 7449468943) (lf 7449468943)) (node (lf 131406606491791) (lf 9298059833138968330294) (lf 131406606491791) (lf 131406606491791)) (node (lf 1648386740367253582) (lf 1044943976006484038) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 1062934182374506522) (lf 117108257235077)) (node (lf 3825655861) (lf 7379481342685233922078) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 9372026966613175435342) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 82471291109384) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983952629915) (lf 6862891440528599253016) (lf 1044946171204288580) (lf 981886983952629915)) (node (lf 12819292319) (lf 9150368779262130241576) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 141296774184974) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 7748308128972945932302) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682631049348) (lf 9371765728147973521432) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 8855355984270085161004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 945840592800858138) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 693635711039127572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171471) (lf 3375485) (lf 8781695096670051434518) (lf 1171471)) (node (lf 3288719401) (lf 8043618171436002656284) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 9150485882748046737466) (lf 14027448525) (lf 14027448525)) (node (lf 131407143362735) (lf 141300801126474) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1252047979033067543) (lf 6420178585559972954128) (lf 7453376408669798318116) (lf 1252047979033067543)) (node (lf 12416524441) (lf 7379535385880762466334) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 9298239996915272777818) (lf 5973286937) (lf 5973286937)) (node (lf 139654890078394) (lf 1044925280483049480) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 8117414157133615939732) (lf 8043492068447412797464) (lf 8707773038774536716358) (lf 8117414157133615939732)) (node (lf 2105535) (lf 9150404808059149271080) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 725164212334313492) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 7453223274187839537166) (lf 3326231) (lf 3326231))) (node (node (lf 1035927981531660455) (lf 7822347312344609701912) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 9298239971626505338924) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 1157533966891794468) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260743) (lf 8560036929110215540756) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1597573) (lf 3490121) (lf 945837291111743508) (lf 1597573)) (node (lf 26940786663461) (lf 9298086838244058185752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 7379508373079091216430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803273) (lf 945846092506480676) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1215997190170869775) (lf 3506557) (lf 6125057707475405668378) (lf 1215997190170869775)) (node (lf 3288670225) (lf 7896107269240841109532) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 9371909862027747311674) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762365821102) (lf 1157554860700041298) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782161559) (lf 8043492064049366286352) (lf 891802894092255268) (lf 118209782161559)) (node (lf 1414164371881811994) (lf 8855274911780210950174) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384921) (lf 9372081028500401651824) (lf 14564384921) (lf 14564384921)) (node (lf 1711438235534458972) (lf 891803990382395400) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 34636696870927) (lf 6420223625954293252120) (lf 8781596043866528170054) (lf 34636696870927)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 1157516373631746068) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 738668412133474318) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7305604289999667413014) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 6715326497336932417564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629963) (lf 8043708253324154880046) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 945847192018108454) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174410) (lf 878294296783290396) (lf 747682208457998362) (lf 7600842271574581174410)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 8043744296414825070664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 738668406630367240) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252200188107210760) (lf 9371765723749927010320) (lf 945847186716393510) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 8855364983772758523934) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 141298384551944) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 1062958370958917640) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104910) (lf 7895981166252251250712) (lf 8781695129655400267858) (lf 8191210140627843104910)) (node (lf 1630279) (lf 8855401018067335692328) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 738678859641421846) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 7453376396575170412558) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170948) (lf 3342697) (lf 7305658333195195957270) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 7379454319987958022172) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 7896107282434980642868) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 141302814277700) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15944596496389) (lf 981891933633462330) (lf 8707773014585280905242) (lf 15944596496389)) (node (lf 65425170161687) (lf 9150341752166807830558) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641470535) (lf 9298140910026889052236) (lf 52232641470535) (lf 52232641470535)) (node (lf 138555109834932) (lf 945837291111350280) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 87421711769739) (lf 8043744265628499492880) (lf 8781695105466144456742) (lf 87421711769739)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 725160913396727822) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 129750291808264) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681179164676) (lf 7600869289869380583448) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8486430125394151096454) (lf 9371765739143089799212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1157555956185153558) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 8781695092272004923406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13758734481) (lf 3506545) (lf 891795197510860822) (lf 13758734481)) (node (lf 131403519221903) (lf 6862999529118679597084) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 9371873831031705026614) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090799) (lf 1157555959406379078) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848893111279748) (lf 6641530507245635469328) (lf 7748380198661611896868) (lf 954848893111279748)) (node (lf 8120639541) (lf 9371729702649489375262) (lf 8120639541) (lf 8120639541)) (node (lf 972895731106496662) (lf 9371909876321398472788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872528070709319761976) (lf 909811792090447880) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 51129237069845) (lf 6198817661073102192664) (lf 1062964968028782660) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 7600869298665473605672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 945844441963970574) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 6125012664882062114830) (lf 3293455) (lf 3293455))) (node (node (lf 161631833489447) (lf 7527172385566955733016) (lf 161631833489447) (lf 161631833489447)) (node (lf 127557309112518) (lf 9371873825534146887724) (lf 127557309112518) (lf 127557309112518)) (node (lf 15503777959) (lf 1157555956453589018) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 693635714394570772) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 106661890015364) (lf 3260747) (lf 7748524305053594992660) (lf 106661890015364)) (node (lf 57727112241161) (lf 9150548914451132366872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 1157552658589745188) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387271) (lf 3441023) (lf 7748371185964799000602) (lf 96216999387271)) (node (lf 11879702697) (lf 8043699236229295472668) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 9371927876426256826426) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 115459526410322) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003801809030) (lf 7895963147455695224848) (lf 909817292601770020) (lf 819742003801809030)) (node (lf 12819325083) (lf 7527172388865490616350) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 88521021857818) (lf 16711885001) (lf 16711885001)) (node (lf 2072813) (lf 1062940778772611080) (lf 2072813) (lf 2072813))) (node (node (lf 52228882882575) (lf 7379454317788934766616) (lf 1062958371630317638) (lf 52228882882575)) (node (lf 2105521) (lf 7896107275837910876200) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 909815645347594260) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 7748380186566983991310) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 8781343815899115896854) (lf 13356032135)) (node (lf 1044936280432255140) (lf 7600770212876601507868) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15906611405) (lf 7896161322331974303790) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 1071947981584711718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 878297595452440606) (lf 1044919782925172762) (lf 26939175854089)) (node (lf 12416622757) (lf 9372062967922403770396) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 9371909869724328706120) (lf 14564368595) (lf 14564368595)) (node (lf 9445818464106941382832) (lf 909805195020582920) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161576596) (lf 7600959357463881646096) (lf 91267384508454) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 14832853147) (lf 141300532297736) (lf 14832853147) (lf 14832853147)) (node (lf 2105597) (lf 1044946171204288520) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 7379481339386699038744) (lf 1071972167954841682) (lf 270365)) (node (lf 179225630408775) (lf 9372026945722454507560) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 141297311055894) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 8781541969884674048014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10403045515) (lf 3342701) (lf 747680009434742806) (lf 10403045515)) (node (lf 15906349229) (lf 9150341751067296202780) (lf 15906349229) (lf 15906349229)) (node (lf 131405532717255) (lf 9372080995515052818484) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298226494919463764140) (lf 141303216980036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 8707809043382299934746) (lf 46732801187861)) (node (lf 12416639127) (lf 7600833264370896437278) (lf 12416639127) (lf 12416639127)) (node (lf 65426781003799) (lf 9298276018015710412876) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147479) (lf 81371779465224) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603019) (lf 9298275985030361579536) (lf 909835981346619460) (lf 120407060603019)) (node (lf 8523341871) (lf 8855211866882985787432) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 725164211931660302) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 666610814739972110) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 7527091320773662916632) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 8855337969871575646252) (lf 44535120453701) (lf 44535120453701)) (node (lf 128658297356482) (lf 747686059164614682) (lf 128658297356482) (lf 128658297356482)) (node (lf 3359023) (lf 1071934784559497230) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13758734493) (lf 3424633) (lf 8781559988681230073878) (lf 13758734493)) (node (lf 1071961176731410598) (lf 7896026204447548293148) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 9150666024534118629430) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 1157540566511796298) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 891802890871013412) (lf 1237015)) (node (lf 12416639157) (lf 8855247890182446678046) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 9150666042126304673878) (lf 5973401685) (lf 5973401685)) (node (lf 17114833115) (lf 1071941381091704840) (lf 17114833115) (lf 17114833115))) (node (node (lf 10478164998020239958036) (lf 6715326495137909162008) (lf 1071984262045827140) (lf 10478164998020239958036)) (node (lf 499769) (lf 9150395800859894513704) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 1062938032275816462) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 7748326143371455447054) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 8043681219631762702360) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 9150548925446248644652) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 141297579900954) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 7748371182666264117268) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 4630585349) (lf 3391821) (lf 8707809040083765051412) (lf 4630585349)) (node (lf 57727112224777) (lf 9372026936926361485336) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 7822320302841473335342) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 90170758971428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955787) (lf 900827137522073616) (lf 738675009203240986) (lf 113810124955787)) (node (lf 16174686381) (lf 7896134290838605381660) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 8855355999663247949896) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 62129722695729) (lf 1157555961688080488) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870386419851398) (lf 8043555114444149587984) (lf 945846089620799524) (lf 963870386419851398)) (node (lf 1548349) (lf 8043681222930297585694) (lf 1548349) (lf 1548349)) (node (lf 51133398278219) (lf 88520215609352) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889002892771967038) (lf 115454224400392) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 86441664369572614550765582) (lf 7895963151853741735960) (lf 8781596046065551425610) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 9371846801737359360040) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 1044923634168954900) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 747675611388231694) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 7305649325995941199894) (lf 40133315338245)) (node (lf 19998818348) (lf 8855148809891132719132) (lf 19998818348) (lf 19998818348)) (node (lf 52232104534087) (lf 9298239972726016966702) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441399271468) (lf 108862456250436) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10035389090458612408334) (lf 927848736225869854) (lf 7453376403172240179226) (lf 10035389090458612408334)) (node (lf 12148056213) (lf 6715371534432717832222) (lf 12148056213) (lf 12148056213)) (node (lf 14832803989) (lf 9298276015816687157320) (lf 14832803989) (lf 14832803989)) (node (lf 16980582581) (lf 1071934784021839880) (lf 16980582581) (lf 16980582581))) (node (node (lf 32437673631771) (lf 9150485859658302554128) (lf 8781541983078813581350) (lf 32437673631771)) (node (lf 16980091061) (lf 9150566932148176764958) (lf 16980091061) (lf 16980091061)) (node (lf 14698569931) (lf 127554154201096) (lf 14698569931) (lf 14698569931)) (node (lf 3187075) (lf 1044950569250865160) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 7895990173451506008088) (lf 1071986461606002796) (lf 1319069)) (node (lf 127007486189767) (lf 6715398563727063498796) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 1157536164975558678) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 8707773007988211138574) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11611021451) (lf 3285391) (lf 1044917583901917206) (lf 11611021451)) (node (lf 3154436111) (lf 7895981168451274506268) (lf 3154436111) (lf 3154436111)) (node (lf 131406606491847) (lf 8043681236124437119030) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574767) (lf 1157536168196784198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 5829855753602429288464) (lf 8781695098869074690074) (lf 99516339658901)) (node (lf 105015642742935) (lf 9371720695450234617886) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 9150548944137946316878) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 945838390622994440) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073868939) (lf 6198808653873847435288) (lf 1071965570347876420) (lf 120409073868939)) (node (lf 12819325087) (lf 7822203205952626606120) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 747686058359308302) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 6124994650483552600078) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682631073957) (lf 8043600154838469885976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 7600977387255553949740) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 1157536165243994138) (lf 1941733) (lf 1941733)) (node (lf 3359031) (lf 8559964871516177481748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828892453732490) (lf 3539321) (lf 8781596017478249103382) (lf 918828892453732490)) (node (lf 1071961176664227982) (lf 7527109337371195686940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 7822320309438543102010) (lf 7583965257) (lf 7583965257)) (node (lf 131407411798191) (lf 1071967772794011722) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47832447049751) (lf 9150287701274697891856) (lf 1062939679261229092) (lf 47832447049751)) (node (lf 12416622761) (lf 8043600158137004769310) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 9372062999808240975958) (lf 8120901717) (lf 8120901717)) (node (lf 17114554555) (lf 891802890870751240) (lf 17114554555) (lf 17114554555))) (node (node (lf 14832345243) (lf 7600770210677578252312) (lf 130849803452484) (lf 14832345243)) (node (lf 1564857) (lf 7896026211044618059816) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 88520216461326) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 6125057700878335901710) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360903) (lf 9371846792941266337816) (lf 100617059360903) (lf 100617059360903)) (node (lf 181424653697099) (lf 9298140892434703007788) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361844068098088) (lf 90168611078180) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162439) (lf 7305658332095684329492) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1220741) (lf 3277139) (lf 1062930883839623188) (lf 1220741)) (node (lf 128104447402149) (lf 6198817663272125448220) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052440094493458500) (lf 9150485876150976970798) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 891803996489564198) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198697607) (lf 878294296514854936) (lf 7748380193164053757978) (lf 113811198697607)) (node (lf 12550856885) (lf 8043744272225569259548) (lf 12550856885) (lf 12550856885)) (node (lf 119860996235458) (lf 9150512912042392404040) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507192107241) (lf 141303082827884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346069) (lf 8043564121643404345360) (lf 1062939679932645412) (lf 48929945346069)) (node (lf 8389107771) (lf 8855355976573503766558) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625001034) (lf 141297310679048) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17114587327) (lf 7919403016) (lf 17114587327) (lf 17114587327))) (node (node (lf 122606218043535) (lf 9297915701458217795608) (lf 8781713139655863271498) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 7896134297435675148328) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1056857) (lf 1157555956050935828) (lf 1056857) (lf 1056857)) (node (lf 3490079) (lf 1044913185855406094) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 8707601875600417259542) (lf 40134926082057)) (node (lf 3288703013) (lf 6420223628153316507676) (lf 3288703013) (lf 3288703013)) (node (lf 61028197523471) (lf 9372080992216517935150) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 115459526115396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14026940559) (lf 900827139535339566) (lf 8781541976481743814682) (lf 14026940559)) (node (lf 12148056213) (lf 7600815249972386922526) (lf 12148056213) (lf 12148056213)) (node (lf 48934106587159) (lf 9298086866831360507980) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980287669) (lf 747678904554258440) (lf 16980287669) (lf 16980287669))) (node (node (lf 1270046982769180699) (lf 9371864802941729341456) (lf 909818392113397798) (lf 1270046982769180699)) (node (lf 4228341815) (lf 9298239963929923944478) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 130852689133576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 1062977062656868360) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 9297942723055982067736) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 9150368781461153497132) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 1157552657650221078) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 8707809036785230168078) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13758734475) (lf 3408241) (lf 7453376400973216923670) (lf 13758734475)) (node (lf 61026049777679) (lf 7379481341585722294300) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 9371846809433940754486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740367253550) (lf 1157552660871446598) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136316053) (lf 7895891089861657165840) (lf 1071941381629263898) (lf 117110136316053)) (node (lf 3825655833) (lf 7600842271570151194654) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 9298276019115222040654) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 738675003700232200) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983818403978) (lf 7379400274593406222360) (lf 1062960569982206020) (lf 981886983818403978)) (node (lf 17114325175) (lf 9297942731852075089960) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 891801246435426318) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 8559964868217642598414) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 7379535382582227583000) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 9150503889449974857772) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1044923634571608090) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 1044917584841736214) (lf 25840603766799)) (node (lf 3288719377) (lf 8855274910680699322396) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 1044950573076250706) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047979033116695) (lf 6862900443329807499280) (lf 7748524313849688014884) (lf 1252047979033116695)) (node (lf 16711622825) (lf 7600896314765679738910) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 9372026973210245202010) (lf 8120901657) (lf 8120901657)) (node (lf 139654889947322) (lf 1062939679260966920) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 8781560015069509140550) (lf 1302559)) (node (lf 1548473) (lf 9371765736944066543656) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 1157509776561881108) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 7748371179367729233934) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583082487942) (lf 7896134288639582126104) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206509478091) (lf 9372026947921477763116) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404873) (lf 909817295487451172) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 8707610881700160389140) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e492d823d004208b40ec525b8e661cbc11c83fb047a380c32482431ce949663fd83af07a649643e1874710220fec71e52598e661cbc11c823d23b2192472582431bf1495e399872f1ce6495c11c823d0c923a4c12191d91c1d495e399872f0f861d1c40883f9081e191c7499255882e391a8f3c7330e62479a3a5c74b0f89494e5a486210e5e1cb437d8537246149363a587f4a4972d24310872f0e5a1bf42f185dd1cbe170c18186fb0a2a492c92652518f86493e00087458e8e1d12926c23b0f7a1cec3d681e5041a47646fe524b8bc6170c399872f0e5a094c12b86871ac210cc22a8e5707f620443a387c3047208f48ec86491bfa090c731524987f6491e908823aa48b48141d752438e961ed2920c7b5076648fe3a58800a47b21ec3b1523b841e351291cc7330e62183c30883cd040a0ebc0f292378ffe20c43d9523587ae3512917c7330e6217c42f98c6ea3cf17c42f98cee976f21a44064b498e5e1cb45db8b490df52ee600e81c896932edc397872d169248bc37e83031772393c2eb8e9d0ba6176c74b8e1523ce08341219233803a46f63df81c50e7e1e925e0c74b0f512ee65dc85d703be46f41be838f04de1ccc1c58e870ba6176c74082271c161a3c1068b5a977316cc2d5853f0ba6175c2ed86b3070a0e3c12881df06fa09bc74f87330e5a48cc707824304b22f0c5e08bbd0caa2ee41fe8bbaa4670e2c1c781df044e1a3c919820d1c3148ce399872f0e5a2d6c5d68baf169e196c3178ba107fa2e62917d22f0b6616ac5a4853f072e2edc2e752318b8648b6398872f0b7216cc916522f8e5e170c2d98b490e6216e4916c6c30d8a0aec25c522b839248a690d87baa3d300048f481c8a44f096411b522584be07a25a4cbb70e5e1cb429b8b490df9488e75084391cd548861e983aea43f008c076521d8b861ccc39885bd0b72177c1f28618a43721e43d052198e621cbc25a86c2a41b0fe48f0c001101a2d7e434873c96930c0c28a81df0e661cbc1c7838506fa09bc5af85c3169239e490686471d3a4784909d1d904a147d602480a4a3c347d411c87c30e8e20448f051f58b660e441c282431c2a00840ee81d9056e08140be8079009235d412b91f5241f47140f2520d9cf2170c399872f081e0fe440887470f8608e411e86491d3a47648f34b4996be170c18185150e661cbc5a486470c920c0c1be81df071e09bc907873f0f4a1ebc3fd8515081e46fc3e1874710220fe411e85c30e621cbc90685df0d8a47641538e032426070a906ce7d04b2170c0ef87330e621cb472b85e9241a07941028619079a0ec436b86df1879485e00e81c4a41f1efc8df4b498b8647645a451f38092483a8ecc7310e5e0ae43624d9f981a0fea5a4c5c303be0df41c7826f04b247648df87c30e8e204412c8385071e09440ef837d04de0fe41fd84391782398c2ef8e11169208347494bc18e661cbc8f98bc096bf0c0c1cc85cf1b3e174c5af5215a4020e82908c7c3181b20c44084b5f8bae077c1be838f04de14545af85db237e1f0c3a388112426303490852139c0608347394c0d84b20e641fc83fb082e3032908cdf9041a391a5afc5d70bb62d260ef837d071e09bc399872f0e5a0e2c1c28251044e09648df8b5b16be2d845a487c30caa18ac3a38e7510220fea907c029001d483612c91caa3ff1cec3d681e29b3f0e642e785d71cf20c0c28a8e9d1b3e47868ff83f89b3f20443a387c30bb6479a5dbc72f0e5a18743128bb70dfe47842d985ab0a7e14540ef837d071e09bc2e685c91b3e3a7412c8c0d07f6202c8fbc73b0f5a303e8fb82a4981b077c399872d07160df4219843d087235c4731802907963a7c26f8dc305b20b246068655181d482e21c920987f6481e1d99205a3aa202a901c3f9074a480640491f990f21fb26cfd1e10b6616ac29f851503be0df41c7826f0b8a1cc439791f923fe0fe440487370fda1b0c25a84a31b3e393c00d83a4a3ff105c72751f98a2a47e415251fd847a08da8fdc4990d85025e2de85b90b560e441c5802d09be12741e58115022e119404b800f01ba04ca8fcc25923ea1cec3d691f7858207a28fac7bd101608dc1fc91f38e661cbc316862f186d47860ef837d071e09bc2e28e7904b2476673a87330e621cbc2de85b3071e0e1436284310572380c128824317722f065e0862917792ede0ef837d071e09bc312861d0b8a1cc43978385060647648f08e791cfa39d48df87bb0e6e1e8436282a705720aec7018251176d47c616481e6a3cb009400751e18b8a0c0c39891d90e5e1b1415c82bb23c21cfc3df91e723c947be10591ed838e47ae00091e98f4221e439a51e7a37e08e41218e14a3cb46fc74e51e1870a0e3c128873d23c238446cd80190001478e024800ea3c31e942e2872f0e621b1415386c323c638648f08da0a3c71fc43d281df06fa0e3c13791e3176f090c0e48bb7003209646cf51e38946360c6fc801b177f105c1d24bb78e621cb45df8bc30daa2eda8f0c243003207228efc1e9238e08ea8eec7310e5e1b128edc73b0f5a07a28ecc5c50e5e1cc48ebc29f0d89475643d87f8a3a721a43df51d19bce39e428e8e8ca39f17348e6c4df094133f6316862f19f9472e8df91c983d2471e3de91c590f61eb28e1c4390765470612c8dc6a37f096411d51bd9d1a096471451bb8b7a16e48dcc3b507c5) (ReplayFast.packedGroup 6 0x20c4d647c18f2e0dcc3a987e68e8736146c383928a3f267c9508b94899306d40dc8966855f1884945424795ba4a844b5421b84360abc0b181810066091c04184c8848f00cc0568011048e0b0407c87770e761ef440591fd0a3d091e0568011054a0c0c0a2878b0e861f0440782470a3f01ec161c40f07f1091e1818e008437005c00a821b048e0134878424b85760a8a123c21b055e0b0c0b18181026a03bc0198035015a01f400b8015002201c4039823d21e237d48708397001e091c11b8083254a0b440f881a1158a0ff455f42478f7a1f0439d87430eee1e2c07c92770289086e15782c302c6060403e8013002e091c004804d0436401415b82a305420c0c94d421b81de004c00b801104a6086a123c13501de00dc0198035015a004c00b801100e2092c1239291058203e43bb873b0f0e051418182a305de0adc6c58ff51b124a5a258c50d25390abe157851d0a3e020c129813b0a2a0b0c0b18181026a03bc019807d0026005c00a80112422002400688ad1fd637d487090f304ba127c87c84b10bca080c16682d1253a0684072829f12e122b60c081630276147c04182af006602b400888ad058203e43bb873b0f7a202c94f807b081e0fda7fdc2b701c922b603e81350302058c16185150276147c04182af0a3a4844006800901de00cc01a80ad0026004415088ad056e01ec207825304ba0fdc405873b0eee03ec25d84a11ff640642f28202a42302b4008807100e63fe611e840f1b2b0fdc6c8d211047122b615282a12526072c4568d94855f147c12982c302c603bc0098017002a004494c8009009a43c410dc21b200a38ec89282b7243d086e15282a1065a0adc1578ff91b22363c10d81faa53f08f411c52998a3e04ec1618163030200cc0568017002a00440388073047a4a7c94c92a584a60a9419790f121c2097421590f904a2179414a81fca54717940fe529f82c602b40088071047a04ec0c0813501de00dc019803500fa004c00b929125330b0407c87770e761ef411c529785a20e4a948c2a505424a4c15b81cb055e2aec4b38d89253d1d8e2f285ce8a3f04ec0c080332532147c28e9297001a002409d85150586058c0c0813501de00cc056807d002a004415282a125261d8c03d840f252a08ec94887bd086610f421d873b0eee03ec25d84a121ce445487f85e507954a5615c82a08437086c94a4763806e00cc01a823d00be4a8c1f8808d0ec61cec3de8232a5472af44ba8b0f05ee4a860dc929f8a2204c26cac2af1b2a072c24f84a112ce140494ec1b90261147e09d81810a3e4a6e0199299858203e43bb873b0f7a08ea700c23d0465147e94b804d001a00242a4813b0586060401980b10366004c00b801505424a648728e0104761ef439d87630eee023407d84330ade12ec28f90fd0bce0f2a94cc2b720094a5e2a4813b0586058c0c08033016206cc0568013002e00540088071047a08cc3de873b0ec61ddc04680fb01f20b0494c8395072e0e6494b851d0876454294bd29721e14a6625d856f08661454007929b2532147421d84a1054a0a846ca90e7005e43fa6cac32f048e0adc1578d931b2a4a5294dc62508194a6694c9297854a4a5c1505299a1ca3804017851f21f94a5e1978247056e0abc6c88d8f252b0c441c95293836a0d5c0d05291811a0fdc944c76310f6202a90fd21f01ca0b34944528fa50e1fea946d1c510154a2e2f185cea4e30cac93852898a1a04c2943c8690ec94a1615282a306be49a617782d8899349a41fd830310161cec3bb80f905820a9225fc4c9097e168a941c4b5093d4a063fc873b10160fda93fc88d0fb149f631085cea4f71d9439f87af03c90f0e1ca83c2a4f3188434052778582497a93ac7250af61c62939c7250e3149c6393855506e605bc3f0926f91021e42936c72b0d3649ae1b9886310ca1f92934c1450f161d0c40783fa8a3f1334261851f0b4620b44468832a4cf176c2e75265911a207292ec7bb109321e442447cba4220fe2161c2c3006a1eb612b82c5a41e1ef411b42c3806a00cc0c0825724ba0b141618163015e06cc0568013002a004411e83270f5a05bc3c887950e9a1d443f087cb06e60914393872b00f6103c31888490e6e1eac0f252638e6e21243185261857e07723d6c181006600d412b925d058215240f287ad0e761e1c0a2925f86060a922cdc7d30faa1d343a787e10f260dcc2cd816ea4bb078407c8b498f621dee42b877a8f7f077c399872f0e5a16cc2d5838f06fa2d2431086fb0dfa0c0c3df86810d06094c1368099013e115429f8399001e00449255237a46e0eba92bc8310ffd494e8f083faa497494411d473d8e7a000291dc25704751efe9258b490bba1884397872d0dfa0c0c37d85150e66494c3df8e7d1d3248ec92b823b04a61a1c21983fb10161cec3fc9235075d495e399872d0f7a1f0c39d87470f5a20440f283fb04a610cc34347bf96921884397872d0df6494c92585dd0b861bf418185150e661cc492b87bf0d0e094c11d87bd0e761eb43fc81e903ca497492f85f10db6341292fd24b16921884397872d0dfa0c0c39987bf0d0e094c11d87bd0e761fe43d681e90dba0ec292ec6d70be60ec292dc1e5038e496690d87aa901b2d7c3c447bfa4a62d2421986210e5e1cb437d85150dfa0c0c2e185dd2496495c0ef838f0716496439f87bf101a)) (q (ReplayFast.packedGroup 6 0x144409680d9158213dc163832106322acc09f806f0f0e2af439d854b0eee4ab407d42c78e520ab43e9874d0fc221b41b982c70dc5068610d8181026a00dc0198035015e02c40d98013002e005458781a112aa259c4b981b710360dd41bc837d06ce0dc40be85630ace15a44bc897513063fac0e5896906521f321b8c36710360df41bc81810066005400b8013036602c40578035006e04d410d8b0f034225544b98967002203844bc837112d212ac4ba841f0f9b152c96a897f090e182c35886270f9912ae0c08033002a005c00981b3016202bc01a8037026a086c58781a1002225544b3881b06f20d9c1b8896901c225e44b9889d01de01f402e800f083e40644bb83b925a207d40f682470462004c00b8971027e0d643c389850e761c943bb80fb0aee12ac962c48308c2119c1ff92bf87ce182c341501986f20cf44b981b30106091c1ad836303da25bc4c2822d0bd6182c306897f13021954170926c883f005400b8013036602c40578035006600dc09a818104362c3c0d0895506ce004440d896706f20dc44b4831b12e204fc1a983590f0e25bc4c2873b0eee03ec36f841e8957160c4be8543094d107e15f90fa86e306044b9889d01de01f40e58225045e1804302805b001e00bc0f68247010625dc23f83e50b4e118423386230b9d0d9e40d8375030200cc00a8017002606cc05880af006a00dc09a821b161e06844aa81b712da0d9c0be85410aba158c2b3856912fa0dc44bc4367802a005c00981b3016202bc01a8033006e04d40c0821b161e06844b980ef103625b496c8247010625dc23f837d06f225544b3801106ce25a420f92c512fd107e305822f20321ac21b8c97513060dc43938709110622143a78751104e2064255851d083d0d9e0c080330342005400b8013036602c40578035006e04d410d8b0f257e25e44b980ef10364b64123808312ee11fc1be8955036e05ec03789750a960dc496e830325be26141b38725058203e43bb873b0f0e05042b884a712f6140c2c485c0894f13bc24785a3094e4b8641a88259102209296fc47f06fa0cf41af858f12de170495a850f0e52260296ec33d12e204fc1a983590f0e25bc4c2873b05ba1c943bb837301f61f9c277857710771d4c41d85a2a5b30d5496c897086e3152c40d833d0342005400b8013036602c40578035006600dc09a818104362c3c1b8831912e204fc1a983590f0e25bc4c2873b0eee03ec27785770dbe4b6e2d188330eae222c38a52bf90360df40c08033002a005c00981b3016202bc01a8037026a086c58781a112aa06dc4b98967113a03bc03e80110ac6142402d800f257e0c0c96c8247010625dc23f92d10b8207c42c78366a5b30cf41ad836312de261496bc72525694afe00a8017002606cc05880af006a00cc01b81350302086c58781a112e6142440d80ef12e20d54123808312ee11fc1dc83e4903706040198015002e004c0d980b1015e00d401b813504362c3c0d08955036e259c95f833525ae05f42b38569259a25d44c189690652206a96bc2bb257d4b562a5862d0f994b461dc80308f931cbc3988733130626044bf854d065213dc31584ad048a209c43887c8a59b0cd414a81cb254d4afe00a8017002606cc05880af006a00cc01b81350302086c58781a112ce2554008896d257e4b34968833925a74a5c7f552d1836e05f41c985670ad20a544ba898312d20c9440d52cd830200cc00a8017002606cc05880af006a00dc09a821b161e06844aa817925994b3e27685030a1e14244bd898112f20b9c2a692ac9037154431787cd848a10843e6883d10354b360d980af0066060410d8015002e004c0588035006e04d458781a112da4afc4aa81b712e6259c077801107260a5414d828f12d225fc123808312ee4b1696681b702f64b12966c72b064215ac2c78589130a25ec1a78657259a03e43bb873b0f0e08c409f52cd85ba1b7c965c37324e64b263ef92c7911a222a962c47f0b824b0e28480eaa5830ff429f52bf80260054391872d0e5e1cc44c2898313020c9417382ad0fa61d343f08373068a0d2c09f80f90f0e4af643d8776a5731c8c396872f0e6226144c18981069e22b619282e7255d068600a8017002606cc05880af006a00cc01b81350302086c58780ef00fa06d40d081a306ba0d841b288ad067a0dd42d2859112c205f495892b30e4a4ad458d92b9130e020c4c952bb935e020c4f452b986f20afc94c8224a56f1b5436f8a0ea56b0c6416e92aea56727040418a08a56326ac04189d0963726a404189c692c325640418960961f03bc03e81b902564a7427685a70b72143428885130a0e068c55d8b1516262c64515872901ae2bac173825b255a152c2a68b0f16360cec1c9833d00de2b2c19092af855a0dcc3e988810fc14ab639484ad104a1d3441a886d0b461344371425b852a0a3c565824706420ab43e9874d0fc2096c1b952ab802203923c4c8690f114aa627b854f095a2094413874d0e9e21b43c986e706de05ba953cdf91bea0e4a952c5e70b9d4a6e30e864ea5330c4416882a4a52f176c0ee459b8646166a948c1b9253a16e41c9528b855a1e4c90fc8710fa9166e19f82a98b360aa2908c5d10b9d47f61998295072540662ec81dc9c0317642184d87836a068255fc50909060fb2456c37b00fa068c1ab83610b4e164494e880f93c2) (q (ReplayFast.packedGroup 6 0x129c4ca898b0dbe12ac4c4821b81c240320cdc38706ee06cc03e82f705e20bfc38c87cd0336088c2d485a7072a0f920cdc1b316364ac4255880e82a703bc03e81b506ee06a42c9858d0b0e15ac0d9815312ae26844cc89970e4a15241b7816a82a703bc03e81b506ee06a42c985910b52169c6c3838705b606cc17b82f10336086c451871902a6088e1b8800e8437012c1c3837706e209b4111888e833706cc959896116364ac4191834b0551052e09681b501de00dc019803500fa004410d835d06c2229c0a5898f113e261c04189930b2211fc0d181471486003c23392a30061052e453821b06ca0d841ae835706fa0de419e812d036a03bc01b8033015e02c40d9807d0026005c00a8011033616440d18147029629b44fb89af139a1c644f787250ae205dc40a85c109da2adc4f986d505c21c54445875710d61b8a55bc50b0a0a27ac25389ec902b15c4392848108fa27c44f386570a8a1c5c4458757102a2174210869b0c5a17ac4d28ab5839608ba536c47f1486118423383970c46003c96881f5257d066e10d836506c20d741be812d034200dc019801725624aec9598a6d0b4e16340cd8777256e42d2536c033025a086c1b08015002606cc0578357101e0d74958836525661c942558b1b006e4aec453837d036a03bc03e80170022068c0a38a6d0a06143c95b8ab382e24032536d2b3256202b43bb8a51149e120c36a8a5382e23fcc0e5807494a305dc2e048a784360d5c19e812d034200cc01a81b30026229c4ab8a6d1319229e10d836506c20d5c19e812d036a06840778037006602bc0d9807d0026229c5598a530b2229440d14a5386ca0d841ae835706f20cf45294ab392be277c536c31d02d21f663c787570fb20c1a528c0ad0022012c5218a5094a706cc95892bb2566203c4b08725063a05a43c8874d0fc20dcc1708a4f0c1a0ae41174a4f940a020c4de48a784360d941b0835d06ae04b401b8033015e06cc03e8013002a229c38c8591149d1c6638c89f6949f03bc0da81a30096293a528c47f00e64b1430083e6949f004423f80ad02be2924521846094930ff40394a43872a0ee40074a4188c2119c3118682943f11fc1f583b7040608b2453c1b32562203c4b08b1b0b370b742cd421b825a06d40778037006600d405881b300fa004c00b80111b0e06a42d385a90b56161c2c685910b26086c0a3814905460cd41c988a7131e26844cc899713261c942538083132a261c07082931336195480583e50bc649e2453c335072603bc14792bb054a0b640f88221111f003c1ca83ea843703bc03e81b50352164c2c685870ad604b40d08033006a02c40d98013002e086c4478957134226644cb87250a92129c0b589950f221d3441a85a309e61ae44ce488f802203bc10d80ad00fa361c0da81a90b56206e8fe87d3809601c210dc12d034200cc01a80b10026004410d47cd8e4a1ca450d44bf8eaa20fa10dc0ef00fa06d40d485930b1a161c2b581b3043626244ab89a11332265c19181690e4a15241b7c78f0f221d5c3a6882d106a12fc291421b80fa06d40d485870b56361c056821b06dd1c6639287188eef18343754719939a271425589de86df012c0af421b836a054c0388295065e0e4a096c1b5034203bc01b8035015e02c40d9807d0026005c00a801104360b6c1bb838705f20bf417983011b0e06a42b585a70b52161c2c685910b2604b43e6836f0292036438c877709562de45bb84a716e91dde5c28b87094e2e0a38ccb6d16d2129c5b5436f806a1f340d08037015e06cc03e8013002a0dbc3e9871916ca291c191877702d11f4e004826d04e6179410047cd8e4a1ca45d94719834200d405780b1036601f4009801500220dbc38c877702d2292c5208a43149e1f0627982c68eef004c00a87910f261d343a787e10faa0dcc1568b7106962d8a38cc3690eee229c5288a4b1486293c00786d509e609b4139802f0ca60fac38c85eb111e1b943c3c74f10dd1dde1918b6d16de2dac2a484f30ad305ac2a0c5a30f22220441a436f83660dbc2a08323251605a22a0ca49010628fa1b7cb5101062d9a10dc1b501de04ac94e84ed0b4e143428885130a0e068c0d4833d06ae0d741b0836506de052c06b85410ad2086c39287291971086e3bb85430436311c95a8c548eef312495a8c568ad332946228c530e524ad22a0cc7d0e5231dc63c8c7b094f150c10d436f867a0dbc5c08b9316e6291c18e872905c2107e3e0816886df03b41b78a5f14da2a1c5458a750dae43ec0e5823114a50dbe1bc833d06de05a43c8874d0fc20afc112822f0bc2080c01790ef21f637dc269837319560b8462a436f86de0c7463b8c7918fa153c95643678a8215742b1897d12f2086e2b684a6834306cc05880af006a00cc01b81810436068403e80ef026a0ddc6c3836712ce0bfc4c0801500260bdc4b682f112de1ca4255813f0f0e1cec3bb80fb09e60b6c20f82c689570cfc95a441f836602c40578035006600dc0c0821b034201f4077813506ee361c1b3896705fe260417b896d12e6255416d8013002e0044190831912d204fc037878712ea1cec02d877701f613cc20f89790a964ab220fc89d070e0ddc03e8509001e0dc44b5808312ee11fc1dc92d104460faa1b8c1ed04d90d9e1c482db01de004c00b801505f20bf41798301143e2aec55b8ab5158e) (ReplayFast.packedGroup 6 0x91623f807f031e063407781b3048e26f439482e714da26dc07b819b0642091439789bf0e7f0c949574245836e09142e043218aba158c4dc84a71369091627982e70e52163c4e086d305fa26b44ab82950536268c4dd832106e61f7c3f087e30eae1d343a7888b0f8e21bc939824506cf1a3c37242fd85ce1ca440742478e621dda0a6c011002a005c00980b1015e00d40198037025a052c10e81a1036601f44b6814d04a60a3c96c82a912de091c0b48980848f052c0db812d006602bc0d98013002a1ca417384ab048e25c404683310eca0e4c39f872f0ef2260c07d83250f810aa614781eb04d9091e1738729036e12ac4b8833107261cb43978733130a260c4bf834b0daa0c9432a82a924e905a60db87310c1a0e4c11785db067207720a6c96d036e03bc0d9807d057a091c17e814d09da16bc281850f0a124b3c4bd898112f2260c39482e7094e0cec956897d02fa152c0a782ab12e905364b692b908fe06dc40d897b029a1ddc4c08729117d053640d897b12da25bc4c689810e5212ac4b88367066211fc0db817d029a05a24c6c47f0c1a0fac1dc83b7143e080c20fc295252e08aa17ed2c3036e25b495c82fd13021ca423f881b12f6107c45fc8bf06ce170245fc2e70e5215ac2c789850da60d3c45f8957101e25c24abc1b706620d4c1c948bf869e0b9c3948295053625a44bf83210cae4b2a40dc47f1635107e17e898112de25ec36b817121690bf623f850f0c1a0fb210ec1b701de06cc095929d2542035c06c84ed0b4e16bc2898507043a01fc17e828f05460cc41aa929085fb06cc0a98c17183222fc6038c1f05ce1ca495684a70a96306c60983fd02e2096e24e853e843b03bc94e85070a2606dc09580d901ae4a840b18b1516262c3c5758b1902e60b9c394825b094e4a4458b833d02a22bf418c92ae829704b40d08037006600d405781b30026052c16d821d05fa263c55d8a4705f20c040c68b6510362e4a17ec2db05ee0bf417f89c512e6257c4c689f2843b052c16d812d034203bc0198035015e06cc009821d068e259c4ab807f031a02044c3899312b2107c191898905de2d424acc47f07160e1c39287290e5626844ce899b0cfe15a630386ae868f0be417982a0843b052c16d812d034200cc0578013002e005417b82f105fa0bfc2b4834700fa0e1c1bb826d043a3faa1a3c1b30336256403f834712aa25b440d898092b325ac4ac89a9137a26360c6881b86461ca420f459b810602044b5456982960bf417b92aa829704b40d080ef006e00cc01a80b10366004c0a5859b131e2aec523929d031e13b42868513171a2e4c2a787290ad1166e0a5812d034203bc0198035015e06cc056807d002e005400892a112ce01fc04089871326206c2cd481586aa0e4a2cdc011002e004c07792a112ce264c7ee847f113e012c039859b131220541bd837d06aa0d6c0ae898b0b06156407b85c10a06265a40ac0110fa60ccc1468013002a1f540e982730cfa2b722cdc9570026005440a835506b626342cd898a902b00443e9828d009620540ac4b51931603dc4cb850314db16241da84e8903703bc9508a6d0096206c0734b1b876a0f92536c0ef254229b4072481b8a12088e23f816994860f920a5c12d006e00cc03e814b044605a44b9807f135e228c008828f0096003c0ac835506e105a6111812d02d2012c40d4ac18b06170215ec2bd149d05a60b48223002e00540088ac0962316042e04add8cee173a358c733090e1ac2563c1ed04492b0605687d3052a072c19992a6957b160c23f837d06f615641fe85c108ca11841f082690459258639986b0902b004c00b8960857b020c040824682d300440a58223025a068401980af002605a415e804b015a01f40ad815906b2205423f8a430b0629242304815902a1c9495941698022052c111812d034200cc0568013002e00540b4804b051e03940ac807112c30cbc6c58d89072505a6025816902b51f566c18d81072505a603e80ad00e605a4155c4831486160c1fe846082d306cc4b08b1b064605a43c9874f0faa0aaa38cc36306aa0d6c38c4a4f92ee01fc4d94815867a06cc4b08b1b102a0c8c0b4850f0f22293c3a682e7156f1f841b942238342004c55b8223002a0ae47ec4ab78446068400b801514db0afc84442238296068400980170022088a453c68f0cc11f163e2923f075d223e07b89d0902b0df419e81b312c22c6c19181690f221d343f0837305ce1ddc527422381ca3f720cdc96f00fe26aa0a5c12d034203bc01b807d002e005400881b902564a742d385b70a1a1444283814b044620540cd881b861e056240ac153057b0d5402581588447422415b80ec829703bc94e850d0b7206e4095812d034200dc0568017002a00440a5881b01d9052e94e85110a1a06e409580ad00fa088c076814b02a5066e004800d00a6066a111d29d0a0e144428685b90b6e169c0dc812b01da47f40388009001a01340cdc46108ca178c1e4415382a6020c0408adc82a72c4403f8c1482970a3c0dc812b25220af48444147844a08bc2f08202825b06840778037006600d405780b1036601f40098017002a00440da812d02960b6c1bb8d87035215ac2c3858d0b22164c0a98149028e066c4d08999132e2634392834504460bd4177899d13121b4c407c31906df1c54154d2c906e5088e4d08725132e)))) (q (q (ReplayFast.packedGroup 6 0xe2c0db85630a1217042c4899701ee262c1c38377059a09b2057c2f105ee0a82018c14b025a06840778037006600d405780b1036602b403e8013002e005400880310256259c4c7807f031a063c0408987132605340a787230e5e1cc428f899d05560aa44ca414f866a227c0db80ef02e605dc4ca81690b4e16bc281899701ee129c4c5899906b60e4c146819b029e003c0fb92d08337096c20183fd00e905de19a847f036e158c28480e10b8216244cb80f713160d6c1c9828d07da3fac2ea81d8829b03bc4c4814d0e461cbc398851f115a26720a6c989131e11fc44f8173029a26540b484ed0b4e16bc281850f132e267425382e713324ab42a6854b133e26441fe846108ca10c41db86770c82173a0b4c99508fe05a440d8999094e265a0a6c98f0a1205320b9c729133a11fc392872b1342266c33f82930ad105364c7847f036e158c2e08589132e03dc4c5835b029a0e4c14681d5211205c4969414d867207549698173211104ae0db80ef036601f4095929d2542035c06c84ed0b4e16dc2dc85130a0e2aec5b28b8d17262e3c03f80810e520b9c07b84a716a62e2c9568b73172215342a5835b172a2e2419d83fd0726119413282d88063052c0db812d034203bc01b8033006a02bc05881b3015a01f40098017002a004410e814d114625cc03f818d031e02044d789e9051e066c19a81f1072605dc1b1835b09da27dc4e680f713da140428289eb13e61b5439f89ef216a053c00783c103da00c20f8c7230e5e1cc44fa89f31b16038415489ea82ef0cd414781b707260d8c1aa835b13ee277c4e680f713da16240bb89f30daa07c44f584f70e7e27bc0b4848108fa27c44f3821b134a072c7f58171211107c619a81b70ac603842e0817d08fa012c03a81cb1fd505de4ef81b70d7227ac0f881770b82120423e89f113ce086c4d281cb02e23faa10dc31b25a907c684482bf1fb9066e14781b7138a1c640cd83930e461cbc39889f5115a27ca0cdc331054505360088015002e004c05880af006a00cc01b812d029608740db81a101de06cc056807d029a0cd4122818d031e020410d84ed0b4e16bc2dc85030a1e14240cd828f05fa0e4c1b1835b05ba091c4ea8a13256e1cfc5068abd03e1091e1b1835b0f9a0a3c07b82c713ba276455e86d303e342d40a78a52833701fc07781b300fa0af445089b7137a26d407b87290336129c0f889b8843702040c7818d01de06cc03e824704361c8c397873105560c5c5368a05140e27f4154c4f705510c5e1be80ef101e1cc4396831713aa284c95b87e0862f1cc439680f713ba276436990b502e2368216ec9d301ee282a155c0e11b15086e1478335036e03bc1c9836306b61ddc3e682ab14da28244e88a050daa0b8410d89fd09ee1cfc500855d0b021704241848713f2280c2a585a3106620d441b87570e9a1d3c445881710de49cc1b3842085570cd40db828f07260d8c1aa835b0eee1f3417e847f02d20aac16389d5141e284c5058a0d09ee4adc39f42c781ee274c25389d685570cd40db856301c205f40258160848f063c03f80ef036601f415e88a114da26dc07b819b062e26d427782470e461cbc4df82a98a9a168c97084ac848f11fc0b489b9094e1c9c39489bf0d6e26f2122c1b300fa0aac154896f048a140c287897b13021b5c16e4245855225bc163897714da25ec12389810dae1f844b7824512f50b1e154896f051e0b1c391872d0e5e1cc43998985130626044bf857b06960b8436a865524e6222c3ab87df10ba0dcc34d83290bd62ad44b442c7855225bc1478335036e0e4c19e8363130a15ec255877713021b5410d897909ee0b1c39f897d0aba2c4239fc7250a864b6a255c335036e0a3c1c98363130a0aa44b7897b0dbe0b7655990b4858f15ec3928483090e25d44bf854b0caa168c93992c710650aae44e81b3015a01f415e82c70b4e16bc281850f0a1225ec4c089790e52129c4be82ab03e307c40a7840304b50aae4c0897b113a25bc36b82dd029e0aac52942dd84b601341fe80750396425a163c47f113a29b44bd82c705ba2604394831712f2129c4be816906fa1f249668968862f0cd40db856301c205f402581f19486003c0f8803085bb11fc39886b902d21adc4bc897d13061c9c25342c794da25ec4b7824713021b5c3f0896f14da25ec123824593021b5c394847f02d225f4253821b12f105a60db87c6829b004400a8017002602c40578035006600dc096814b043a06840d9807d029a06340c78081048a0a3c0b484ed0b72140c28785090ef20bf4163895705450b1e14781b70e7e275450782dd0e5212ac16389e3062e205239fc28f036e03dc4ec89d30e520b9c39f84a707264ab44eb854b157a273a17ec9ff0552223a0b4c28f01de1f040b4824714da0bf41ad880f83d60b6217ec1b705fa275450787290956278c198835507261cb450986d50fc10bf607b89d90e7e0bf439689dd0da61f866d081711bdd0bf60db839306c60d544ee89cb0da60bf23e3c55d15811cfe1738729062e4aba0b4c28f036e0aa44e882dd0f8e05a450287290956278419883930e5e1cfc50347c786c60d5450492d713c11f0607789c714da1de64e480f713860aa61ad82a8848b01fc07781b300fa0af44d4824509da140c2878509136e26f44da872905ce129c95689b90a9626c4190c05d0555) (ReplayFast.packedGroup 6 0x8bc5ce41db8bb6076a39bc5bd07220e3c03d80790092030a38cc02f04591c362ea87330e62178410f86108d130e8419e81c48ca31cc439785d70d8919363c888810efd186639787330c2f175c30e864689df1d444314477804e030a1cfc6510b8a19321a3c38f070a094219cc6190b86185a190cd2f1a560f4c69c42e7871e0e2c116414f873e1cb43998c710e6231cc1a38c5f0bda13ec23b872f18ea1c8c2dc839107160b9c2e986c5029e2f1c142862b06521a7442f88610e9a1d3c43f886f0e1a1b9c2aa82ed14e627740708132829f0b9c2e987310e5e1ccc1a3860f0d8a178430c838b029d0b9e1cf84a30e5a1ccc638873118e60d1c62f85ed09f60c843978c751d2618ac3148bc718ca019c037892714e613bc17582ed05ce2dfc4ee8c410396037c19c439f8e5a31ac1dd83210e5a1cbc63a873318e20d1c62f839f18ca1cc463985ed071e0e2c749862b178e019c037892714e61a2417582e716fe2ad4620439f8c520e6c72543478e621cbc2de85b9068e1c641f64347868e16e42de83e50eb21cea1a3c3470b7216f41f287370e5a1ccc638872f18ea0e7c6328629064216cc1c8838b1b3604cc25c89dd0236370c3bbc4df02291d6639b872d0e6631c43978c75073e319431483210b7a0e441c7804b009200d46f180c31ae22bec49381810102370c63383b5022d1cee2dc85bd07ca1ddc39bc72d0e6631c43978c75073e319431483210b560e441c7838b070a0df4014802d077a06a49488dc318da2bec07989dc873f1ccc39885bd0b720e7c20fc3ed243a174c30843bb8ba60ffa1cfc5bd0b72107c1dd83211d2618141cf83ff8e621cbc361439f86420eec74986050c0208142078347079a1cb446185bd0b7216cc1c8838b094604b47258431002e0e7c02687ed0fde1cdc39d87ab0eb61d643bb8d9b026612e44ee811b0b9e370c1ff81728eef1cb4461876b803e003a3acc347079a0c843968029005e0ee40228d711c5a319c04181e087770c84396873318e21cbc63a85bd0b7216cc31583bb178e019c493843107da0f94026806d00de17ac53984ef0e5a1cc463988c309e631b41de800e89df1cbc3968c75065615543998c7108f60a2c0d9873118e61c8c1c884ee8d131cbc3968c75065615543998c7108f60a2c0d9873118e61c8c1c884f709df1b9c436886f0e9a1d3c3c8876d106e05b405b85a3026a062403e803515f50d1e2de85b9068e107e2f583ec868f1cb43988c730e6631c43978c750d1218ac3148bc718ca0eec3ac806700de249c53981b30516155419583470ed61d343c8816d02de107c27f84ef13b90eee396873318e21cbc63a862918ca18ac5e3873118e6230c2dc839107160bac17682e716fe2774620814f02664a7406d802b07751d66398872f1a721c662e986c2868f019c49381b3068d1a261908d3c8d0f0ec4320c3a30ad347e43fb44ef86421cb43998c710e5e31d446185bd0b720e441c58133253a0f9469e80dd005a18ac314800f178e017c632441f826a1cb43988c730e6631c43978c750e4616cc1c88385018a05f453986e7095621bc31586290e9e2f1c632876d00ce249c145834788f602ea190c5d70e5a1cc4639872f0b7216cc1a3832109ee13fc63589dd0972037c3624321883e0314313872d0e5e31d4391832114e606bc2aa832b0e1a221c3a9879702dd0c8620f87330e5e187432386490642189c396873118e631c439184ef0dce21bc3a7886100ce249c28fc28b08f61a72277c2ed05ce277406b8c40883f1ccc397861d0c8e1924396841f00de29ca20fc3210c4e1cb43988c730e5e31d439185b907220e2c25582ed083d12ae19585550dce1c3443684a7910221fa20fc13313b90eee02f800e868f1cb43988c73068e2dfc17583210e46107c373872d0e6231cc30e88c30b7a16e427984fb18da317c2e783bb07c9107e396873318e20a24397861d0c8e192419086270e4621bc3a788610d3a11ec033892686b700741ad83a488070a9c362435b8fea2f040e443478e661cbc30e8647081e192411e83210e5a230c398838f07160e141be82050d861b142e7921909460a9c0e583390bc20d6c1a3874303860d9e92c81e686b7063c6f94347803207043d087a70e6e1d1c3d587f3074a079c70e43399c1e391c6cc80190672070219ec7a7067720c43f943398f5249341d243218c3a1cb43988c730e6631c4461872f0b7a16e42f585ef0bda2dfc62f85d70c920c841f143358eaa1e12190c7310e5e0e3c1c585cf0d8a179c0e58226862f1554195816c85fb1714398872f05bb0afc36242db8d12172434342c78b720e441c58132857b0c5415242ab9d3a096471642a98bb6476212dc04f02c1091e399872f0c36191a122c21b1d0d0876000881f10ae1d0210dc6b31d3d07c618a815883db178c0a541d58b7a16e41f641a18002011c39a819b90f21d620c7c72f0e5a1bec29d87be831b1ed491f83b082ef0e3c1be802f005209b20b9c4df029505a6027800e829f0a540e58224829b1ca4279856d0b45052e1ca83ca825b120c1f2412b8a8205ba058c41f045902be2d5872d148100d61be85ab034d00c601b8033006a02c40d9807d0026005c008812d029600c416d838b068e02bc4b3898f00fe02044c3899312b204ac4ca816909da140c2878997133a129c4cc92ad0a960c844c8412b88fe)) (q (ReplayFast.packedGroup 6 0x20a63c088710ed91d4e399872d0b7216ac1c5837d09d20b6467980f5029d13ce2de85b301624864170c5d7086104ae3a9882882071ccc39685bd07220e3c1e083bd19ba030c65a894d0076020468c40d78e5a1ccc2de838f0722030c4a685b908f20f9465a40b38e5e1cb43998d070e62341439185bd07220e3c43f8863058e04040818105004a035c0628b41029e33cc0618aad035a0b841a484f30af21b5c4a68555065649c409580b31a89218e447887f01de1ccc39688d30e621cbc1c8838f06fa003c024804b10c600d45568b41113e053c4508139026e33fc648829f0f7e1be416a86c504da35642e18c390d06228e12e8e3091431cbc39687331a0e0cac2aa81af0e4605b43cb8753110e1c2244fc3490e5a1cc43998d0505c21cbc683832b0aaa1c8c3df8709059621f444687d6911f16e41c8838b003e04ca06bc0d7058d21fe1c7838b070a0df494848638b660e441c2804b00ba02c40be45418a8205b242ec8750f0720f43c1481b87a6394c2658e40902b388412c8e668f8f01443e347f38be2218a3f6c7330e5a179413586828f93397c73984391d2d1f1e013800e820f041c94e479b865605ba190c7c7064238e41eb8e4681b31ccc39680d90bda21fa06cc7330e5a036465a47598bde1d623b7c5d70c911d462d180b7107219463a8876e820316e41c581012539185e446879a877704a4326816e85bb012c01a42478ba61d1a058c0610e661cbc05882dd0ca21f1c30b85b90b7a0f9412382dd0e621cbc1c7838b102a0eea3e3c32107b21f2239bce631d0e132c74f465181620b742dc85bd07ca018439987310e5a0e3c1c58d2b1c72391c1eb8cb51972091c2f78e4b172e223c32842dd8b7216f41f287330e621cbc2e9833905ba1862123c7330e5e1cb465d8629196902c605882470e6d1e86399872f0e5a1e843f68d068e6f174c398872f0d8a1b0c40d82bf01c60d1c39b47478e621cbc15d86c4867b0ffc25183a30fe61d1c3d38403038d091e15d8650838300740e080dd867a0e8a058c0b1018a0184398872f0e5a1c8c2de85b907da091c3e380d710ba0eec06e82bf01be222c3148d0919762ac467685ed035e0e6c95440dd8e621cbc39686c701ba076c44586290c5a22761a38c0491171ccc397872d1a0e0d1c3d043bb8b7a16e41f687330e621cb41dd8e931a0a32d443fc5f3175d21761c7838b0e621cbc40a47c78e621cbc1c7838b0f8e205640a822e8f8f16f42dc83ed0e621cbc39687c1077618a46848cbb143a1ea65da85ed0f51091e1ca87330e5e16f42d585d70c8e091c30f85c9078e007c8f18464877716f42dc83ed0e621cb47498e4b1a7a0f6406c8cb88163018439685bd0b720e3c1c580b110ba0eec1f680d711161f1c017822d0f8218a47498e4b1a7a38b410783d9172d1f1e058888b01ae0eec42e8061071e0e2c43f87c7111f0afc117488b8bae206a43fc00b077602c406b885d00c20e3c1c586510f8e08bc11681f505fa499a3e6ce53082e39f23e3c5bd0b720fb439687c10f8e18a43e68e9301b317bc5cb40d78e621cbc06c80d70d8d218e01e8d3887770eec058485d8e5e1cb42de85b907220e3c1c5885d005200b4061929d12a628741dd885f8e5e1cb43988d090e66341c2de85b907da32ec2f6803b1a712176397872d0e6234243998d070b7a16e41f283bb0f9a32ea40fc7310e5e1cb468486d719f1206e398872f0d8a038436147ed8c5a3012058c0b10e621cbc3f68815857e203e2ed86c48fdb0024001807308ef1cbc39687311a121ccc68385bd0b720e441c7847701862ed4014808f012217bc1f28c3f05b6338c19c86591d2d02c60018061057602c407247a18e661cb43d040b18fc2000c398872f0b7a0e441c7838b070a0df4948802d004a041408180c3029e1dcc2dc85bd07ca1cc4396838b01621fb465c8bb312a200f419047ed8b7216f41f287330e5a0b843f683210f9a2ebc01e894c8fdb1ccc3968723196a2e5c5468caf0c5217bc27984aa8fc30e3c1c5838506fa00ac94847cd8bda0c8472387c987aa397a3e3c7330e6216e42de83e506721cb465c8a1b176600fc19047c18e661cc419c872d1a0a285c5d78cb50be61ea601f8d388f4318a43178bfe8777174c398872f0776038436246198e661cc42de85b9071e0e2c11283e50bc2183a030c2a90c321cb43998ccd0e5e334c030862b068e2f8223bc5bd07220e3c1c5847704491de639d83a08ee7174c362473b867a071a030c77900c20aa430c872d119e16cc1c883850ee61cec16a800f068e012c024873702fa00d408780d705411cee3bc80610e5a233c8f1873a8ef31dcc01580270e751dce30c8d3d05523844396838f07161dca39dc73b0bd61ccc3968ccd0b7a0e3c1c880c3127e0a2c391847b0d3a21843a7886f0e6233441c5838506fa4a444fd84ff05da1b9a3b9c2251c5a082c5ce47558eaa1dca030c73b0bd61cc43968cd10e5e334c3998ccd0e4616e41c8838b003e04cc4fd84ff05da1de449f806300c22f8454a862b09551de6398872d19a20e441c585b9003e04cc4fd82ed09fe1cec2f5872f19a61ccc666828b08f61de45f083850c320e3c3c2c2a904a11de6391862b0d3a21843a7886f0dcd1cee1548619068e1cea3acc0391a711cee15486190e5a1cc4668872f19a61ccc666838f07162f843158e930bde) (q (ReplayFast.packedGroup 6 0x4c423b895282031cbc39685d30b7a16e408040c58bb61cbc39885d30bae1cb468488d5006a16f42dc8347001e301406283e3197617b40a6ce0f04863a4a062c0c50e5e1cb446a80b107161cc4363849d0bae17141c885b909be013416e812f11422d1c50e80f10dfa0a7c63a40c58ba602c4397872d0e62342401a85bd0b7216cc25c8ced018a17b41f68cba818b366472384a51d0102c6397872d11aa16f42d980b1018a1d1c2eb8431003e0416026800e818b0314397872d072216f41c7838b00061dfc082802f0052089406189530262174c27941058e5e1cb42de85b90e8e174c080c3e3064232ea062c0b10e5e1cb446a801f00be003c058824708561cb4397806712a601bc558801f018a0e3c1c28101057e0392080c3ef006a11ec0d9872f0e5a1cc468485b90b561f840808b470882338c1fe8d010a9215cc09c816b0f1e1e6444687eb105a20fc290814d091a33e41e0810509c5110601a847b051606cc397872d071e0df4040857d016e1da4446881d0882194c32c826f187d0afe15f8250848f1cb439780b100ce254c02f801f0f02091a3acc7330e6216f42d5846508c217741dc860e848f091c3ac47818b7a16cc12684308eb31cbc39688d5001e04c401a872f0e5a16f42dc838f071608bc1f58bb50fe632ea098c72f0e5a1cc46848035072216e41c7838b005e00b41138131176a1d6450e477f8bb649823bbc04b0ed51dce26f811089571cbc396881f095633e23abc4a30d851d3e0d882ed09fe049442e86e68e9b20f43cb43cb872a16f42dc83cb078a1a762ef83ec89e71ccc39885df0c2112ae07a8dca816b02d45558a85027a28f205ac0b5161a04e46474149872a4732070d26b0d3902d609d8137167502ce2f1868080c71cc439785bd0b7216cc1f684b901c61dca02ec29f0d8d015624c84b8806b1cbc39687331a0e1cc468280b3142e06c427f82ed006a313402a87a10b660e441c2805d01c205f202ec72d0e66018c05a88d300b90386396873300c602d4469841e80bb003c02e80b080ab1ccc39680b3142e05245a080f319e603bc01a8c4d00c602d446985b90b6616ac1c8838509ca003c024804b009a015455684f302f901560b180c901ca35fc0c08d48806b018c396873302922d0405a87311a0a02cc50b82ed09fe1cbc68388d30b7216cc2d58391070a12ac02a82a9001e0124025875702fa2ab42aa832b0776032c675803501de03cc0788cf3029e139402dc499053e1bfa01ac72d0e660e1402a85b30722018c05a88d3006a003c025817d155a05245a0889f029e0b5414f8da5026e324202ac4ab00c602d439687310e6634140598a1705da13fc0d8872f1a0e234c06282b701c2003c024875702521dfc3c0874d0e9e1e443b6879b155a016c02a805d17fe2534030828308ea02ea3abc7330e5a16f41c8838f071608bc0618baf00722532255c2bb006a1c342f58063016a1cb439887331a0a02cc50b82ed09fe1cbc68388d30e4616f42d98391070a003c025804d02fa2ab42558627111610c403043bb83620eea070c72f0e5a1ccc68385550a9a2ab40708cea883f012c007431790e21e02165c5bd07220e3c04a80c280c71cb439887331a0a02cc50b802105da13fc391838f0716107c11785eb0dce21bc3a787e310d61d5c3eb85d323ba05245a0803503be018c0a780f106920b2a0a4c0b50e661cb446982dd001e007c16e80b50e5a1ccc469800f0f820aa405a872d0e621ccc68280b3142e0bb427f872f0e4616e42d985ab07220e3c1c5837d083e08bc2f585d30dce1b0c30c886d10de12e43a6874f0f221f8c03182a502921ddc0d241498e5a1ccc0598a1703621cbc683813502920c5c5564063806a1cb439887331a0a02cc50b82ed03621cbc6838723053e07ac6488c39063e0d041b9827f04f625340318bfe883f02cc39987310b7a16e420f47c1855202cc398872f071e0e2c36285d303aa08bc3e047a1955a1554064879b0c9a04923a9c7e306e50b761c8804905b900d605a87330e5a234c461800f0e661cbc3968391071e0df4024804b117e09b401a8c39168201fc4a6805900ae01841cf87a10ea638b2461c73301661cc42de85b9071e0e2c0108225083f107c3e048bf8092012c3df8d58915b17542e748a19b6e370c2de85b31b5e10c420b80608ea71ccc396838f06fa01f412b826d187102d63968733016a035c0128027011e024461c82db0ea647046d547538e5a1ccc05a80b3142e035c0148027004a1d4a06bc5bd07220e3c06140af8e661cb42de80af05b502d605a872d0e6625340598a1701ae228465a803b115a22fc19087330e621cb41c7838b0bba183c2e285d5158e1a0a45fcd191a5e1ccc39685bd0b56119c6a0843f19b922b601280270ea6347a450c72d0e6602cc50b894d016a035c1b8c5b90b7a0f92081c38f06fa0dc206bc00900061ccc39687310b560e441c7838b06fa00b4014802f035208b41128b410bbe1754081860f19e6290c0798cdd0102353205ac72d0e66253400480030166285c0d88baf00720a1c3e088a10e9e1db405d80b508de01f466e8a4301ad228614380390e5a1cc43998d0505da13fc0d885bd0b721e043db812701de22841f585eb0432077c3a948a18012000c399872d0b560e441be8a430052337468c81a901022d0243fc2a90449218e0d881290176) (ReplayFast.packedGroup 6 0x249e266889c913f1cb42e4872f0df61bf402c85cb0b6616ac1c7837d129a254c1378959102200a418a87bf1c6a249c29f8451113d249e39685c90e5e1bf418a87bf0bbe38ac37d85c30e6214dc71282e712ae475c49349578b9600a402c85df072216f42dc85ab06fa02ac0d284df07da0f12493c72d0b921cbc37d85150dfa0c0c399873108660edc1df92491116036432b86df124d20462e4872d0e5e1bf437d851512a6256418183150f7e38d4710881112ae3892408c43924921f8c1fd82ab102220c43e1823904860aa46f94959928a38c24a9c72d0b921cbc37e83150f7e254c71a49578a6e1acc71449538bba1cb42e4872f0dfa0c543df8e2b0bc6170c398880d05ce0364362829f12a31b6c445494d8e5a172439786fd1ab2251618a87be903b1ccc398872f103924fe74884cd1b9521b65d391e719510366398872d006a036443685f1197124be36a8ba923ce32aa493c6d519dd247e00782a1071e0e2c46ac1fb03a2051a469c4b90d8522fe3998731117d233e2f785f1183d230e61a8b5b0be6307245fcc3316b217bc61848a189a6227244fc89f08111ffe25d889c8f6b07a43d987b510621f743ff885b07661b64332489f814a0194007489d87661fe600087f910f61ce2445c7330e62222c9178c590bde316a445c7330e622dec5be85ed16e5036e1c885b907160a8408780db026521be5d08ba30bda2e2a436c7310e5a03645d9486b804a066405548618606492a429c87b10a5217e21983fa90bb49040f4481f8bda2ea240ecd03175a17cc659480d8b7a16e41f547e38b92170c399872f0c8e3fe432447a19d3a10e47314059809a01623b8ce8d02af1acc750405982ae1efc39685c90e5e1bf4181838f0f4201f41be877104e6016439987310fc239e4712825d0bc2179c11d8e731cae1ef421f887b185230ac3fc85ed075d1f065de865517751dc63d0807d009a1dc202cc04b071e1e8403e837d07de1dc413987e30b92170c39987310e5e1cb43df86fd0df60c0c28a87c107f6204441887c3047208ec11e825d0c923a7402c862b1d42018c3668cde8f8310f421d8e310bce399a3d0c0490f421f043f1c3ef00921f862de85ab0ee211923d0c0490f411f5e01a86cd17f51e863d087c1809a35923d4c3d307411e8602485c30b921ccc39787a10c920fbc3b88d751ae2012c3df8d590bc2179c6b68d610d1e10e45f18243055235523d0c5c90b861ccc397838f070a017c32392128f331a3c21c8cd88f2f1f2c11c46598cb6196401a47918f02241c042891e8f0302040418ae082af1724397872d0dfa055c37d477f998e33143158bda85bb0184399872f197a19545eb862b197d016616e87330e5e30a45938cdb00fe251402c8057197a18bc5f147718b9216f42d584f30bc611823b2cc150e9f328432b8c9c8e17179c13746bb82a624ba34dc1810a4302340008b5f0ec913ce399872d071e0df416d86810bca09b2255c1af01960ba409444778d76173a238c66107ee303442c446d8b0a1c821f4c48b053a030a1f3c3e70b6e0fa2220c4830ab21702210c72b0d350f2e195870a868f164c1b28720858f0e6c2388420857f009405042818366154c0b742478002203409f418d87324a0a098ce9704b238aa081c18d03cd040602680728163020c6ba409190ce01a641e877080c71cbc39687311a1200d439180b1020217ac03182c7143a06c417684ff0dce21bc438876d10c2024406b8953051611ec34d80bb0ca600ec01c8cbb176a04c4671810300d104c62de85ab0772119a048c72f0e5a1cc468480b100c60b1c50e82ed020217ac39184ff0dce21bc43888610eda06c401a807d018a254c0478091187e338c140846d0cb21a6a062c28b08f602da034c659187d018e08085eb018a02c4397872d0e62342439183910b7a16e42d9838f071604cc50e813100c603bc3a783e509e601a4010822505aa1b0c08a84df097101a6396872f143a23541c885b90b660e1420f817d1562032c67684b909be003c16e811080c704c42de85b907ca091c098872f0e5a1cc46848391071602c42dc8133143a0bb408085eb0e4613fc373886f10e21f8c41b81b1018a00d41c784f30042477411286c300c60afc2558c75053e07ac6498c3f05020d041b9831d06362ac40348c04857f00d4397872d0e460ed424c8ce31a0211b42b785a30a921514558806b19a5091e098872f0e5a1cc46848391071602c42dc8133143a0bb408085eb0e4613fc373886f10e220dc0d880c511aa00d42d98385048e0afc1da8ce308da1b0c25c84991a02003c2b7804b0b4605f42a48ab0857f040412385df0e5a1cbc06288d50b7a16ac1e585cf001e0134024862108c9091e1b881318e620e2c08080c50e660e3c19c860f0bc2476411241018e5a1cbc0588101058e2874397872d072216f42dc838f07da217c65d8953064200a406141018e5a1cbc0808c4f01621cc468488d5006a0e442de85b9071e0e2c09983ed143a32ec42f85ed12a634e4061803f00922ed411781d1001d040606287310e5e100a062c72f0e5a176c2eb889d0e5a1cbc06286c1189e176c2e9872f0e5a1cc468485bd0b720e3c1c5822f07da2ed406c8246818b176c2e9813102020312123c1bf1c1d04c6397872d0e62342401a838f071607544478cbb143a08bc3d441018ba6176c397872d0202))))) (q (q (q (ReplayFast.packedGroup 6 0xec24f8c43b240e0fda4f4c11b002603f43bd874093cf004c3a449e386160a8a186c30d06260e4a4f0c71b0d0127663a589d7860608e24eac4a70e11274e1ae81a8939f004c92749cb882e005c1d049c9848627024e3c2a70d91270e15d885690cb21941e349c1842e26fe00a81c4937b12ec219814a93771cf400091d3243626e611c81c9107b0c0c41e49b784d607fa4d8c2030402094c10289b0936b094c11b49b1a37a08da446c2d50549220616a82bc90f708dc43cc20504a607fa438c621072a178c9334869860608ea432c43307ed215e18a82a2909710ec94083b09087013c8f248418e7247541d8441f872a107a41ec2a70545107e016841e906310ec1d944ef89de20d204bc399012d1cfe1a2873e868f1cb41a3459b8b36293a403c059247112ae27c84aa858f152c16343cb8e4e0f2a3cdc1af0f351fae17b91fc8dcf1ca437346e58e521b920b6c1af02d905ae0d7816a82df06bc0b747158e4a1c5238bc7250e2d1c4e39287128dc71ca437140bb836602ea05bc1b3016d04a60d88128824b06c409241278362049a384c7270e111c1e39387068d331cac34c47db8fd61f6a3eec83d100d1e7e41e879e8e931f743a4477d8fba1df23b0c7dd0ec11e36418878c8ebf20c43af481990ca2062413c871104d20164388804902f220440b482d911a20b23c5c8570f151dd642b8774907f21a4425483990f6210a3adc87b0eb520de43c88408b4720fc2d148359072168a419c8370b451f9e41a85a28fcb20cc2d143738fce0dca39ac7e506e5000639a80008e931d2400047398e7200024d7c73300b21cb43404191835a06420c9c1ad032506560d68194817306cc05c4197835a065a236c72d08d903160d980c48a3f1cac28f4173805a05ca057c059015d26b6284812c818706ec061417d836e05f2204c397081106a60da81a8834b06d40d246af8e661aba356c7330d5912761cc849c89370e6424d43c9872a0f221e2c39507890f1e1ca83c6893f0e6424f44a187321282202c397080910361cb840c826706e4099412f837204ba203c397080d102e1cb840a8e431cb439046eb8e621baa0d1c1b50345069e0da81a687d306ec1f447b790e21eda3f4c68d08661a1225fc3730b4612fc3f447df86e60c1c93f87de93531f7c1b949a586e61fac3f4486b8bc6116c234c0290295118e027886a84ef11a42d4846284e309c41bc82769347128c4c646198e1a016439987310c3218424d0c18115bd1f3e44687ce933f47543d1499d8e5e1cb437d499b9cfa132c7374999854e1b1a4a6c02b12991d063a08000932b08340e146418c820eba4c6c01d074526260f3897985820a824acc0590b9d24961c7838b04492356397872d12b120461cb880d8ba6173a3b3c8310ecd1f8636082a089e7134c1d941f592f203620f7caf5010224920e8c1cb0d8901660f780590b960e3c1c584f30bc207d40f9800f0542074411744f383de0e3c1c588110bbe08b20f7c4f30bce16ac2de81ef00fa179423385e10b921cbc396880d0dfa1bec4c683030a2a233c4378e9704ba2352279c4f32462172440885df031e38aa279c5eb071e0df40f7807d04da17243f084f3114626223f0c1ef00fa26343f049939cce1a3c731480d8bce1784406486f8e6621bc4c985f30bde32724c9c7330e6233642f88c9e92f325e440f4991841e079a4c6d2310b92262e397872d0a6e1bea4c0c01d074925e636f888a92eb1cc43968e2b1c6a26044bc89749313075446149818e661cc45aa8c2b0bde30a24bcc7330e621b4c32a8c3492eb00d461e85ef16c1259e18186fc90db21b475048c38e62230a437c7330e6221ba4acc53d0df5233e4b389591ccd230e46188cf16ba17b45a949578e661cbc614862b1859228e12b88a2903f1cc440f895692df0ecc4b6d1d50f79259e21e843f1cad21b673384cb1d19207e398886d23ce207a4acc43b1cf1255e4368cab0bde2e3a4a9caa3026e321a4a8c7330e5a1d9249fd23703d1227e44f87fa90ab21a442a492fa38a1fba48fc62900c1230e399873111851d1600087450f65227e43488550cc9223e75084d31b8d1f8e3f189571cd51f8e4a8893e8e9f3384615865719b107be44f85e10bca179c0f787e287231cc4396803519ee17b465741ef8bce16e42d5874f09c2009c2f285e10e6220343b88391111e247c0fc81ef01b2222c36f892e923f179c48f82d503e6254c4a889579cb6133c6d9495381b222fc32b886c92a3132c2698dba90db1ccc436491f8b96016448f488f8bc21acc74043918e5a172439786fd0df617942f38315004e1d3c2e58059001e1dc42f0880d0b7216ac27085b30a7e170c3998e991cd63a441c883fd0c8e48d474f868f195213346e582d5111e04521c8c72d0b921cbc37e83150606009c2e58059001e00441c882532495253616a81168e9f1cb42e4872f0dfa0c542f385e50bc21bec28a83030b7a16ac29b845f101a1d3c1c8825303f207bc46a895101b1235673987c924910e462e5802700b2003c1c885ab071e0e2c1be80ab034a0b5446a82a08e9f16f42d5872d0b921cbc37d853708be145437e83030e6639f474c92231d4239ac91a874f24911f8e39685c90e5e1bec2de85ab1af235b46ba84671ac21f8c6b285370d6635a23f1c72d0b921cbc37e83030e661cc421c87e31ae21a3c01a86cd19b1) (ReplayFast.packedGroup 6 0x16cc21888cd199233042e7881b0c42264a3cccc330e6e1e6472d881f8d6639aa3ccc7330e621e643b843ff805e0f22173c71905ce1dc41ff82e701620f3402c87330e6216f42dc85ab0d1e31e401a846500520f24488881f09ca3a44445c2d50db631ba40fc3cd01620ffc173881f0b7a16ac63c84650052244402c83c90d1e1acc39987310b7216cc2d584e5110214fc4458dee92231a3c3998731071e0df41378c3504b230cc3998731071e0e1415482511be6090c5fd488b8a3a33ea40fc2e71cde1acc73e471980b20e5493e42e785ce39f41ff839501620f3461980590e661cc42de85b31ca6244420b8b4f0862018466485cf0cae188475042e787fe02c461987330e621cbc2de85b3071e0e1417382a904a2380c218824317be2fec3148c0085cf0ffc05883cd0bd60e3c1c58911169e2d6c60c881f0e320f3402c83ff122217ac1e482e70406016e398872f0e5a1b0c02d86c4903f01641c5837d01b21b6c36c888b103e0f0426f81ff05b130662f58c9f10dd2d6e02c87330e5a10cc61e83c705b600a401788a3914635d25a7c5eb0e661cc43978c3b186a230c314862b193e10cc521491180b20e54398872f0e5a094c0bb83c9078e173c2198621122208ec18191fb0dfd24463de87c310a630341fb8417114e393a1ffcc331c960f6469e42cb80b21ccc396862105961a02058c2a90161036e36687148163036c2f5838f0716089c1ff85f30bda0f3402c87330e5a16f45a783c7194a21bc014817701860b6c5ad80b112212d3e2f680db0bd60e3c1c582270be61ccc1c28c3304a22d3c1ff83cd06fa0b2c1378b5b1832090c15542cb80b21ccc396838f06fa116c310826d0d05036e1ff85ed006a036c2b884fb0be60f342f58c3300b21ccc391838f07160e1401783c7055208bc12885f103fe2d3c2a38329059624440d9847913ab27543f343ff8bda00d436683fe81b717b401a86cd01b60ffe91a8e6a81b717b401a86cd1cfa0e5402c85ed0b9e00d43668ca1079a0ffc3108ea1194a10cc1fd88130e961cbc39680db0dfe0c0c11c824305523862652c5eb00b2327c1e381771841036e750839500b216f42dc85b30b5610cc23283fb0052202c1e4885309321984272853f04b238d416a80da994330cc74f4c9f80b20e3c1c58719078d15060d783270a8131e602c8c790e9d324e0e5825098fb1cbc3968c7c9923491c1fb4c8f841a0792643c2d5021d31f637d86fd0a2a0c0c92445f1879a1cc4397881d0be217b45d84c7984ea0f1a344c01d0d112176219885c98ab490c4234c338e5a1cbc30e86fb0dfa30cc2d985ab18da18741cc8c5498ef0b0463ac2a7054131c637e86fb18db0c5429f4a4394860fda4cdc99b1cad31ae02c87330e5a0e3c1be826f04da11543404c6783020232632c0590e661cb4227868084eb0e3c1be8029005e09d262fc20d03cd316612f81e498af18746294c5580b2314e2eb85ce989f48cc11c4843894e1f9a06dc19901b6210a626cd9f0f851d3e61e87330e621cb43a74c378caa30da624c01d00f5311e3a281e6988b10f421c8d609883097412c8d5892db25b411b47c18e661cb43e04c3d8cb21ccc398872d186a195461e4be79ce62f0e72b83d31c791f065f387c1178530fe1c7838b070a0df470792a707a637f25f3c6590e661cb45f1865717cd30e630f804d08561022610c8c30cb221ba4a8c7330e5a254432c8c1d0caa3082619c5d7072e187c4ac4c31804e0b9a60fc569075d306e2ec85ce983337cc7078e1504b2230a60bcc171a7208346934c178416085c7154b2185ea1baa549cb21026e2a4a60ac02f0405304e2848501078530166ad8d5d0b812ffe29d849e97c31fe41d74bd7879a184a5e3c2a305420c0c16091ca977b10e41fb4bbb887222725dac58f08bd2ebe6df8dbd07252ea63848ba7894e2ada5d1c855176e474c21e825d16c608da5d0c417074a2e761fc84a30a2a127a5cbd25104712e4e251849c972317742e7439d8bda0e725c7c4a309352e1629d84a097070ae41514b7f873205a20a0c7410f1605025bec5e3078d2dee35f870096f3494411b4b77890a25825bac2970d592dbe2f08b6e96e7132c1d84b7189020f1a5b7c21f03fd2db61ec89ca96d72edc1fc4b698042478a5b3c2b905461bcc3654a439486204a5b1c3f70c5a19825b0c0171de52d7e3a5885a96bb177c1e34b59805e00a47c74b5189be05cc1e4847f16a12d5600b873c96a30f2425083e115792d1e39e8aad176e219203dc07b002e004c7f5407b9dea006c75e407780f6001403b4b1b893e127426a8abc963347ac0e24b158e021bf41af846c962707ac4d84b1188920f7c1e34b0f8f4a474c11c42c38a2a0b0a57dc3030e052bd61ef83e1157a128424f84db0966170256ec4a3158f27ec1d24865879a2192560c5150976128255ec5290a66170255ac0191fe92ace90d89be956302f40384aad93f60e82555c17502b12a560098740951b1a3c2fc4a858bc20994539c22103fd29460ad81b714a129b63b387c294a748541fb4a4f859207a2521c74b046d26fe10589be9483097411b43ab88720eaa50fc015249d2876219817f0155285e28a83fa941f471c11b4a0984ae07a2503d1c9046d281691482369407090c4dd4a01a4020fda4fec01d002a3c124fdd1f9000127e628a83f893ef095c11b49f387ae)) (q (ReplayFast.packedGroup 6 0x55c2de85b3186610c41b787330e62131c31784751991131e2ed8c33071e0e1412880350e661cc45fd847582ae0e463668e7c85bb0dbc2ed8c3302ae086c2e287330e5e1cb42de85b9071e0e1412886fb0dfa145418182dd0cb211d412182350f8630341c8843907f2105c71c44759c0610e46fe42dd8bb60e141c78c3304a2055c2de85ab08be0dbc399872f0b660b745f28cdb0c5a10c465f42dd8bb60e141c78c3304a2055c2de85ab08be0dbc10d85b308ea18bc16e44758bb60e141c78c3304a2055c2de85ab08be0dbc10d87330b662f8c31482dd88620b721c8c5d307c61f245f3868f179d0dbe61981570436171473a836f0f4231f4619805904a609741558d71004e07fa02ec49900b90dbe6198e9f06de30cc0ab8e750b8a0164397872d0d663a1c0c786fb0dfa38b428a8303005e07fc0a58253086649221b7cc331d3e171402c87310e5e1cb437d86fd0d663a1c24c818f0d8e38b414f8289805e080210dcc331d3a055c73c87330e621cbc2de85b3071e0e142ed8e4f0862105c0308ea10d9a333c664862b04a22f7a0abc15718660e3c1c2884a8427103c03b415786de171410d8c650426055a10dc36f103e084c40d85c500b21ccc396899306de30cc10d828904860e442ed8e1887231acc1b742899036084c3b885ab0b72206c2e284e104a60e441b78c3300b21ccc396868108aa10cc14487370996133426384bd1af208dc3de87c30f7648f43c688490116023443680350c6a11d43cf486d903630cc39b836f0e5a18a423d879f00c20ff424a8bf88f3f345410985c50e5e1cb4391835124e622443cf883b032615542a3896702850a2639685c500b21ccc340843308aa31ac109872f17da0a243148bd907fa1bea144c73117de1cb45f9873317da094c6198d131ae23a7c36a83b3178a1fec0f5928723a62d34045808d04660bac2f7828908f60d4418f926c8723084c40d85c500b21ccc396839110da2354341486d8e5e16e42d584e110da2fc246ac72f07220dbc40d85c50b7216ac63584e117e21f8c24882d50fc22faa1c8c3910bb6174c0a6cc3302990e462e280590e661cb41c8899b0d0631ac2ed85eb186616f42dc83e311aa0f4c61f82431c9523560318c330e621cbc65b85ef172a07ac46a8c5c9337084c6198e9d0486176c70a49938d061dc246ac6d50be33a7c1218e18872317ac399872f0b7a16e41f1832119650dbe109881b0b8a0164399872d1d1a319434086831cb610cc129839106de30cc1c78385047a094411b85d5039e1ef474085f123aa0eba1b7c391103617141098e8d18ca396c6198e870e5e16f42dc836f0bd6176c1f18e411c160f4c1218bd28723206c2e282131d1a319472d8c331d0e1cc42de85b9071e0e141b785eb0bb609441f18e411c1623541e982430c520e4434448d59cb630cc74387330b7a16e41b785eb0bb60f8c7208e0b07a6090c5e747d780c61ccc3978c3718590dbe2e98e80848b20fc31a4215806a18a40314213842617144ce421391aa1454122881b0b8a1cbc39686fd060630cc399872f0e460e3c1c287d70d6637bc68a85d30bb6394c74c82511c321a3c121803517fa08e43e187bb0f1a486c0a28143242e0d442bf832b042608541b747d798661ccc398838f070a3a442e985db1d020944705868f04861f5a46ac5c511a90916619881b0489262e1058102919b30cc2d9838f070a007c01080d702fa094403b488b809a102a43ec0530a72102a437ca6d0119212e2ed8250903717144c547998c5a18ac641471387da0f2234bc25100e11a5612e8a42838310ec06cd24507ed019e619806701621cc43978e4b245a48643618d9b0946006c1d187f517820aa4398872f0d8a0a9c6198e11038e085c69e4067816217ac61987330e5e16f42dc85b300ce10c41f180d90c5a18bc65940d98e661cbc64b862b1935019e2f585bd0b720fac033873101621cbc36280d90f3239aa033c0b10e621cbc36280d90f32070439985bd0b56019c34a86970ca610e422f8c9c8d2f1ccc46580590b9e15dc64b84170c42393a34ac0b10e621cbc3628c33071e0e142f7869517a6324c5ca46958e621cbc3628c33071e0e143148577179a324c5c44577986616f42d9843080cf1ccc398872f19622f4465b86950d1e1a5c3148c9900de019c54589370aaa0cac384887d110a4b1c3288713016e15dc425479998661ccc398872f0b7a16cc3668cb1196e18a42188c9881b330cc396838f070a03646498bd4838302c42f58c330e661cc439785bd0b720e3c1c28e7505521b143618e3d07c6094470182a70946090c0e08bcf072317bc5e842e78c5e08da058c81b0b7a0b9c2d5805907220e642e7862108be02c43cc84bb09421be429d82a50f7e21bc7338e3105aa223a437c3cd071e0df43a7826f03d60364466886e90370b9c5e1479985ce16f42d5805907220e642e7862108be02c439987310b72206c6778cd909d2488c4458e6707ae1e62445c7310e6600d41c7837d0e9e222c137481b85ce01641c883990b9e1884619899307ae35043478d3c8f3310e46a0439185ce02c41e68c330e661cc439785bd0b7216ac27089110c42117c3cc8cef19ea0e4466b86551d3a18a440d47998b7a16ac22f879913352446397872d0b6616ac63848cd8db2488a40dc5ab05ce16e427080b11866016439987310b7a) (q (ReplayFast.packedGroup 6 0x272c70e41d180ba002c02c85cf011e08f411b80af02ee0adc1c2838f186609442de85b90716074411682fd07da230a17ec7c31a72273c17e8d9883a3023c11e82370f7a471402e80590e661cc41c840af856e023c02e8067015e00941b8825303a10e46308820503c9074611e82370f7a47141c7838b070a0df40e88e2b175e07a41648e9883a30e141c78c3304a2017402c87330e621cbc0e84371815e009415b808f047a0164399872d07220aaa0e8c1d10c210b165d784f31d310aae16280b100ba019c15580590e661cc4397872d0b7a16ac22f833d0262205430783cd075e1fec8e98bb704720fec18185150dfd0cf6399872f06de30b2162c05d00ce02c402c87330e621cb421982db0f9218443078205079a0cf4710881505890cf621c83f2855730cc399872d1d26398c155843305b61e82155c05d0e6601646198e2d0e5a201c1c882aa815f0adc047823d0162017461980590e661cc42de85ab071e0df41368461015e026c11b87bd0f8647548e28c0d067a18443078205079a0dc43eb8c4506de0ebc731436f948618a4614433d80ba019c0588c331d261f2492a83f6856f0e141c78c33011e094411e80b100ba00bc013870d00ce397c6b68e9308760adc129925514850ade02e80670b7a16e41f585ab08c202bc74b832112a1078661985f081af230c1de88be81373104451408f81ae023c02e80270052019c154805d00b21ccc398838f071605341128610811f000c004805d00b21ccc398833d03b2077410280d7004e00a40128c310c1e0dbc129809b011e08dc3de91c503c212ec3f1849d135a01d20f0c5b907164a74398872d0b5607842748ad117e62fbc4d38bc501e21b546e541e18582078415b84f686df035c014805d0e6601643988003067a0764618860f079a009401382050e5a0dbc1c884c689ef0e3c1c5838506fa36ac69389e90e85131e2de85ab08be20543e083f39c62371c447810305923a821b7c5bd0b5608dc3de91c506de117c3e0837183ca38c21b7c72d00b21ccc1c8433d867a035c02e80590e661cc41c7838b004e00a403382250c22383a19ec05d00b21ccc39885bd0b720e3c1c580d7004e00a4112861107d6305c1908b4a859726fc0abc01523d5035e001800901ae15dc03a40b19c7a055c1658e7300ba02c400e836f178230cc73a805d0e621cbc36282a704860722165ce3d05961c34701801d00ba1ccc02c87310c1e0f3430882050e5e0cf2175c05d0e310b2e175838f06fa09bc165805d00b21ccc39880671ce60dc430742eb9c4a0164399872d05d6096473c83918c421a0a1b7c05d0e621cbc3fa875707450bae1758e7900ba01643998731071e0e2c1b78e7310fe18421b7cc331cea1ccc398868f006a0e4461a42eb85d6389402e87330e5a0b6c22d84331cae019c4038e7285d735947128257186639d4397872d0f7e0c5415e86fd0582188473c92250f5e474c11b824302af0aa4701409f991a04dc554405d8e5a1cbc2e286fd05d6171402e8157013e35943f689451c49027e17581570e5a171402c873300ba1a0403e868304a630cc73a8e3d071e0df4136809f0866176c18a8e031bae0074121869b13620b546db433982fa01da175c5c50e5a0164399805d0d0210cc341825318f90b7604a8cc8813f1714399872d00b20174341868102ae16f42d58177013e118213ac1391599086e399872f0efd075612184170d1101762e9805d071e0e2c2ed822e812b1cc43978ccf0c562f7a02ec36f00ba025410d868f04ea105c2e98e46812b086c1f9806300ba0dbc34781d505ba1cc4397809505d632fc66783b519861b4c2e98e9885d7055c2bb409587e6018c10d805d0cae07540ab87330e621cbc2de85ab06720bac66f8bb1187632dc23280950fe6253a175c3f302ae30cc39785bd0b660bac2188c9a85d7086c1b7805d0d1e0fcc03186570d22075416e83a702ae13ec26387dd10ea055c619872f0b7a16cc2188b9b05d61b9a263cc330e5e16f42d985ab07b610c465f8c251736119404a803d127901762de81570e5e1ccc1f981d519b61cc4681806306de30cc2d985d30862332c3e686d319e201748dd8417103a391a1f9c2750b7a055c2d98c33086207541b7821b07e618ac314806108eb195c52143f38ba61cb439785c50df6145401a82750b7a055c2d98c33086207541b785db0e661cc41c7838507e618bc3e686cd04a22fea1f9c0350e661cc46648b9907e620248fc86cd1d32394c70c85f3083909d60ab8e7d00bb086c1b781570ba639cc34780350b8a1ccc398872f0e5a1bec37e86b30db61b643668e6f18de017467741d58436055c61987330e5e16f42d9843103aa018423a8655199507562e9821b04ea10cc16e836f082e391c0ea873688eb086c1b785bd02ae16cc6198431098e00d42ed87330e62332423a86cd1c3111d62de81570b6630cc2188733071e0e14128824317b9107600e83a088371e1c41942758436196421982dd06de176c0ab80590e661cbc6888e0308ea018c3eb86550af609d45d683c7079a38f4399872f0b7a055c2d98c330862332c20d841d003a1cc468182eb09ee128c36083a318961fc40df883f0c6513de39787310e66340c031872319d213dc41d88750d9a1b8a39bc059078e09d4610447586de086c0ab8c330b7a16cc2188475098f195448f4475806a) (ReplayFast.packedGroup 6 0x6d40dc89ff11be02044bd4441a4ae211220fc5e7078d10662e485c30c9e192424286ae882716340d143f381fe0ecc1dec77d10010ee628083938b1202521c8c53708150e3e20b83f682ab0d5c2c3815503490e2e8e291d507621b5c0f3438580a21894205437d8a0a1baa1b8c62106df177440643638b32167c2d0834517510cf605480a50b1a042c1ae804f03490c06289830102650c8610785fb18aa079a186c5030a22045217ec6390cce1ab2175c63d0c06258216ec9610d5a17fc310880c858b193409242ab8a6e127a142c69f0bba09d41b1868084eb177434f8684842b15642af849e831f1a7c3254177a47a4af404689bd01fd05ce30e9210806b00d457a414d806a2d42098c03514a104be01a8b1a823f00d455e40e3806a0c32058c0350881026e01a87ea812b00d42e04093806a0e4a02ec9fb074500d601a8625072e01744ac408f881e019e219840880c3486c0e2405b8802173a02cc01d00af1cec1d1403580ae02c401a806718661cc41c7838500b615dc0a6808f0042094402c84170f9a0a146d78df909be090c36c8bee80b3019c02d8577011e0e141c78c330042094400f8035029a01642d985ab06fa0184071818f02fa23340d28077012605ca047c05b00ba1cc439785b90b66007c46940618e661cc416e405b80ce0e54047800f0092019c02e871900b6018420f806680c30e3c61983850f0a16cc033805900b616f42d5846502e614fc1c7837d04e600d42bb814d016204c408f91d10a3a05dc3a7405b80c215dc02d406180ae00d405884171b5d016e02b8061025e371c05885bd0b560e3c1be80491a9a1194139843d04ba308a02bc03518661ccc398872f071e0e1402d8095042a340c3168c0104a20084030805b042a1cc4397809b1686019c1c78035012a1ccc681862d1802017438c837d0092015c13a8273129e35d403f8c3a842b03bc02d8095006a02c420b85b907164a741558d2b0362019c1ca873100b61ccc04a80350c520e3c1c28c330c5e2fec1288021016210642098215011e1c8c08d8123058a2cf42bf83511076224438b800f009209d2162c067072a03bc04a80350162105c04785ab06fa06943bb8d8a856f15fc1a892da85571ccc398872f142a18a450c42a986a21c5a13ac65300b616f42d5838f06fa1194139874e83eb195423a4095855202520f0c77b01f102562de85b3186610c402d803518661ccc398838f070a3324128809480b7026c0c7805a83a315fc1a884be831f16f42d98c33086200d4033839500ba01641c783850e8e0aa48ee85cf01c609440be81d1050a07d437c829f0262063c13a86d503c109d6399872f04e90a1601a86cd0f9909d6631862b18c1088e51380f312b5086e5478b1d026e31fa0fac7330e5e07d410d87991901086e399872f152618ac58f8137152107d65e48a55026e2b320e8c6cd1bdd063e13a8a5482ef1b34748414f94422b4c09d8ac8825f0bac033411f871e0df413985bd0b56119401a80b11aa2379c21e825d12ae1f0208ec08100fe290a071c05d0e621cbc2dc85b302ee234a04dc0ef0b560df40d281a9009e0174398872f0b7216cc03086c50d86038c0bb84b8812f00c43a4406382da0314328879480c3019c1ca808f001d016e2de85b3186600d4218814c806b019c02e8c330e5a16e42d985ab07160e141be8e9f0d661c6474381772432026c3df8de302fa38b404b8dc3034a04bc0c780350d9a1b440a7805b053e254c599403598663a7c3598e8700ba019c38c81770f7e38b404b8dc30b560df40d285b907164864097818f1bc6366c15485b3070a05f41c782510b7a10c468980350db627a469e40358e621cb4391803500c601845a28c03155e286c2398551065606140c18285023e047425f418f8e621cb436c86cf168a03cc50d409780ce016416a809682ef1cbc396853b062a1bfa0a6c21500c104c6399872f02622f6c5fb862917e904c611e87330e5e33f410d409b80ba4772033c17700ce18840c7891080cf026c11181770f7e077c02e80670b7a16ac1c7837d08be09bc23181f5029a0aaa04dc177016216f42d5846103a204c415b81df071e0df4136805d18661ccc397809b100e30a46168e630c560dba15bc0b1188a233c6ba413182ee077c1c7837d04da16f42d5846100ba019c0588c331d261f2409889570679088e0bb87bf009e023c010800f16fe1734488417780ba1ccc02c8731058a183c2de85ab056e11842dc817703ea00840248222858b0adc02e80671c56017403385bd0b56117c230808f00b209ac10180b11cbe10cc1c7838b070a0df417e83f71016475416a82c485fb30cc749925501610ade02e8067056e38ac17e8320867b3a5c6198e93071e0df46b6827304ba0cf2190cc3300ba019c74980b10b7a16e42d9843107c6391c20b832119290bf602e80671cbe02c4399872d0f9210ec16d826b1ad90ade0bb82a903eb017439980590e62249430841d18c4226ba0bbc05d0c31035e26982c9020502be5618b9f0102243a047c05d0e661cb41c7838b06fa0adc057802d02ee00a4047809b05b61d641e092d1045a0b6406b82571ada07d46bc40d79c5607d471a408f815e05dc15b808f047a02c4399872d071e0e2c11b87c30676074469382fd1c5608b406b88c307720b6c4ba8e3085fb30cc716805d00b21ccc398860f079a)))) (q (q (ReplayFast.packedGroup 6 0x76e1a981dd065e076a1dcc47d042a12841dc849e8fd7188c20647e38052028a3eec1bb036e0e0c2df85b5071a10c403b87d504a11f5e13780a08fab06ec0db802100e51f2615c81da8f8314f46e847bf8b6a16fc2d685bb180a0fb468b83d900a91e860dd81b5071a0dec05380a3004e09ba3cfc10f022600b4270479b8d6635da3ccc02501451e5626584cd1b911e1e69983d71cfd1dce0dd81b50d8300a422880a28b3b08140f28dce8b2b34a46fa81ef1c3513de92c81c486d7082c34442119ba60f54690416f803e01ca0b5c3d500a904860da81b90ee5033e0dd81b5036e028405380031491017601380a080af16ec2d685bf0b6a30142528d6680ab06ec0da81b70372004400280030042007c02e88eb11ba240406780cb019224c449186b90d7e1b0449b893905da13fc1958555024201540ad8935027205b46e88d211b9a1e4c02b8787042e1b9a090c1bb036a24040dc88dd036e23ac1c48383071a0dec088893301e6369c68e8dad00ae081410b820b175e13dc6d440cf837601740dc88dd036e23ac00f802100060014008838907060e341bd8d1b1a1a36243ea80cf0b2a015409089310a9e13e40b781bb037223740db88eb035605ac3eb82e904220c8c09282c5862e1d4a0b7c36906d60b140b74595837606d448081b711d6056c49a81391af904860018389003e0e0c1bd838d00421f5468d801100ba36242ca820b0e86081410b8d970bc207fc1298211037606d448081b911ba04840678d0d036e23ac0d580551262153c39e87d723a60c8c0df816f0e9a0dcc1a18232819f06ec0da890103722374088893301e635ea02ec01f019e346c02e803907060e24010838d06f61f546c4801102d516561c18389071a0dec3ea816b837606dc0008aad2436103c3e481c480bb007c0678011036e06e44af805d0a9e033c0b581b9036a25cc0db895f027204dc4ef89ef0dea27d43cc879a82d706e40db895f003e033c008805d0a9e05aa02ec05d1b1105ae06781b9036e257c0b587950ca21e4c413878f0c2e1e7c246801f1afa06d44b98005002212a42ca859d0f4206541b680b68f4306d40db815b0a72363c28a81b912e60204929479f800a06dc0da801f019e35f40ac815b0372257c2dd85b5097227ac2a7816b0f331d3444386f513ea051e1958708819f1e640dc81b512e606dc4af801f0042000c00280110f3e051c0ac89df026e033a0a3c011000a000c010801f0f3e06e40da8973036e257c0a3815b13de04e4067c0cf1b9918e62638da2819f033c3eb41478f3e06e40db895f0f7e051c067c0cf00b9051e1818389071a06e44e2829f0f42369c68e8639040a051c0e382530f4a474c11d463987120e0c1c6837b0372263c10b820b175e18e46d447a1837227340da897301ee27b4000819b24361f0410287d70f4237c41648e168f431e8410047d78002486c0dd81b7155a07243e6c40f0f9308f403b47c1808e071c69147a18b7616b42f384e88f3f34a46fa879f0f421efc6d680010336011c102820b042e386c72185e104020b044f484bb079238dc2698e508f7f06e40db895f036a0444087805513d6033c14f89c48f4306e40da8973036e257c0ac89df026e37423cfc1b9036a25cc0db895f02b627bc09c8dd08f33007c0108003036a06e43cc8d29023600e46d68111021e0b0426384bb1a52046c6d685bb071206dc2da838d1c3608940818a471c6e032c26f84b917191e660088005000600843cc81bb036e1d240008aad0fea486c20783a300ee033411e81c88f330e240dd81b5036e0e340dc8d23023600e46d3810f0f3228ac523822503d602843cf8a5e8f3306e40da8d230236369c0878039071206ec1c680c90f322d94575822503d60284603879f80fe354a3ccc1b9036a043c1c481b7071a131c14f822502b22e0455d81371b991e168fc921b074603340e340578196032402b40558b7616d402a477f85824a523bec75b0e711dc61ec83d31a591d86215804d073e1bd4205475986161bf2054c2f705de0802053c0a7001202a23a7c30901251d1e2e88b908e7710ec44e4737887e4882275c28b08f61082093c2ed09fe049c41480b889cf13ac2d384e6832f01fc1a681968e670e5c2b2870f08611cc6178828f03d608b2397c2ed0dc5164e2c981a88aef15dc152929306ae069c26e872e8aef0d742bb81a70e5f161c250472d8b921c8e101820105420a941aa828f05ee0ad404947198a1214041e4470d882e11c2369c35f0b161c82358c05108a21022340c6210d09199e3588b7112c119662f3802f083e052c28183ec8c9b009c2f289b68c971784309463d8c46115420442d780560b5c10140c38912030a31cc5e1040118be340868b052625822d5c5810b55186650083a48c2b1404274441f805e107a2ffc0270bca09ac10145f3805e052a2f8c7610fe917361ea83a0808301fc02045c18bce30522dec11b008d110622085fa8b73183411745b38a6e12821dec3bd01f916ae28180b08b4310f41fd432f85e20cba2bbc35d021616340d44551887a0fec944808c865f0a54197809289f7087c27bc5e10c29131e0da81b9190d11d60118473836e06e47fd41f9894a0e920f7c20b03ca2acc3d540af837625040da8905010a247423180f103de03bc2dd83890b7e0dec16c81eb03ee07e4057814b007e0f9449944638376) (ReplayFast.packedGroup 6 0x11ec145872b0ae6223c0d584ff02ca20ec3f285a30fa2219c30b875504c210840cb80b90bde03c40f380330e8905960db88a90b7606ec0da85bf0a8e2a0c1b886ed030a178c33c80a71ad617b40b241898b5a0dec3904183813e16b41bd81830e41061e04f888f09fe0bb40dd81b7027223a423d872b0ae61b8a0c1c1bb036e04e447488a90ae6223c32986750cf619fc53c8081030a060c1138890830713fc0c14185836e22a42a38543150611dc53d4183837606dc474847b05161cac2dd81ab0b7e20ec3f2886724ca108422185eb0bda0e9c0b2c3eb14e9036e0dd81b7013e04e447488a9111e06d41b68351030e060c1a68349016a2974535814f044e29fc448847b024e00e40f58a44813f036c46385bf071a027c64481298d5a0dc44b041258afe0aa204fc1b901b6279404f8c8b09fe0bb40c281b714fa06ec49681b5160a06ac1c1838d051611ec094812506460c9c0b28c431796218c01c8c93170d04a646381b913ca06ec49681b5160a06dc1a8818703060d341a480b5024e304462888cd00721cc45c34125825211ec14584bf06e6059c0348783018a060409241298516062c0c4837300d2031204fc18501b6231c0dc89e5036e06ec49681b5160a0bf409482e905ca2e1c6218609044e322405a847b0afe06e44f281b714fa06d458281ab0d721adc642809f0a9e13e44ea418581b6231c0da8b05036e16fc1c6872b0e4a1c9c64480b5013e1bb435689610cd22032094c0db062e0bf409481b913ca06dc53e81bb125a06d458281ab06e62adc3c184a7030a2e1c01c84ab058a32120c2c0db062e0bf409481bb125a18240c2847b19110c5e46381b5160a06dc1a8828285fb06dc06d8a7d036a2c14191832b18861adc04f4185837227940db8a7d036a2c140d58373156e1e0c25382c5190a153c27c80cb097e061409242c58d6a027c2aa8708825306ec496828705162e1c3048c8881b706ec0da81ab0dca036c09b831d120e04a42cf859909f213f427f8b2f162e2cdc16282fd062e2694143828b158a15f459a4317836a0b9435c8aec85fb06d444486b50b710b160da88b9036e0d14141c227016904a60da80db026e06ec48388b9063a1b940db8129158a00e414382e9050602d41628b3508f6089c4398b36858b06ec0da8907035616fc1c686ad0cda053c59280a715c211bc3c083411a161cd2141c6e505d206ec0da8137120e0a1c01c831d035616fc1c68725068a26941b9889300d202ec2cb847b0e2e2cd432986ac825306d406d81370dca04a417682e5166e2bb40da81371172089c35b86fe844f16ec2d6838906f6086e41986ea8253036c09b81b5117206dc0948341067e0d145708af7016a07ae0f5821b044e19d43804227871a0dec137421b8b5a0dec37688cd044e1c820a7c5bf071a19bc356412981b604dc0dd81b5120e06dc2df838d02520a0c13f828b029e2b8459a82fd0d5a19bc381412981b604dc0da812915da1b940dd890703560b1418e8753062e0dcc034831b0e9a269441588890c021afc597854f050104a60d580db026e0b1418e8753062e1b94064821b02510a060658129050212b40198aac8c03036c18e8137036a21fc2dcc709167115f62df838d0c16258218dc03b08f202ea162c1b50e561ca459a8609166d086e0da80db026e06ec48388b90dca16fc1c6803b162e086c39582dd1669086e06d81b5026e1b940dd890700762c5c06488b9063a16ec0d581b70b7e16d41b9874d0502086c1f684310c0a1804156c6250b9d036e3728389037606d40d581b7071a06e451a88f30686230c55480db0d6e1ad453480e9153a0c6417280cd09f234341628a4d0c122a941458753062e487c09482ad007606f42dc8a88858b00e414382c50251036e0db88c3155206d451a8343037623cc37285bf071a2a9c17684ff0c222584552828b08f6036c376857d06360c6452c8a690f9e293401c88738bde1b9c439865101751f3e1c1838d192515f60db81bb11e60a2c27f82ed0e5206ac4d289a910ee185c3e786e70e5e17b42f78a89115606dc0da8a350b7616fc2be8579153246e454f48ab8b5a0dec3908653036e29340dd88f3051606d451a88ab07121b44538822714ca065c03f826101de077c16c422787120e3433d81eb24ce089a06dc1b7037623cc1c685bf0dca2a9c17684ff0c222584552828b0e5206d451a8343035602d42bf8305134a224c06d4611836e2a9c3948383036a28d41a181bb11e622ac0d585bf071a17ac1b885d30dce1ab443b8aa50516269418d831914b229a446687030b92324c30848cd8b5a0dec41948c38e0a1bfc38285ad06f61c8445fc6210e011b8e0d586e2914706ec0da88ff05162c1a448c1b5036e2c2409c8a80911f06d40db81b912ba04e44b846e3907621d4371487f826e155459c46e5836a06dc0dc897d026e259220dc72905da13fc20d86e48c1316fc1c6860912c11cd605c86510e6921be40083ae8d2f0e341c181b703761a5a2aec55d02f90c2618482a28e27207438940df85f2037c436c50d0265212e12e866090670dc43904829821616340d2481f83da16ac5be481d879211fc0a5481ba45608e240ac86f047511f6205847d0819201e30e870f0e011fce1ec8217138217e43f6c8390f4519ae33584810d5d173600b85cc8d3b10f4929432f8b4e16a40a5869d0789)) (q (ReplayFast.packedGroup 6 0x195c04c896b01722b6435b8ae50d9a106a04cc38d06f609cc066838d06f6026206bcde5036a0e341bd8b3b0cae19545708b25013309cc04c87dc816b094c0dd81b5086602d2034c1b5036e057401c8de101ae049c388806904a6053c593867f1bca036c38286630e02216442d8625181a1d2c6ea82e707ed01a609380d7013e00e40da81b702ba06e409d862100d2051c4bf88bb164e2cfc33c80e8828f06d42df838d12c219b445b83708277049c06b8039036a06dc0ae85ad037616fc1c686ad164e036c38287010c4a2ed423280290275036e6f08de503761c440db80db0cb9049e06b8039036a06dc0ae87030dfe189438281268277012405041279baa37840938129882e3742093c3f724c6202206bc09f007206d40db815d0b7e0e341bd843301ae049c0b286ad1bca2d0432d8ae3019a09ca093c433037606d42df838d024e1ab44b0814f014e353c0dd81b50252020c44a8370825322bc1b84127886606ec0da8909167e1bb40938ae3016b029c05a4127836a2cfc45d81b912fe1c446f081b704a6049c6f2867b01d3051c23b8aef01d203246be4127837606dc32f80db90a2212431887cd0c65035e2198039036a06dc0ae870500d2379438086251baa10f46a780cd80921e8204fc1b5036e16fc1c688a5013e04a451b409f836a06dc0ae80391bc2027c6f280cd147618a43158a2d14421bfc38086251baa017c06b8433087a1e846a740d78b5a06ec0da81b70b7e28bc5218bb508ca094c01480a0819b06d40db815d0072378404f8de50d1e377c0dd88e108f60a2c45281b912aa28d45148d0f0356233451e83450ae202e451286b70d7e28e451884ff0d9a1cfa05cc31905ca1f7a04fc1b7037606d4470803902ba01a451d8165013e19ec33c8a23014e28bc05ac0831a9d027e31081b7036a22940dc8955028e11dc5128a3101d203346be40698e0a22fa01cc06902ca01a432980db036e027c01c813d037606d409d88e1017228dc23d872b114a06ac05a80d7024e13ac433883b0a8e150c51d8a310dda11da093c09f007204f409d81b7036a02e451b85eb036e06d42dd83890dd628e42f68a2b0b7616fc1f640d7836e06ec0da88e108f60a2c0dc89550b760e242ee85e30bca19ec33c86eb1446029c5178a39010635dc6af8d6b1aae17b42f7838b01ae1ce4019812680d316b41bd872100d2172438140b5836e06d445281b912aa13fc1138a3880d3036c0db809f007204f40dd81b50276238405c8a3708f60a2c39588a5037225540d580691476151c18f8709110e20ec27c84ff146228e435c8227144a02d4172836280d3036c0db809f007204f40dd81b50276238405c8a3708f60a2c39588a5037225540d580690d6e1afc35e8a391462173c17684ff0a861bb441d80b5068a0c141b9406981b606dc04f8039027a06ec0da813b11c202e451b828b0e5606e44aa81ab071a0dec512831905ca062405a834506e6269403488930e2e195c511827300fa031206dc09f036e06d42d6837b0ae202d439081b7013e00e409d813d036a15bc5178571016a229433c80db063e0c6451d8a25028f1af493e40db8072027c09e813b036a06dc2b880b50ade28bc33f8a230682194c0dc8955114a15b4519822714720bb40dd88e1017228dc23d828b0b7606ac2df926d0bd617b48dc8a2a817300e40da809f027a04ec0db88a501b500e60dd81b50b7e0e3405c88b111fe00e423d8479160e0b7457e4039836a02e404f888f036e28a401c889109fe051c2a481ab030602d42b8883b10ea1b3439741838b5a0dec3908147013e223c01c889109fe06d40db80b9145215240d58185107621d417685bf071a060c4b085eb0dcd060e0da80b9028e027c4478039112213fc0db8a290a9206ac0c285a30eaa06ec47f85bb0b7e228c0c1831b07da2bf20c2c09f007222440da80b9116215b428d856f16062bfc0788b07030a06243398679030e06d41da844f15fa17b473841878b7616b4270870108ee127a0c2c5ad06f61c840c1c0b9036a22c41b840f18b7e0e3433686ac8073051c0da80b91162027c0db8183007203c42b88282828f06d405c88b1036e16fc1c6872b0e4a2c1c05a88cd12c100e60da80b9036e22c404f888f0b760e2427e8afd044e02d43758147114606d45838183037623fc1c6837b0bd6183455c803905d202ec3b680690f6e219c10c842103be194c32b826f15b5051e2df838d028d060e0da81bb11fe16fc1c6847b08f22c1c57e81478c0e2582078c09f036a06dc05c8a290a9206ec47f888f035616fc1c6883b0fce168c443926f104a1d5419a80f1160e2584304860715722bf4143831a81e3027c0da81b7017228a42a481bb11fe223c14581b5037623fc0db8a29028e2c2c35a86b716022ba4172832306360a0205cc09f111e06ec0da81ab036e06e409c857311d202e405a872501e229fc23d81830e0618940c288910d6a1adc53d8a6701d2150c27c80cd0fce363c412851d095106162da80b90e0618940db809f027216fc0c281b7013e04e40788a7f036a02e405a86cd030d06162a2843114ed060e05c86fe82cb188438140f1836e027c09c88a901b716fc1c68128817306dc04f8139115216fc1c680b9025229fa05cc0db036e027c09c88a90b7616b41c4837b0306062405c821b112102e632981bb036e04e44748a5d00fe) (q (ReplayFast.packedGroup 6 0xdce1aa85c086630cc40be436d89aa1c6424e4369881a11f41c9436386aa080a1a2c587034503960dc81b701c90d0e26a83e1027507f612981fc849f093c1248092867f14741fc4335889e103440f840886470b54150431d84b2323a18dc30305450c662ab855f08150c5e1e983b0860f007c07543058fee0ec217ec6f709410bb629b82eb83160ee420642e78aae0252172c51d24190b7649783a2858b08341e98058856f103c4c042a987aa082c02c428b88520252142c5ab08190a0e28383c2850310cc61c427581ca12c40764261879a2ab2115c259178d074639281d081931cac06440d78366035a114c3530e9d086e0d682b68423154c2a0414d8bbe0532098c04b026107d62f1868083d718743b041db803a1e120ecc5db03b506ae2e28b6680c70a2c03140cf809a033a0cbc22b070e08a20c9c61b04e9064630d8284831718941c841898baa13ea0c3c48705d506162f18b10830715541e540e18bb203820b2c35d10510486016812082bb01443b9414f8bce17ca0a3c3650b2504ee2f383fe8253005c1ec83a2816f0e54952409187a61072031c47b016e024403141238bca00ac1328202823b134c1d840f1851a09b2070c021049a076206dc5ad06f6177439040d7851611ec07040c988f613bc28f40c58c36314a05ac1b50372000c0884039900e00e203fc1bb036a2c944a1807f184d027e30d869f0bba1a0a04cc61b0e8d025e1c6837b04da1794139406385161a6202ec61f009a10ac20540398b7e16d40db81bb00ba08f403b81b502ba00e46f082431b9a0084038804d1c02012403485ad012e02640db805d047a06ec0da815d007237841218dcd004201c40268dd500ee103c1fb880b247a01246a78063125608c40454097836a06dc0ae803900ba08f40dd8de10486373401080710092353c2df85b500ee01347008dd500d210f421d8de5055e374a02ec383071a025c1288039036a06dc0ae805d1bc2103c3ea804d0252375204cc4650c4203240b2405d80c606dc0dd805d125224ec04c88ec80d316fc2da83970861017604b805f07060e34128809f016a01742d6837b0c4a1034390862500c606ec44d867924cd017604f80b500c606ec44d809700be0e0c1c68251036a06dc0ae803900d216fc2da8dd51c020fe4409874b046e094c02e8de50c4203146a780851286032633c85ce818b06d40dd80a1057e009c942405d84a606ec0da80cd04b2353c02e8dce816b018c01c81b5036e05740dd85bf071a0594381894b0d5a379431280c51291027e04b8383071a094403181b5036e057401c809f016903160fa8dd4816b06ec0db88e90372236c23a8d7d01920ae4490409f80d215cc04b805f07060e341288063007206d40db815d016a37543128703081a3744078809f0a920c740b68525105a1e3a04fcdd5072e0d0c2b981bb036e027c47a80c50a4a20bc3ed8306818b37840dd81b70a8e150c47c863711e2213435a88cd067623dc1ce8dde816b16fc2da83ef0861027e0dd81b706320ae4473409980d20d0c01c8549063a1f640b6409780c600e40db80690b7616b40dd81b911b2244c48b88e3068615cc2a4831d02da1e3c30b882d0326148c07780f3091a139448a406380c6103c0dd81b707060e3403b8b8304a1018e0da81b702ba00e46f08069037616fc2da8063047a090c6e6802100ee01c40048049009a353c6ea8e0100fe02040ec83f71016204c8e28d210b3a025c31c4063807206d40db815d00d2378404c8dd5023a353c0248d21023a353c0dd81b500c60fe4405881323aa47143a5823704a602d405082bf0052009c6d18dd31b9e0ebc1d9803d01ee079a031c09f023a343c2b986370c6a151c031409f909a213c606874b07ee02d411b4063835606dc0dc847b018a1da43288617106a06440ca812306d20d0c031895c813302640da81b702ba00e46f0806901ae017c6e88d21002e036c2b9813b07de01f43b98dd30b9a1fc441f86370c6a027c0628755105d036e01c81b5036e05746908de101ae374404c805f00d216ec2df80db1a9e1dcc6e9821107ca173454487f1107e18dc31a855500c60c7463d40db802e036a06bc1b5036e057401c8069037606d40db804d00e2004406b86c10277353c06dc07f16f1035e6e885bb0b7e084405cc3e500a9027e2a38524813300e40da81b702ba01a40dd81b707060e3403b82510faa01240268d4f023a3752034c039036a06dc0ae80690132027c06b839703121bb46f081bb036e0dc405c823d04863734026802100e102e62dd83890dd60e5c05c92670cf201343f540b99bbe06d41c1838d04a22b542f680b91595035e04f8099036a06dc0ae80391bc20e0c6ea818901ae0e3406d8251025221c46e986ed036a16fc09d92670e6622d209dc1bb036a179433d86791b9e029c6a78127887603a612b8a4281b716d40dd81b70b7e10c403b40d7847a090c6e685db00420ae40ee40cd887a1a5205cc5bb0b7e0134206844f07c5027e45f8189013301a401c81b5036e05740b287031bca189404f8b0d0cae026456d409f836a06dc0ae80391bc201a40b28de50d1e377c38186250dfe027c0dd838d06f60c7406b85490172242c066827300fa018a066c1b507060e34573825d04b208c46a78dcf15ae009c5b78250817315246f08de50d1e1a4c3488d0f036a06ac0dc83450ae2) (ReplayFast.packedGroup 6 0x49a4151495f859e0be4087495d8d160b6c2ee896092b705644acc35d0549164605085910149255e01582d503f5254e00182b9054207660ec82a283b7006c0cd820b03b6011a4a8c5e308ae27824a7c11b0026034a489c5d112250bae2e482ea86d314041b4494b87ae2f824a4c43900c5251617782f50d89250e12b825d2285250635991b4927b1acc7e7493b8ba224da49cc5df1019027604e81608e570f544c546098bc61822275c01b09d503260d980c881af1cac06b421b8e4a086a0a6c02d029924de1cb82ac8b7b004c2de42ed8c4a0bb23dfc5eb0f7d1f6e02987da8ce7014c33944c78056131a49ac01b249d14460dc81b701ce3612141c511050502c61f080b09267023428a830302fe0582498c39523e524b602683348ccf0a6c333492b8c3a175c05b49298b4e14fa492c70f0df5248e497812890530f344144921841a23520f6c44f03d9247e1cb85e1122f189440644298c4a384c21447eb8a2a1faa142c05108a200a414247c7872e1f1a234c45108d11dce0288772922b1c3c94d49138d3e183a03cc30307d601e2488c6470cd21bea476d1d5238a0ebc47681e48fb718943ed46738c4a19ca1e5c2a70795243e1648a08921717948d1410387a6083408149098582230a482c70f0c8d23fe907873891f31c3c40386fd083223de1bc846c91eb12241f648f38d3e184a476c20517ad20be00d882e91d710ac32748e9802e3c0a44ac4a311291826304869f1155239e3a2922491631c3c458880691c71d1450448e18e1e1b2a0bbc18102ed237608d80fc91b7005c92748d98302051246ac3670389234e59086c8919f1c8437d439d873a0712466c20d188d231e12c884c90cb1fd440988649187060445cc8b90e8122fe1608112850b0f1c142814a917706043c1874091731dec07f48b78c4a103245ac6b3221d0a160ae8451050a1ac22f8c01b07b2083c09485f10b79219620b886491631bec457c3590e4122ae22d826b03e922a636586c3114b0bec1be48a38c4a10a219ac6230669219643283a091370f341e24895854e1b2a449c2391123474c5aa488f8e8a293a43fc43d106521ee92891be8f03176c3c048778a3a105c9014875894a04a4439c9e70fe91166106845890df494491d4867802e218e1ec8aac8c6b497431a442f885a10ba428c7e50c7121361218236900b0e3c9008bbe8f2720143c9484987b2046c10b81a09067097434d482f87b216f2416c5d70ba63f12415c7ed1519126e04a811f0966126a3f2c4170fc920a6207841c904b097411d47d18bae1f4222cc74518b1112e22c844b0129207e21e91868fcf174c8c147e586763034432841c8fb714f420547d98bae44ea3e8c5d323111f3e35990a68f9b1acc84b478f8d663dd2122c245074911be1218784885310a429a852d08dd1e1612e8b788c1321ac22d826b0bfe1934304833c8f071e2c0a24429881a10a4205477382ba1dca0b2c165015516ae20685ab08111e062e991008b570ff420f85ab029d1dce3588451083e0a140a7476d841e07923b4c43b24a51d86359905c8ebf083458c4755887648223a7c6b322c51d361e984ee8e8f175c895473f8bae42c239bc43b0d351cd62e9915c8d6f175c35b46058bb61812399c5db0ba64242360c5db0d811cc62eb87308e5f175c39744ab87a612aa35bc5db0d6d1cc62e9907a8e5f174c8a247178bae174c8d247118bae174c80d46ed8ba6175c8cd46e790262ef2372c74910021cda371c3d315591b062e9910a8d7b174c86246b78ba6446233cc1810cf11ad62ed85d722251a662ed90f28d2b174c83945918b220692349c5d30bae4352348c5d3219913de10684f7191d1a0e2078ac68d030a5c4b0459f87a6167a33fd08900323f7233dc40f15b919e626980fe8ceb007400d8fe88ce714f420645f387aa17ca337c0150ae119b6121881a8cc7006c7f946578032403232ac7490c6518e612187a70f8621ec90b4067881e019c1d7463387a620043fa83af011e0242318c4af093518b6121862ba49e1f0c4fb46298866227230bc43f113918462e985d722d9183616083f28c130a642f746058ba640f2300c4a5158d17ce60f85cc8bdf07fc10182f1045d17b61ec82170d110e761ce86348bb31e9c0e445b98d663c7a2d1c4f916d9167e25283a289d70f5425284ea8b3b0f541d745998a3a494a2cbd0cf13923ba22c9c74907aa21ba122c2450fe115f61e98be08ae347ac4e4456f8d6645622b3c68f04861fca2a9c4a5003a085c08d83d9025217c40234547802a0064760454380320f5c10b85bc8a8313341d9452584b22de2291c6b3220d147e4fd812889f70d840d244f9882e2dac3f8421d8a3a087424b44ef8ff212aa275c3a30ad212aa25fcf9d09631acc7d244ad87a6486c8fc8837242e024431685f8895713341d8417d859a080a03ac4cb076501c603880750ace05f2217c42f0129129e1e684bb027511ee03185f888df01341458095088a1022221c417168d10a6226828a884b0ccc128442187a6210220dc24323d101661ec821700b10ffe0db81bb00e10fae0b1814287c71d7c3d343cb840a071a1dcc01d041a0f4c0e3899f076107460d681d0876b072431b839d907e1e921c9c99f075d05ee0bd807886630f54556415182a20cc21c8c35301250a2e212828a87170f541d8437386a60dca1b6c5c306d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0672a8d630b5a16fc23085bb071a0dec1f28d3107aa03a41b88272855b061c1c6838304a208f42dd85bf002200140018007055a0f0427b851107ca05ac72a44f7800e0e341c18005055a13ac28a823d04a2061c00880030782026427b85118bbe05ca27bc003000a16ec2d681bb036a16fc1f2845f00aa028c1ea8d5f1cca097421e8c4d046d13ae1c6838304a202642d684ea878302646918d311a7e0f0427b81c90f4e1e9460691d311220fea27bc0990b5a0a9c151830304721f0c60683fb0a2a13ae30e88b0878306ec0da8433087a028c68b42ad871a0e0c00f8011030e094411e85bb0b7e0fb402a863f055a0f64691875f12563492156c23d1c1a34dc6cb82ad047a0a9c151830311250ab60e489350f4d09361c683830bae09420fac25709ed061e0fc838d0706094411e8df51c760934004800d009601246e88d5b0c3a0ab401c830304721ef48ea91c5030e147471f84a10976175c2e788311c6e02dc2ef85e31c36390c18e8e4c830f08f411c87c3181a1e346ad838d06f623641fd8dad086610f421d84c71c9a38dc07885e3078e07d40c385ce855b187471d85150bae37d415680151a510ab631587691c3602dc71b424d837606dc03980110006001c2eb861d049a00e41818b96849b38ec28a81bb036a093471b87690e7a356c5db885f014509360dd81b5071a0dec05b85cf1c36178c315826f0142356a0fcc05f1bea34a400a81f8846b0e0c1c6842b04a107e602f823d081e38ec3a4924f10261f0c4e341f7887e0eca0e9c1bb036a1e620a9c5ad0b7e177c2ee8466824f1e6c6b340e9837606d40a9406d89d21272034c45504dd017e074812700be09343ee862500d201b411e840f03a607dc20684a1001e0ae41e082a1021a27120fbc24d0a6e1f720e9c1d308e60dac0fb8e270c56359a0fbc7490e7a1fd48e981f907120e0c1c6837b1a8e27dc3a141d38fba06ec0da81d308aa029c129847306d62de20e9c7dd02ba16ec0dd81b50b6a0e341bd826f057e033c01c830308ea0dac25c81d3046a07dc12c8e1f0a2234942758da8846b399469f8d9d09d637120fbd2510469074e713887b1d11049e02f80e9049a1f7403687c7024e03a4126806900da017c3ee8097001e07dc15681d30541049e074805f049a1f7431281270bce00bc0ff81cf016d049e074805f049a1f7431285db024d18fe3b88d3707aa39721b5c0170036346a093c5bf01d2093403481270ec6259a093c5bf0b760f9403485ad06f61d8c233863b0b9e178439081270c7e35ac69b8e5d087e0f541b5463f8b7e16ec1f287710d1e1d9460e865b196918ee2df85ad08ce16ec1f281bb036a399469f8d7307aa054e0a9836b12320214480436b837606d435d41278b7e16b423385bb07ca35bc69d8e611d360f5421f876481d303a42078383071a0944215863b0c8618fc1b540e9847a103c2d685bf0b6a0fbc2188627049a18ec32186450c7e017c07480b7024e37ec44b89eb1aa6118421d8a4304a6179434248978b5a06ec0da85bf004e0284051826b08bd049e05b81bb036a049c2e5800b13ca225c13580a0912f194c2df85bb07ca002c2e583ef0b5a06ec0da84610d0a094c4fa861313f622cc44b88cb1192020403149fb8ee2290c6b5843b1cb927d600e8b1293cb0fbc2d685bf071a0dec22f87a104e607fc10292170f4e1e9460691d3138f0fe4448c2390eaf14541818038824f00742dd83890b9e17843758757158d03a62da85bf07de017c218863f0c8a190c31d824d047a103c1bd89e5112203c40938433138e37c40748d52938f08f400e83f71012486c8fc81c9112a0e92093c5bb0712064c34285e30dd6049c00e89c704720c0c01c85150eae480a4e3c01d0f861eec19d921b074a072425189c6824f37c46a981271bf522462da85bf07de10c4126823d037606d44fa80a704a627ec6918891046d27ee00e8b7893eb103c2df85b507de10c4126805f13ca116c219840f13ea348c6fd83d501b127d6219840f003a27be8f083f693cb0fbc2d681bb036a16fc1c6837b04de279405080a70052117a4f2c23d13ca27ae70980cd1aa527964f280cd1a7e38bc4df922913ed27966b98d171aae07be12c81ee93c31a246b98d5713ab096421c8a428d1310ec0668a4304ae38ba1b5c23d1bfe0dac05b8d310b7616fc1f28e5507aa1a2410282170c9639c21b5cd311bfe0e241c682251c460dac1e683d907aa39c44ea8e5483e707cc15049df8572176c364495986ae25624eac5df0c252716250849f0a02162427449bd8dd60df4285849c840308041478202936f00bc13281ff053607d2236c72108da162c25045078a0e143424e49b18a0646e24d7cf8d1f2a10e47c545618396073c365435d8a02158404a41a386ba04540d149a9834a069c012811485b70a4416d49a78b861724323499d86a60b620ecc2b903b1266e25d849c932712d4073498f8966127a083c2f3020d0d3600e857c82f701341ff8095051605ea0cac34d03290e4617783908e47172c0058722931709640f242d78e1e187440386fd0b0a155c29f426984d20b5a31ac635046d25fe2ef85ce820f141c083497b93d22a541608775054225d6153894e92e30054105925a86d300ac087431986320da20ebc2b903ad25ae06f811292bf0b34015895f0541259e31f8b7483af176c0eb4965854a) (ReplayFast.packedGroup 6 0xb042dd84c70b6a007c01084b9099e0e341c4822500220dec136852508c6364c703820b0b36095c6b3459b836e06e45ab8987019628fa292cd3308c71acc4718d76821b1acc0c38d7681d30e341bd84c704da039c1cb85bb0b5a06ec0da81b70b7e06e43cf804d00e6003c0e983fd005a043470d8d5b1a520f94231825701d200ec48e40e78b5a06d40db85b501ce13de29f804b03e1133e71386b31c65072e73686b31cf5039e26381b5037204840738e551c46072c0da84c70242039c71180330372358c26784bb09ee043c1608a090f66495c72a8d31071638ea27bc033001213ae00183fe899f06d40dc84ea81cf04841cc8033098e16ec0dd81b5036e16fc2da838d06f6039c03b804908620ffc15f83e504de015404c80c68397009408782c1022212ec0248025037606d415f81cb0145039e09081b50066131c28a81b901ce133c70f8755097613ae05a811100120ffa267c515037606dc23a821307f111d64058813238a0f063a582ad941249dc91d40e7806614546ad81bb036e06e403b840f07f2202440991f9049a351c23a801f01ce354c2518980849b006c3a442339c3e061e0c3923a843f00740e341f9881e480a0b5c5bb0b7e0e9c0b541d3837606dc1ff805f00e505ae1f2816a839f00cc03b41cda4f6022a06dc01523dd036621c80d8815f374428e8e3a80ff1be44064033806601fc06d80af00fe00cc0248896815f009c1ca8b6880ff02bc03f8033005e179c1c6837b03fe09cc43880da80ff00cc05785e7005e0e5406d85ad0b7e07340e7821f001e01fc2328658815f00cc26380db08ea074c0578d1d1a9636d46bd8db11b7210ec0098795113902be06d84750066131c0e985bb0b5a13a42df846103f202bc6a186b31a6502be1198475049a363c6a3843b015d0936119877f13d108ce26684d31d1d07e66968d5f1cd2363472c811b099e118a0e9c5bb0066131c2d684e901b6128401083990066036c2ed87c905720a8c0f986f90b9d031e063863f1c6d02be0578031113901fe006927c8067036c019847500fe00340028389071a1f241b8822c818f18fc72183d71a5102061c4838d045901fe019807f047a002404081b50372031c08881d30976388c7178e1f106209744b640c7837606d42d685bf08be0e341bd826f014e02040fc80c70466095c12e8e2e846706ec0da81b9046e26cc48d8adf0f7a47541d783b3007603cc68e40c7871a0dec13781b70372399412e8d8d14c226cc063878483f307e472a84f71cc907e621d843f1ced074e0da81b9021e0b044fb8187a38e2822040c1bb036a16b42df845f071a0dec13780a71aae13ac6b9403380fe16ec2d681bb036a06e40198081030e009415f81d30cee19f408881f909c1061e0c3837b07060e341c480db08ea1d0c11e8233060608e43e189cf1a4908ce1bd8964830f01fc06d823d06f6061c23a8d8d04661f0c11c830312c908ce4e78d2c830f08cc00580030066036c1c4838d0c42061c2ee822d0f9108ce0408033047a06ec0da80a10146094c33e8671086619dc12680390606061c2e3839904661ef48ea88ed07660ebc3ca8786849b16b42da824d03f214fa126c1b5036e056412681f98732061a0e5c25310b904e60da81b923aa47141d981e9097622fa040c0811ac6388c12b823d046e02046b18e2304ae01fc2d685bf08c20dec07880330f7a47140f28d31041e39c40c987dc8103036c0fc80db00fe0dec07885ad0b7e118404081390a2a0fe440984751a8e279c68b4139847a00e418182390f86036c23a83c11a8d020611e81bb036a06dc0e5843b1c3e27dc12b87c3181a020447e88e503f20fe428a813902b6374a040c257087606d40db81b90b360204511862b018e11d46c641cb847a072c0fc8a4307ee095c4058e1f23aa06d40dc859b075e00ec69241cb847a06ec0da81b71236240c4778257039607e620787d4839706d40db8d95060604dc0ac8dce806716b42df807f08be1e841c6837b04de036c11e81bb036e0084039840f0066399473b86891ae500ce2d685bf08be00cc06689e11abd00ce0dd81b91caa388c6b1843f04be18ac4d9891b006634c203fc1bb036a0e341bd807f005201240fc87d680ff01fc06d823d055a08140e781cb055e0a847178d73058227dc12b91ff0f790abe1ca82ae855b036c01087c883f306ec0da845b0fc501fe1568049047a01fc06d847503f10ab611e807f01b611d4156838d06f6194c13781bb036a02840fc44eb9a8e096411b87c30783273c68b42ad805207e668b8d571a8e004c292418781b6306c3ee407f830e16b42df865300fa11941c6837b04de08f40da81b9005a048408782c103f20a8c181824d00fe0c5412e82ad03d21ebc8e98232855b388c713851d1b9d09362d685b518d907e6160825d047a08dc3de87c3238a303414f92250072388c28a85a0830f0dec06d838905b24a5206dc18703f20e341c18251047a06ec0db824d055a01cc00680490c3a173c06d80970c4e16ec2d68389037616fc1c6822f07da0f0431f846101d2354c68b8d631ad6357c3f98217121a25245c543c18b7e0e342f186af0e1e269a03fc1bb036a1e4403f40db871a0e0c0fc81bb036e0ab40398049001a094430e824d0b9e025c0c3823d013213ac06d85150e1e1bf418185df078218ec27b8d9107f513de21c843d1abd)) (q (ReplayFast.packedGroup 6 0x39240268097036a06e41ff801f004236246fa8d290236090c4b4407380aa103c4f7403180e6356c02a80310066119c2198e3b0202103c0a9403180e6356c0248101006238fc0ae8e3702de189420680b5094105be01885371c7d01ce08080311c7e01f40b781d700e505be0808055081e483471d41018106362400880311c7e06dc0dc899280e7072c1818537007100c62dd85ad036a16fc018810100e600cc0c4816f026237420c4c097037606dc3e983ff1ba2012420c416f812e040403981811ab601240188e3b00aa103c0dd81b50022000c051843302a747841fa41018b6a00c424685ad036a06dc27b4073891a01cc072c01f01c900c60188d2880e706dc0da8a35037225f42dd85b51b1212e40658b2e8063040403985bb0b5a06d42df81311ab600e41818097037606d46e881cb030200c4483410180e6123404b80690b7616b40dd85bf0372057471b84e3099a251c5068d2907ca00ec653407380e600446948015002637d42398d88819f0134008805508561a5c2398d890107004c694407380aa0ff4200842b009a0e5c2dd85bf071a01cc01083ff047a020c6ad862b0f0a493c70d8e4d0f86179411b82530d0a25744b08b6f005e089c1f281888107033c1298b7880e701541fe804d037606d40398d5b019e028c2338253004e08f42ca40738f82025c92787c300aa10ac1fe81811bea39240dd81b507060e341288243046e2b3c04188fa80ab025c0dd81b700aa073c31287db1ba208b411e81011ab6013403987d5081200446fa8d290866493c3d3869b1382095c721891f1c35040602a81cf012e06ec0db805102ba118422f818b1c6e10cc71f84cd113a004403940c7812e1d043c5861e80ab073c02a8011037606dc08040b990f6096439c830323ed01560e78625037606dc1c1838d00ee01340b7823d03a607740c5840904a202e406380970b7616fc1f680550c7e113c3c284291b3a3a5469f85531d11031e03e8153039d02e61c6804d03ba06ec0db807707060944312840903a6222c1bd863b019e0574230826f0172031c2f0893a8c771efc6b581538ba2054c49b461f830204fc3ab81408b3708f427545258bfa1baa275c5d71229133e1cc926688c717840b9446180a218f222fc0510f4110660c08d5a810b0214925426189e6394211ac25d249505060c0814082df06ec0db804d02dd04de30f864e812f04dc04b422d837606dc03b4097812e103c0e7c1bb036e073a09bc097081e01a40dd81b7009a1f5403b8da71a3a08f450f87a7138226fc6de891f1b51025e03480971b6a36b402681dd1b4e007411a8003045a36c409b844f04c22df209bc069012e36d40268235045a36c40ae8d4b003e35ec6d68dc504ba106411e8136883301a40db81bb009a08d41168db102ba352c6e2825d003e35ec6d681dd1b4e01dc2158dc1048604de11b89350f85025e0dd81b70b7e16d41f7803300ee131c04b82e10c3a10c204bc06907de00cc2dd85ad071206ec0db85bf012e10641ff87d30092368c6a5846307ee202c40991d5238a1d2c09b85e50bba178c6d48db108c2372437583b304ae282436b8c2a826f01a46a585ad036a06dc2df8dc508ca097456f8a61026e08ea20cc1bb036e01dc03485bf0b6a0e3411684311b621c3c2ef85e30831025e01985ad0b7e0e341bd809708ce19f4385845e85c316fc2da82e10b9d131e006800707fd119e0dd81b5009213ac051446380d210ec21e8db10bc6371211ac06903a636b2119c3031035075e0da81b703ad08b60348dad02d634720eec02103a5075e29c805302b5072e0348dd11ab622ec6d64127872a24e2072c2bb01c904863be8044817316ec2df80b881d3076c00040e7896a127205ac4330ffd01a60eb80b500d200e40da81b9098e072c0028009021e0b0414f80e50092039c6ff8e231b1e358c00c88e281cf072c0248069036a001401c81b90012043c14f80e5022212ec26381d707120e0c1c6837b01d237c471987431aae006439d8e1f0242039a074c1d7039600140348039036a06e4004810f053e039402480e9024e04e61608303030d049e6a980191a8d03a60e5804900d206d401c81b90012043c16084c703ae0c0c0938121027203a46a981dd1a2d049e4378126839702d401983ff039602d403480070b7616b42df87dd07ca187402a88b106de031a0e5c0b5036a06dc034815b098e075c01985bb0b5a06e41ca8121005a003c3cf82c10396133c00881bb036e01dc207822d1d1e0b946f5422d8d6634cc70381dd8416311a0ebc4c7016a00cc1c4838d0572077411681d683bb02d401985d50042077209cc2331abd04362ee927c81d310ec12b923b02721ef205ac0690b5a0e242df838d072e02d426380e90012000c0168625081a119c086822d0f9203a4004800300d21894205823507fd043608680990d2d03a602680e8821b054c45640e980d206d40dc8111072e003c312840d01d2113c2df83711362031c02a40e980d200e40da8625081a06e4087829f0582131c05a83030b5a16fc2338121099e04341158e8881cf1acc71340b5837606d41c6837b004a014415f80a308aa131c1374069837606d41c6837b098e039c05a802500a20afc03480a2816b039c29b81b9036a03a425d8111005a002405a846303a639442658e3688c7074c71f40e9836a06e40748003021e) (q (ReplayFast.packedGroup 6 0xc1e15d84b5060d1b5e312853708091aee028802901691a6e35f86fe8d2f0f5421c8be08ceb19d455a90e08d1300a45be467d8fea2f043f791c50ac7079c280cc77043d01ce0098072877b134c08d83d7077a0472222c02f0bce07fa0adc53900a6101c2268445093e12840ad85010ac601b233bcc59238e2902338c98b238e489a330c43f18b2097c3d788550cc1196e387876e89f7028c27d80a48cb309745208b5f114d191610582171ff9190e4ee80f7130918fe0d981af11e10d8e00585cb06a60d8a31ec71b0dd60e1c357454b9dea43d410790e084c33b241308ebc89eb152c27a883510320b1a31dc20b041a3d021a8c3510e290ffe10b83ff1391187e01582d5040517362c585aa8ad31ea42b483168b7f1c3c47545bb8bae2382286c4df0a1916d610681a88b5b142c35c8b21054116ae30e89248407080c1504595a52a2c844ef4101809a04022c6c2b313c50d5602880d083db188c0f685e300120f0c1aa84088af7047c27542e18dea0b8223fc47f0912028a2afc3d307fa0c5a286c02d0e32025438943ad87aa005c1d683fb097614545c783a289ff1dec07d44578a061272021c77d0085093e22b824e835b06c40d684cd0e724af407d44f785760a8213ac2bb02730a8c09c82a082f305e413a44e39df613863598f02895b12b415d84b8895b005c00e84b9095a004478186b305423bec25a80e7020e03aa209c413094104de215813689930f4c5b944c780922ac20ddc2c9037512e662484ad802200c224dc399021911ce2398f170026401a239c01b002e3b1a233c43f1065117e3598fb0833301240cc845f00d2020c555445f8092099c05e82be88971284224c49d0297052c40e85830aae1c6403640e3809a038a097c32d025d10c61ca897e885f013406841fb84c607ea214c375070209b220cca41087e1f12205c29f16290a262f3828887270f5c1c989c088030f547764367871615a42e641a986ce071a0adc15b0352057a1ffc7ed0bf50ff625d8b930745070620b81c087eb0f6410b877887cb083410f4391a4ae0cec047c3af011e0e821c6c7a70e0a30344fc8700829b14e40a684a08713137c1c4405f80be12820a6c5c50a72014c0a6430587b2085c256830487131284016805e829b053424f40c38522030a0f0c1e10e81089e312822687070c44381835f05490dee2f183950b9d00c6018929485ff0bfc03443738af611ac41d436d835e1554421818285b70a7416d436b8dd201b20d3c587034d0d762e286c283530d5c0d443558abe120c036434b836213fc41d4335a1be40bc16490a4865f250c7c742038406080405482a506330cb41aa806885e7178401582d50ba6025c0ae85ce82fb17940be42ed842e20ac4e441cd887e097c0e642eb8bba174447942e78a1e11fc03642e189321b2a145cfe9041e3fc2130c20d1d7d093e224806c845b082c00a88fe8453095c12c806281bb007406e81c88347068c0d342278a5a102a0eec01d177d076614a864883af00f405d41d38b5e1baa0e7c583065d045e2f3814f103a160c03640578222045c28680568397161c2c684a0837707a45a480fe837346f411c41b7873205ca0dac50109c1062e3128284831349040f2417b800e173a0b7c2a505420dcc1968068806300c40ec416b8062254a0aec0310e45054e018835c829b00c418c413180620baa097c031072102c601880b0823f00c42174101806216aa07cc03109350396018844a81c700c445140d180620bb2067c0310515031e018892c816b00c419a40af8062093a04dc0310451025e018872c806b00c401a409580620532049c031025d0216018811e810700c407140818062026a036c031012901a6018809280bf00c42e1814b0b06207424e836d05cd016e392834b0ea5015e179813280ab10ec1fd4041808203e201dc749102602141fd403988760fda019c4cd177500c6019803100a606d40db81f0806300cc034839700aa00c402f840f0b7616b42df803906d62b1c251803b1afa348425288671bb6377c2e9849f0bbe016a01dc031006616fc02a804d0b76017c2d6803906d601a40ae840f155a0f3439c92bd0e7a4a1c56383ff0006025c036886700ae365c6a385df03020f1c04084330076022202bc3cd012e046c040818100ad02061e68097037606d40dc80fb11ae12ec01e83c9027613242ef808080af128c019815d00aa015c6b5849f0bbe0ff41e3406d80aa103c01985bb0062017c2d685bf00720dac034815d158e128c39c92bd012e346c68b84a50302031c69980cb133603ea034c03300aa00c402f840f00d216ec2d685bf009a00e41ff836b010605ac5638d1b094612940368d32810700c41b58055081e01a42dd85ad1b1a2b1c25184a500da3962039c11b152a1dd40684039803e05ea019c033094616fc2da805508621874018805f098e16ec1c485d70e1e0b8436185250c9100ce072803106d61a0c02a4031806214540198073007202bc71f8083031a3622039c0cf006500e62dd85ad036a16fc0984033807210cc02a85bf0b6a01cc71d84310066131c2338d5b0c3a10f421d8e4d1c6e178c1704073807210cc01885150c4a013420640398e9220040398e3b009a00c428a81b5036e02d401c815b1ba102d604b815d04c238da01cc0731c761cf48e980310a2a00e418180971ab6060494f80550856) (ReplayFast.packedGroup 6 0xb541bd42f585421b1c17a89bc89d3063407383070b02141c2744525803a147e39e8749176e145e3fa8ba086f7170c10142b78bae1b2c32784a3056d0de61bc837a831f186c2e8818e8a2710ac230450b88661faa082c3970209080612b88fe82df10f412e9248815300bc100816f01520a8227fc43f09e513c64f182a1059a01a2276c43909e512a63598f8689171acc876446b88a601b21b3c3671df50fd6107898a8777060408d84ff15290ec6536808a86f70a642c84373a16a1acc856436d865643ca1b5d1270d6644ba1b2c6b321690d66359917486af00547694351848619621a7c43d0cb1055e0ab82fa86832a543ba894e866705dc39c43318d6645c2195c6b321f5050e19581431f110cae12b825d22590ca6293806c864f128c00343198bc60e5406243138d8a1b2c2858b20853b0fa414e848b044a1ab2187c015041606a2148c28d052201c208bc5570e32045a17dc217002a071a16bc2d7000d074e0e982a083db113c0f642e9802e0cc2171c62506f5045e017811685170c3c4ad427d8bca26da13dc0270c1109e62bf835083f7009c0fd42698c422542130c5dd1225089622d868884471794134421b8c3a23e20f2c0170a3d075e12b843b03ca4a341fb41d3804a12742bb896a83a300ac16a81148087006c08d8042835f0e0c4674183803a105c1219203177e145c3f887f523a620fc5e08239046e18dc90b81c9068209f418f870905c62e9a0acd1d502b20ec20b3c5e1128105668e292bd01fa00fc0f3412b82563bf20a8c5890b161a2a0a1c2591f4504be281848900d904b621d8be08257090c79f40e184ae08b2065c25704ba451a037c0850941001e38785bb0bae1b0c17d8007066601bc065829700d20c4430e85d70e1e1bf438e80e10bfa173a070c6af0b6e1baa065c06f0b761c3c30e80e10132102c06582a481eb162c45740cb800e1c3c2eb86c30b760bec06540e18b76175c38786c305f6001c065870f0c3a175c32380070b761b0c45282fb01c21bac2d385af0e0210ac24e853f057a0d7c05740e18bae1c3c36185bb05f6187400380cb0df9020e1308645051501be2dd80070666175c38786c305f60e5c1cc806f0106038412482fb00d20d642d586eb0b5e24a2070c61d0e021bf42c281d30a7d032e18880ae81071c3c2dd85d70d860bec003833301060a5c034831101061c3c34f861d162a0a92041c70f000e020c2b080e08107175c38786c30b760bec00386e90c3a191c2e580830c26020414a8225023e0d8c38f86fc81070e54096406f8b76001c19985d70e1e1b0c17d861d0106191c06580af001a0d641b2806f02b1032e30e870f0dfa0c4c05740838c3a1c3c14b808300d21c0437e871d0e3e14bc06585b70d4a1baa065c36b0d5d001e2eb870f0c3a19242dd8007053e1c0437e858506be1c84351870a800f032c003800d0c3a175c38786490b760ad415d82bd054a0c44385829d00e1032e30e85d70e1e192436180cb0bfa05ca065c5bb0e1e175c36182fb0dd61c3c2d384eb01ea16ac2ac861d0dfa032c2468315085614fa092cfd11fae3f4c1fa8eba82273b3c806901d07ea3fca07ac4eb0c3a175c3878649090a1b0c2dd80f50ab2161403686e90e5a173a07bc01707e903d6275861d0bae1c3c324848505f6201c1ac832d00d21a9c35188b10b4e18f2065c5d70c3a032c2e740f391ee1aba065c61d0bae1c3c32486c30bfa032c380872d0df9032e2a685bb065a0c0c2eb870f0d86187432485fd024a12ec275868d0dc20bec313854f0a2a156437b8151093a0a7c18a831100d21a8c149829d0602161c08980f5014e032c0798fd520ee41cc8158f5d104a09743de87c31072214c3c685f51096197c0a2814309e211ac36f81670435032e25d85870bae1c3c36185bb05f6189c06580f38dd613b428780f281eb15642c192c0819712742c380a702263d747ea907704ba26ac60580cb14b503ce07980f701ea25dc4b989550256260a079c223025e15e40798643139a27444ed872508d60db2097caf315e22be4095c57508d61c9c1b641258c3a175c38786490d8616ec17d81250a4a315a092c4eb0c3a175c3878649090a1b0c2dd86e9024a0e0419686af0dfa19a42e741258b76175c38786c30c3a19242a6854f0b9e175c38786c30a0a143c28986e909da13ac2ac861d0c9212142dd82fb0c4e1cb437e8151030601a4335812f06321abc1ab8653024a33946738be9185e328c5058a9b19aa31a4596832b04f615540e84125825604940d78aa115462a1c4b18a5714c62a5c5378a33065209ec0e8c46b05be07420d7c1af019627b45098a1113fe1c943838373110d060e13c829b05260a740c1812b03ae32b45f88a1117562a84174803f064e032c1dd41d78e4e1c1c44188851112209c32884a903ae258c52b8a4b14c606c419482e9134a0d3c55141d7819627b446f899708f2075a0c1cce50c7e339c5f48ba5185e282c54d872706520ba41a78ba70305153e17d861d0b56201c1ac832d00d21a9c35186eb0b4e22c22a6c2bb0b7504ae2a7854d15410496254882302564b1c44387071662049467c472d8c3a175c38786490dee19a447c47238a963c641068f048e2b204c3a588092436090c4dc469d8a3a1a72385c2b1056a01a237fc53b17fe215c18a82bd0d7e2dec37f835f0c4211b22c3c5871351)))) (q (q (ReplayFast.packedGroup 6 0x56a097c051005213ec09783c686730e0414a8338865b090c3d643298eda31540f640ed87d603b2171c5df036d0ab62c0858908090a76036808509ba1282148c8130fea0fe42498bbe85072ef490291c284db204c28b41178bce127408b84a083c3177c40e85bb0791068626687548263490c1e0412580a614e409840c78e46152c1418217225102ce305866681070a9419682a080e314c41944005884e108c0364003889e1aec3398005018e0024017802d01a2000c03880b320aa30e480b8f390026020a059c0710006031c00480d1005a02cc18c9074816701c4001844f018e002406880b318723ce2059c0c7000a12e40388003089e002406886730d7600bc18c8083a19e3efc8d6901722820604164811b03c101c622780c70012188c204840f000a01c405a808281631acc7e640838632000c1ac4071800a000c3598319203d000e2f1844f018e002445b8535005a03443118409081e00bc002800300e212ec1e183cd0162020c359847301662ab482a40b3955a3c5c8939165023602ca041c08308e62ab48b540838106049478f84b915590496009811b155a45c489780b3841e0682041cedd20fe21d482e4071889e188c0638009081222dc01680d10006145433986bb005e001403880830166413c7b18edd0026141a089c7b301871f0c15640b3881e19cc0598f1f016b12e430040b3816602d42528fa481670eec05980b5892e279c41040b3894a42d2041cf3d21a63f0c1dd907880e3113c31180c70012102420780d1005a00141cb8071010612e43598ed7155a0f641b89072810701c40638009005a0344359905480e3000c22780c70012034433986bb00e21acc8568f9d07763c5a038c0c7001203440178005089e19cc35d84b90d6601c404182c913d101c678582c900e1020e5ac83bb213d01c675888c31dd1000e063800901a2001400185fd200d000e313844f018e002445b852d0a6a00b40688623081216dc036840f016a00bc00285e3072e000c03883c30a0a0dc40de84b90c5e020c37786c7054e071c09281130f461e9c8e2833b23e20e8475f83d91ff901c60de84b9081e178c1e680b10a1e0e8431780830fea1bbc5e08999043d000e22780c7001222dc31184090c4e00b406885350b6e00bc00286730006178c35d80b3016201c406183e90d0901c6317871d04da1a14078842900e102ce001844f0ce6001406380090c46102401680d1116e14d42db862701660a7413686110baa0b8a136cb770d020e0403840b3889e031c0048623005e001433980030bc61aec34280b30e3a10a4148826c8c233fcc304c6b31fdd16de2f185b7090613941e145fd8d664032002c2bb0009171e00e80171df50a0e105854a83db083c2fc40eb8416087a05ac5e3089e304c004802d01a222dc29a84e503d900162f1800301d6113c60980e28007001400180b481d7113c075828301c517061218a05038516ee1f0806c812f0b5404b458b87a60e421dac243003a105c1da858b054e213c4ec82a28b17105c31b43a5874a0d6c3f882a723a6275c151458797720d6c3d384a3181a27e424f42ff852a0bfa2c2d1690d6645da2c1c8c3158222ea0e1c243038515fe1218c4e8aeb090c50281c8822f00bc08b45018a02317a2b0c2fb0abf267c4f94441842e0f5c22089f28aab0b0446a454d892204a229fc49f0ba60a8c37a82f4894f083400e85550cfa20042af4309841a0b240d4415f8e1613c20a2c24318be471c11c406b800a0c543ed853d00d6057a039c2b30611017e21f896f1049010603386ed037e20b402087d108761adc308801d24a614540df882d00821f4403386ed08761adc308801d113a12ec24a84a10e2d01060df882d0d6e184400e8041005e15d2020c0410a9a158439781bf105a1adc308801d0b8e170c054852f05821cc402f87110eee0ccc349405f8a7e1adc308801d00e620f492540418a9a158439781bf105a1adc308801d0b8e094c2e0844505820814297873100be1a4c3bb871102362a54000877b0336010202fc5610e5e14bc39882530b820b0403386ed037e20b435b8611003a230c0c08741137612ec3c5823100be129c0a245798582238a29fc1bf105a1adc308801d0a7e15d6397814d0a9914fe03386ed0d6e184400e85c3005e2d1a253c51d0e2d06fe0df85610e5e009c2a680670dda1adc308801d0b860ba45a387d0837f153425387d10c220f542b0872f004e171c024800f003e1c4435b801d0a5e1cc403980011376066c0df85bc894f158439780270b8e0124007801f0e22153435b8611003a170c29f87310002066c03980a913760b040df89e9094e16f2039c40f003a47a41a08073047a0e6c0b180430ac702b403b453f8a7e15862a686b70c2215661058557803a000439c921b238a153c0e3453f8a5e1cba283c257249e1ecc047c1e90582218415240678a9a0134033882d0d6e184400e808f0e5e05361058200811f019c41685c7011e1f44017800f029a007c388414d805e14fc3fa86b70c2200740a68717094a0e8c1e6837b0a0e04ec1608731097627a20a6c14d0712017c349873109760eea047c53f0fea200435b8611003a17141ea808e80cf14fc3fa88010d6e18442e285c3050a01443e883d500ce10722aad2431782158a2a7cc7703cd15362e985d71e7d14fe35b8611003a1d22297c02b0a0f) (ReplayFast.packedGroup 6 0xc260db90b905420a9c00384a305523ba203fd08f211606dc849841707320a941b8807f212a128425d828283070e540c183090d66425c85390b521b2083415283030afe315c86e430983060c2484b90a7216a0c3e86c820d003a0a8415391ec86130c248449099215a0a8422482a7204a0b241878ee28613060c011818708860c24851909f089f105c15082a70486161a184c01d06124334867820d24be15fa184c2a1054a112415383031036090c86a83092059110e8438395054a0c0c14484f724fa3f6484a801b10f5061e1ca8c5683070e54011817306e2061c35990df1bd237b484b90a7216a43741218183082e489c24987ca830f061c01143bd8e2a0e3a182c88f2059061e1ca837102e6061c85290b3212a436c8688eef041600741218095066a23520c3c39502e60c1c0c38ef1212e429c86e830521a50c1e7719089213242c4105825905420a9c2e043058416262c00e924304d9061e1ca880d0ba605cc182802d00520a84152830306221be43858307030e00d419084a1093e135426d86b900da1aac3074187a13e061c7b74307860e3b841648ed0860f0c1c16490a31ece2e8c5aa4305872a05cc1de8443060a12ec1e483cd006a427c84790cf04160752221cee11dbe3bb412c87e508831f0c4264305860a0c1c4f482a109ee0a9c7ed830f1fb1109e153830e877b0e540b983bd1dc23ba416480951da10ef600b8305060e0b2422190a2860f408c810902d054a082c181857e860b005c22482a1213e423c15391ee812f00ac04b425fa532057a0e9c23d031d062638582a282d710fc12f81888047008c35990ca8297176c15c929505461bd418940238042008a07ec20b020e0aa43f782a7238a2622011c0fd219642348618023093a039c2578fe1215600648618023093a128c0a590b71dce0f5434384d320520744213832281fb423484e90cb1dce082c07e81e70f660cec011814b216e430c24e84a32156041e1ea898c81fb008c86182c1059240a40e9849d0542037c08a40239dce432c182846b02d6052c85b844f0062041c16a802301fa40a47f083bd21890c1685584bb211a0c1c8628ee702960c1485b4307889e3b9c08380fd829642dc0b585e12186187c814846b09760c1c7f0811b01fa1dec3fe838b21550c161e9801d08820c142b086870dc2431c15384a30bae1b22235c2c1089f4a54855908d003a0a8415384bb029642dc22790c50ac23b9a22bc6f51151113e152816b0976052c85b85e11dce0f548618399029642dc34384a303b701fc24f416ba13a05ac8468021804200c20b5d0ab029642dc25d8ee707160f5439587f70582076c27b8fe0829742ac0a5844f02d6430c2f3802f04060e642ed926705720c4c37982a28297113c0b590c3213a115c0a585c308d511ce491899088d7127425082b90b5a0a8c37a86c48297431424e84a10946052c0148ee71eda095c094445782d6113c86184d509be427481490c50062165401184a31dce17c47f0444fa11a00740b590c52186113c2e185e70bc6427486484572052137c24e84a304b23b9c094c129125e1db222bd0cb218a0c241648921054e0a84189870f0486431a227d0c302d643142249029089e045c01784570405113e8618449205205ac862909d08d6113c24e446b889240a400e90cb06120a9c150845788ae3b9a1e3c345078d115e16084bb08d6041c3ae83070ef6115a235c217105e041c1838fe08893137c0168449029105ae861816b213a177c0178203059a0b4408b84db068602542f586bd006a2d74190806d0902192c16c81ab856a278a0b5d0c3012a40a42ef846b211a17542188ee721960b240d5816b096a12ec4f48fe088d7430c23590ca889f3b9c25a844e88d717ac1cc86bd08d60434864446b8732177c40680952052187486382590486283c527445791ba3f820b5c49d094205ac0a5444f9fc24274861844f0eea11ac22b89cf0f6511ae160849d0542128c4ba44578416079a227d09d04161ec48f890ca86530f6419443f5a38610e444f43e78f9a423a190c529131d07061e981c085131ccc0f6cedf212e1acc190908f211642241ec83e7094604a43f791c503da424c18c892b212a0fd484341eda12e1acc8478321211642241ec83e7094612d47ec801703da03448468417240614540a48289094107b684b86b3211e0c84845908907b20f9c25a8fd9095e128c2f5800903da42542f187130a1a0a2625d897b204107b684b86b3211e0c84845908907b20f9c25181290fde20e425a8fd90d1e2a342fa81ed040a1b3c843828912f60b5481043e7800e127c15590930a2a423427c89ca86431acc84783d706421fdc8fc9089025212b41d084a3000e0aac849841721190c861eb83a70d66423c2f589f3023a12ec36e86cf2042127419085ad07ce421c16a8c5a85fb12ec17e8412888f200492187f7106e083c4c886d10bf5104e36e86d90d9e31ca16ec1e707a60b7216cc06904420b621a2c4d501c9068e1a284128223068c088442987ae48dc3b6437b8bca03121bac37b0b9d0946146826f06ea0942213c2f90265108e42692291391101679b820d1df50fae223846a865f194c12c832e87d31374012819f00ad056e029853910fa101c8e7815a8787142422b43298d1e0ca21e0c02923e90eee3ba80d480e30f7c028807100da0854203415b88a2)) (q (ReplayFast.packedGroup 6 0x27a21a1c55f13810a4620b8290856701243b54097812e0d0c1598365003a01fc01184930d66437420b861f206213342b4873b21b23dd412f84c1804e098c539449380461acc30e801d0c3e40c426687491376200411e84ab2386436486f84658d3e196a1a1c09705660d0c1a7c6b3218102ce0178225115602cc3264343812e01fc011892b0d660d0a19ec23d13690ace3e68096812302443f88bb717790a2656091c284fb10e40bcc89d1582494a096cac107f5025e03f8023012e04b4856908f219a434c0bc90b907a609f4867841701221fbc8ea861f023a40aa13ec01d04fa187c815427d87a6134c193868682f3061c0ea90ce82cb0acc0bc412d804604b484b844302c904b62218097004601fc30f827d051204b4858824309d21652096c25f0c3e008c2c3833d08ca04b4013834e825b0f4c00e8525025a3dc2232c52500810d3e13181ff00920de219ec39924fa173c232841e85134224848908b21260f4c249427d805e045c10184d503da0a2485790b104860c8412f80c11ed20d3c859824f849e09f2144c02f04060b0408b84bb067a0a24240c2bb096a14fa19ec3990b9e00bc10182c1022e12ec27c84b5051307541448fe513d23bb2060c4db09aa01b4017834504c6030419e41ed83da42421b1c3d302390c2605f84fa850713040644221887222820eac02f10a1057600a8ee2812f0884141807f0046025c85690b9003a0574867841703aa10cc21d84391ede4344326826b0c42081434282430d1a0e720eac4170be63ba20aec17305ae0d8c30e815d06160b340ea4097804606dc04b8165a16a149486e4097836e0e6440685d3093601fc0118481216242cc85480970612409426984ed0ff6482c8e98ba30a2a21347b489c50942094c013804902c912062e9849b036e008c20f8023036e0e64406807f08cb007404b858708721494450902c883f149486d422180fe00bc1418023125608848568851219d0d0e01790b510a24372110c07f02bf0d0c2e99299022e00d419084db083e01b4240864b0442057a141c283211d0f7e03683df061d0a0e84b9089004606dc8498417073201fc011880d06e2425404b902108ca422c269828288cb0c8403f929907320dc484a85d30046045c01a830f09b6107c7b28465086609742408c910c960c0c11081888beb085c8f645f187a6176e1d786410ff6128c5db8a17093d175621d847588ea0fea2e0c2430afd109e16084268b772b044184255803a12943a48ac7092a200412a45b78606303a2cac67f137516263a486e68b0f149485e431d8e8a0c722bfc259244e1ef48e28c8e8ac312444204555803e24c2298c0070cfa268a296c2590251060e49f87fb0582060a28bd229137d143e12182ca8a1b1f3c84f4509802a1d7a282c555046513e624f849d0de222a2227c2591316471c426441b893e12741e4c5150976482a1e3c2c109ed0ef63a2898a874b08f41adc2eb1052063a192c41700710c7e21c834c85131124292902c83070a948e98868828b0a9c2da407f851242640c1807f211242bc160831f2162090c0a289210606092c33f4289830601fc1449097214e436400e82c1063e4374121892085131acc0c1807f0512008c18f8325213e14948514325803a0b04192801d0582233486a43258486149449090cc863f1c3c62b85d706260e6414f82d68513421c847909107320a2462b927d2126425412c83291dbd060e03f818306ca008c359909707924374182c417003a1d24148425587e20eca0c1c07f0582060c84b90d3073206dc86e90a706e20f1c86f42458486281a0c1c07f0582060c84c90ad073206dc103d0b12112090c503825906e242ca0c1c07f0046060c103909b213e06dc8518399210e00741b890a508720ef2103c07f03060b040118305079217ac16085d3074a42e486784171bba376400e824313aa23545038209040e09541da8705048a128c36582a710360c7c3ef42458486105c00e880506b6091421a832524d90e962e9801d0936106c20b8243076a161c1d287051129106e85e90db087209643da41dd882e2ef41418809097647e40ee849c8793174430e81b70e1e0b5c1a98945061607560ea8068860b423c8458399036e424c1b8909508720e3c12c91db1015060e1608023030600741ca8173060a427c851841704861c545ce83a4860b0e540b9801d06e20c1429290d1078f090c12c8a06861f00a41e383c8860b0e541b890cf21b6025412c830483070e54843908f05c60254849902106e2425412c8a4f0f5e490c5d1826d1eca0044498407f80fe425c85390b5061e425c00e82a1054a0a9c18882c50836437203fc183004601fc84384f9073242642278c57214513e6359909e80ff1acc03f43b9881e166a162c61d05621c2c0eac6a7015e196a03fc07f215a110c184407f804601fc27c82c505fa42e486690cf041a0f4c0ea42fd803a0a8415282a7056208cc4de824305fa42f41dc90d4858b315c0038399094642e48668c75058913e6847909121160f4c22190930927105c1cc80d9051249f484a44438732315a03fc07f215a06dc184d0b12112090c11984f70cfd01fe011830900fd074e20781d286130074184844307320a8415290cf054e0c0c336444386120074221846b848608ce15082a5054e08ca221c37121b60a8412c82a712e23bb20eec4a303b9) (q (ReplayFast.packedGroup 6 0x81c0a64211803e04120a6c211029a032c0fc80db0596493c15382430f660a848c482c1132105360a6839718ad09261cb891684230e5c312880d029b0534103c01d03bb00547894197857608aa0a6c0cb032e05342b781dd03be17a42898461081e07e41658aad04860f648c441f98d663caa0a6c0cb0d663ec40a68f2a83bb17743599190832f065c06541bb83ba036a0cbc19708561acc0d7cf2b0b360b2a0cbc6b31e5606bc8c740cb819610bc0dd804d032e078e00e80151e2d065e2ef81f9041a189407185e303c61ac420483b7032e08047e0419783be18943588271041a0cbc0cb8b5308b23e741ec8eb083c7103c21581e322d246ac12185ed1e75078e215840f041a169c09a8207005211444988065078213ec12984d9078a0f3418682c103c61ecc3d5833b106e10745469166840f11642e08fbe83f3177c2f191a703f210ac0818c3883f3469412188c70a2e3cda0eec2a7045506ee21780cb009a18948a8801d037610240ee91830206461412181f50afe3ea4230918683bb06ec2ee91871e46082c0d7918509d608f433841bba2a2103c21591850376460c12185ed1e4506ee21591850bba461c79181af8416113a081c70f09d6269c124866a81f314dc0818625081a11f41df844d01f1040e26a863081fb1afc37d40cb872e189440680cb085e03f48c183970afe090c62b918481fb062c1cb80fd1f7a15fc1218c571f7d03f607e82a7027103f612c89711e6e323c3d5921b07ca3c5a06ec5b309b614dc1558625072e11dc0d740cb8c4a0e5c40680cb01ba000c0c5842f1f820e5c12b8c8f0f5e474c4268c5723550376065842f072e315c8c282430a123c8a065c0cb085e460a065c1df0006062c8d38fc7089241f42d98181097646d406581ba80b3435c2f190ba8047036407e8097004603740ee80590d66425c08190df0bca429a081c6b30206006486c81d7841a1ce48f691c5054e25e462f41038d6643647f3820d09ee42d4160801d0206124416e4059a11e075c86685c3040e3f8c00c875f219a090c8678ee900b242b20eec1f90d66437c2f190c081bb036407e802301ba0774359909708721acc86c834d2169050e21c814283bb07748474207840e42b20eed0cd063e42b206ec0fd012e077435980dd2182179c85340dda1b2425c2e180dd1fce006418e40dd89ee0aec189870f01b9077606c809703ba036484780fd219a084406c80fd211e025c2e180070e1e16b436282a701b63ba2108c5c1219d081e27b82bb06261c1438783b5219d07e686885e32171077684f85e72171075e84f85e521a1073625a800681bb170486e40d983ae073407e80970046037485781dd1dc60f5c84c85e5216610e406c82ed0726103c2cd90b083bb3b8c10681df0a12065c11e824307ae0e9c0ef85e90b9242d48588447000e196c4f985ad0cd21b3c36c8bb281bb073400e81d701fa025c2e485c3004607741e9852503f2037485185e5083e10e42f840dd86421c3c00384a30b5a12bc36282a701ba08f4275865b090a01be042806d0b9a01ba0fcc3d3074e0834298867d21ba0bf44c682c10946266c08141dd8b86149486a870f000e128c2d684af0d8a0a9c15881dd2142179494c846d015e16ac27581ed8a66047a0eec2a91dd5075e0e680fd012e170c01181d72152161c85d80591dc9075e0e680fd012e170c01185e703ae426429290a32142016477041d7812e178c0e680fd03ae42bc8598ee3002a0c720ebc023012e03f40e685e30b86075c7778eeb0a4a15fc776823d000e13ac257811f09b614cc25041d7803a075c02c831d083d01663878007094616b4201805883af082c86b8525131643543d5870f000e486c2d6840301d5073607e81ec82d7007421c8be124a616248f4889d0e820f441e7856d073608441dd415d831a0f24073412da4ae303409691c28287494c24a889c81fb03f40ae8373012e17740a190df0d6643420a1c5e10a1a008c00e814321a6096418290dd10c20b5a0a1c16b087209640a187b482d7177c86086b32171057607e83e682871b7436d83f481fb008c04b85dd0bbe03f413b828902ba00740a1816b0bba178413e90a5066a238c7b9416b8bba178413885df0b92426c86090271ed642fc2c3813904ae0b2421e8c090e1e102a0aec5dd0bbe178484c90b32152081c7b441438046025c07e82890aee177c2ee82770bc209c42f5815d213242d485990a91dc6050c7b4820b08722b7c2ea832d02d6073433081d70ae61514141415d8046025c07e828902ba0c1c0fc81dc860f177c0fc8586851317742ef85e1210e422c84a8f65040f04c42ea8801051107e619085dd0b92001c38784a3095e0a742d486a5035e060e4d3851503f103f60118097040e17842ee85df03060c1c0ee8007094605742ee80fd216a42cc110902481fb17842ee81790872429407e8eee860f426c85490c1204e42fc77282590b0e293c00387b3096a273c7ef42078046025c2f085dd0bbe060c2af820703bb17842ee85df030607740aec01d02b9081e29f809683bb077420f90b283bb17842ee85df0306172c0ee9099060e0b0410341dd8872077420085da8abf177c85485870a7f0c84003870f096a12bc1f4829d023e1a944d34183a112421c84590951dbe096421c83d50306167227cc015129513b6269873a89d31a7c324449389a6) (ReplayFast.packedGroup 6 0xde01b805d00b201d4035908e806f017402c803700a6423a045c37122290176045806b01160d5402e8059215a017402c808b00a2189404690b905523ba2046c6bb011a114486890cd18723ba412c8329219d022e02680d100ba016404580531edd022e029825702720c74774406780d6014a02cc05900d6014c02cc0b50f9a02d402c8365009a007407580c280b302d41b28059019e02d4312814d069d016605a8059003a0d9202cc0b500b2022c7b48739249e095c10080670f860834859884d215e42c42ee8c390d3e174421988ec811702d402c808b009a18941cb8749032e18cc77783711dd5022e3c780678c5610fc121808a80b3016404e85071ee2090c0f78ea480b301647b580031ee50166312839704ae1ce492791c50f86323c03385cf00b204342ef90be813b30e4219842b0c4e18941cb808b1ed624e4081408b84b218ac084874904021ce422c88e704820d2442d8209247a212c06b808a80d714f43398051072e01ac18a809d02d1058642b84270579030e3598ef080a7014c29e86730c4a030c18a81610b1e1c0a0b0c2bd062a274c0b0410984ae1482061c0530a7a0e5c03582bd062a003c0848160816b123403ac05d0186017401b8051016a01d431281971df502d603a803700a2017431286b3032e3c0a03ac03700ea014402e81df072e02d48778003005243e43b5854b00f60ef205ac05d0c4a0234877407580ba189403a80b5222243fc358840f1df6171c43140b5819e014402e8625026a02d419a8279000624c435884511e02004410782dc84f33bdc882801708c2103c43140b584f224c43588011003e103c05a886309c102d605a8ff084f3440413c8ef680eb017431283970bd6023477b8017249e1ecc03a808f84b2023a19ad1010006446a113c6b3208501d63c08074811b177c142403780ba023401b8f7900ba01343128ea7032f005c113403780ba00dc061d0f300ba0caa01bc037011a017406191110c4a171c1e9804d0722044a061c05d0a0e005c270403780ba0e5c01b8f7906e23e14114822b249e006c15d8f4a806f17ac046805d072e030c879803706e243e2061c05d072e141c00b80c306e23c02061c50700ba065a046c05d0c4a0e5c0468f7b01863e047bc805d00063e147538279802e083c1de408d80ba141c04690ef0006017487c819784560aec03d408d80ba005c04680030972065c780408d80ba3bda03ac10d0862441201bc257087e08a492b8767249e01d41d983af0116023425e803708f20f7440192c704f21994098885a83eb1acc89040cb8e161a8c32d40c392723dea02ec05d06aa017406180cb03c607d419a9165041a493c47f87a704b207148b482430a26459a19ac1f5009a189407586551e6d07d60fa8397249e1ecc1ab820b13160cd21abc1f51e2d0a065018f38844f164c2198409081e0ba20fac04d05520e5c1b881f4819f013431282270812103429a80ce844f013422983eb019e089a0fac0b91e75017602e80c301960d5c0fa801505010dce2198c3922cd0a062178f1683eb10bc7ce825722ca07d41218f1722ce0a04214435781860174065801d085e013431282a9080a3cdc2c587a70f661402070c019002a3b1a02ec0c300ba10bc7ce80e11e2d017606180cb003a017402682a9803a03aa02ec05d085e3ac43168f3880bb0e5c2e8805d0a6e493c08682291e75040e0818c5681db128c24780ec825700742a340c381960aa406184cd06ae0d3402680cb113a075c2198c391376090c09580eb22d90d5e1a685eb099a0e5c44e80b90d6610cc61c89bb048606fc08691b68187032c02680c30552007c1cb91e506e600741ab43738d6641740758edc85530aa41a6c01d067700542dc42a98552030c06583930e724714312804d0e921acc3198fc9078e2822154c0c301960aa400e833a85530aa419dc6b306e50aa639c91c5009a03ac1cb82a88187032c061834d067600641dd86b303ae45c21ddc019094a1d249278ac70fea103c083898d08c20f4c1148f40876f08a47a440c3869a032c359833b0032030c1c9c39303ae3e7a1c9c1df018e0802061c019094a1d243fa898d07a61ce49278fc9238a030a19dc33b01950d36065833b0d660d341b9c30d1e3d0d3600c87490fea0e5c252810706e202e47a4433b8d660134806801d01d63b3a114c7c30f6609642db91be808b17e4114804481d7189410583d507221e9c3d9854f01d50cd61b89168865f094c052432d813245d20a2c2c102890c7e63b91ec863b0a9c4b8430d802a082c92787b303ce0b041508307854e036a17ecf3b118e3ce2154c37109ee0aec1608a0904563ada124c01d1375053614285df003a0aa2065c14d03be1894065801d002a092418382fd0d6210ac063844f1e350c1e0018f1c85fb0534065801d002a09240ef80c71d56113c33b8f1b047a038e21584ea8197053407180030196077c312813505fa0c1c358842b0552031c1de8f1d0a1e45ca154c4510d62013415482dc860f0bf40a680cb061a000c183831d1f450c36001830d063a18ec2ab431d84b2493c3d986b3191e3f22186c2010553083410582a8860f0804106833085fb0534124c5df04910b7620780290b4e24c403283c109f6094c26c83c5079a0c341d082c123fe1fba033c257109a323c03342a98d663d0a144c6b31f910a0e38782b6829b))))) (q (q (q (ReplayFast.packedGroup 6 0x6440cb830d14063c6a0cbd24f0f6609f41cc80991e3a0c8400384af22ee082c116817923e2094c219905b004a0a7405f91f4832317ac92787b31e2a082c4c591610e6a126a096c439025a08a20c2c18502f60e64047827d0a3e05244dd823d03220dc47a24191800e19ec275418582f60e6401b830d249e280c114819082f7023c0068037032e3c5c105818502f6459a0c2cf17074e06ec0c29168832f003401b8173031f0c3414041858d3e174430e82d7000e1c3c32d83110616191c4d6809c82e7493c3e182d7000e0c0c251823907722b1a075c70b00d2251415040cf8e921fd48f480eb23d9024e30e80070e1e128c3418646811f02c40478093006b177c1908035061d024e0478093001a033c0468a0322cd05362aa9006819f02c41ca800d06e202342ef8029019e1d2406d8865054e08ac8d540cf9e72033c17e408f8126023c0a68f13073206ec8ab8099140645520a6c39906e209e405c8f292026082c29289e7137647b48c687f5047a0a9c30e8282811f0034791820b006e06ec8c3808f14064612047c6210d3e0b5c32d8303011d043637d80f50e01024e01b8093229e0234501915e812700dc058800d031e0e542ef81730052043407787490fea0914310886b030a089421883cd07c2180c4c682690946024c272410d821a090c11982c111aa082c0a6418f9e4245e41058399037645fc04c917d02f7090c282414d832e3cb2086d19522fa025483640ed802224c4789408f847a06e2006c34d001901e626584cd20b900360a6800d05fe00dc011814d001a063c1868f14801b00dc01180b101da023c2ee86210a3a17ac39e8a0313760b943c4823d081e06fc086817b001a01e4125408f806e008c05880ed035e08349278a030f66023c2aa918c835f14740d7420d81da26ec1dc82e481db08343a4830d0aae493c50187f5040a08a47998f310bba1cf43c4861d0ba20d6c175817b047a0f348f4884107460a9c18d80ec841b083412286211406049c8be420d811a1564790414d806e008c0a6820d0d66280c8ba818f85ca103c28e92530866493c3e186b3031e0c341db418f83260cf40c742ff94060d62165ca0320b109169278a030f66023c8cf420d829a00dc3a7414d806e008c058820d0a3a05340d7c1e705ca0e6c2b0414d8a3a17ac12284a510ee480c359840f035e02340a681bf055d06be0d7918e848b091404686b31d9e143c80f42459d8606ec16582e5202608f4121840f031e4042106c559020700dc08141e78e92494c41087f5092e0ea44c640c3899a1cea058c0b10186005417040c3806e030c0118857057a0b0415380b1002a006400e8245041a079c3d5921b132a08f40e182bd0582079c3d98c0d062a3c54125826120110916058824504af005400e8f18848b00dc061802301620bfc15e82c1062a095c1228019003a092c80442c3802a007478a42898c3a13ac32d840f0d1a11c2130c807058613aa11bc30301e71874387880709d6196c37e848501e502c605880370186008c42b82bd0dfe0a9c1608261046e16d47de4237816200dc0618023057a0b0442b82a70b6a098414441d388761a7c2ee85d104ae23b43de880b046e074c1fb4209900e03d42d541c98d1a212a058c209006e030c0118857062a1bfc153850705fe0c7431080b11f7e3e741218417076a0e340e440b181621acc1828fa4863b141c01b80c300461bfc18f831d1f810c7e28380370186008c49e831d90ae0a9c0b082590aea3ad217fc0370186008c18a82bd058a215a16ec2bd062a18743878b14858b1874162870f06be1bf2104c0370186008c37f803704c20822154c4cb1081098601b80c3004615e415e420980ea3eca0f7d28f18cd069e21e83f681870c34061414987aa00543a488410fea12ec5c9810681af10e42ed40c381ae09e40f780c3003a034600c8f4e818707bc16e80c303de035c068814900323a8a0a4c27d07320dc475b40d1806e07bc7a8801901ae0e6492787b301a2023c04c8fb8818707bc06b8037055209e406141119eb214947b040c38186082409a802d002a082c0eb924f1ebe1ecc8f88fc8805b00b40a484df0a661274088805710da0ddc0d3420981860b8c00a80d105fe279c130826d04110bfe7a785251ea5030e00a924f0f660bfc0618faa85ff082c00a924f0f660e641b8898b1f5d0aa60f782a905c3007475542a983de035c01b82a91d590b760eb8eb285533abc0eb8eb305c63aac28f8eb484f30634073848104960aec170426185c6280c7d0420987320dc410482e301723f2a104c39906e202e47d74201873205741b88f1c83df09d40958506832f3c8404a8ed483233ccc04c8f3082d3075c7a0414da36e06ec7a3413d887605e2078d24b027a494a06bc0f101ae007425f4139a40a0fe2078c0d701e2006400e8275200d04261ca86211271040e3598f3481e3035c00c801d0d6609d480640d781ae141c0eb8fbd01723f0431089bb047a090c2328fbe81d708141d240d7806e141c06b86b303ae3f2206bc075249e1ecc3a4851d0d66035c7e682911f49035e3a4881303be023c1fd83f91f9e10cc2078193032203c40c740d194063eda065c61d0195033e3a588648187083405ac31f03cd027617582ff04c102361ca851080eb1acc7dd406b841a155a02ec0db07ca0f6a01bc42f006d01667f6801b21dd) (ReplayFast.packedGroup 6 0x11bc89d407f9f1a02c47be403180fe004413c803100f508e6150899d054508b687c80171e01087610e801d00363f42095c12b003a198a10ed03500323f4a095c65721f501ee095807a81a308740688f78843b007400d8f4a837f27f40df41e983d20b8475341e9802a005c7bc41e191d243ea0e7c02f037f2d84870407f804201fa0a2c40b062501fe03f800d028a06fc05c8f84837f01fc00681450e920c647c1826d1ef10516283807e8253105c52941118b5e169c26a81e080ff01fc0e785e7005e045c10184d51642044426782b905461bcc4074111839e24ac0e785e700fe080410e802f04060b0408b84bb08920fbc37f8023037e051409481111ea904a609481e9210504a6116903502523b4c12e8422845b09b4292824d1fa107a681f90811db6416421e825d07b2085c92781e8828b073c2f386ff07de008c03f8201005e080c1608117097611240ea81450a3e3d4c4f48eb484570b34168819900d20cdc20541e9908a21642fd86cd0cc906fe0e785e7089201fc0f481bf20ae149481e41bf839e179c03f81d5037e3e02114c29503fd08760e7820d822e135412f8321049d07a62f3844921aa3f140ea907a839f073c26f8b850059073e0e7820d0dfe41140f48f88841b073c32981e710e2280c87041cf841a08742e48229039e00b613c802c839f08742e485c3041a01fc0e7870f000e16b425786c508160a94181831108da1c2c2d58515010a1aa44d38185081e08f43cb41cf841a08742e4822900fe073a114c53b170a0c5415e86d30e050876106807f072a112437f8c57039f073c8248f57209a412c21e825d0d1e1c320e7c21d0a3e073a10ec51f214508361ca85e304f21124310820d18ae499c28f80011ffe412c8758f0f033607e2106c3950bc649f428f8040841709742a84201896a039c26a848109ee0aec46941f9842e20ba0f4d09910fe44b20f3d12d063244aa03fc02100fd075e25184bb12f501fe0af807e83ab00bc08b8203097624220dfc02f249e042612187a70f86071443c884c80ff0b8c04a807f208a412c292903280ff0b8c0df83ef0bbe0b8c37f807f0212073c2928f8908de44b20e7d14b10fe3e4a0dfd0eb0a3e43820ddc5e703a906e617882d8835f0a6419c41ad851e0de20a9c5a502a5037600180dc8353179c0544199a53213c20cbc581039d0656394834a8167179c059419187320dea0c7c39924f9061630e865a801b06f4006417b802e1a5a02ec4d500b905b62f180c482d74114782897b1fe9054e2ad8153093d05167ac8f4f13d23aaa094cf1d201627a482d410b8a56263a022c20f07b22db4022876c816b0aa4821408f8216003405a911504b23bec0068329011e04a2085c00d21e502d605a800d028a042c008801b12623fbc13a8f7e8217003408585071efd042e05a886b044a140c014845b0bd601241f688f50b5211fc1e084e506c2042c13381698e160a820a2c0b5055e003434c40b5801a43cc2e3800d21fe43cc1e98001155a47e420b83a3011f0c9c889406b916a4422006c06b001a007400c801504f23b02006c08f03ae00340b5408f806e023c035800d0162129c3a480b90292204c3fa8f2f02d2280c4dd823d0c423cfc0df809304c21c3c35183110e160ada047c0b5011e075c0588011003200540a2408f816a023c05881d7002200544988f2282d70c3478c406b811e01ac1868f1680d701ac047800d061a3cda0b0c23d137505661e188f509b613ea0a2c27912623b0a09acc570e1e1a844d3408f811e04d41a681d6826b04d400e816a826b02d42668145001a02c403e8037026a008c15e83150582280c277924f0e721cf444e87b3257a05645db843703d203fc0bf819504b61e7428a88171e32079c16383f8826b133409a8749043a13bc44e81ad1c8a204c21b8435140613d419f40b5801a02c40b08a030172058492787b301690586008801d1262454a05ac1bf016a082c31d82af1e490516006803702da457209ac01d035d023e0bd8135011e051419d81d6828b00dc00e81af0289023e0068257001a00dc0479057035e008c0b08ed8811f00341988037016200340d7802302c202e40478f40828b008c42b8145057904d609a80370586075a09ac00d006e04d20bdc17b0162004400e89310add05ee0bd81d702d505ee359806b001a15647a1416d801a00dc2ac8f2e82d7003419841358d664672081c1732309034e00e8019200901762ef84db07bd003600686ff00ba034c095405d81a6017206ac40f0c31034e4e1800c80bb017406a80d31e2d03560068161006e02c400680d5026a3cb47638857054e34d40c7816b019e3cea06ac1611e5a3c8c01485df011a215c79c82a704861f942ec405d80ba00340b0800d10ae0af418a8a03058a3c6a069c16100190176006805d01aa05840698857057a0a9c16081a9040a1d2450189bb01721fd4765823d06b63b3206ac03701aa040c1ea80e881ab0584762405d81aa00340b6817b094a04d442b82a700b905ee42b808d054e036c5018eca82db215c15380db03f103b6153885681ab003401b86b302c23cd2069c4a504aa079a02ec7490e8247a4563924f0fea1dd4120841508221e9c4c680d301aa13f40b6879300b9023e15e885705de0b4c0cc400d806e02c4006808f03c6005400e80ed0a8e080478a408f830a05ec04780370162)) (q (ReplayFast.packedGroup 6 0x1bfc2bb84390c3e043c4a685e11ef212ec7c083d307561fec5db838f07f604bc7c141538bc206da0a5c0df001e0e64096827d037e009c07c411987aa035a07cc01123c5037e07c80df023240e40ea87491002443c269838b1df1049624f8615094102fe1ea80be81bf03e406f80171df20466217800e821b043408bc6bf0645043e16a894d054a12ec0a940df81f2037c77c83d5017e003a06fc00f06aa037c01b86250a6e16cc1c18f77097611b457d805e81bf187c01582d5064604942bb810f01be0aaa07cc00f016b10bc87840838d6600dc876400f801e43e478083d5045a445442084cb2241003e007836d02f6138a007c00f06da020c77d85c720760f5442084d3222d020e25684e107aa02d2007c00f21e2442477c801707aa2104265910e801f003c04181171df63dfc2e383d501f1045e04184e107aa005c08b8be1087e02e47bb40839ef200dc870888d02b2054a007c14b21e63bec1ea839700a2009400780110e7221043ad84bb010600dc873408385aa25340e8819d0232011c102832303f60be40418068829713840a5839700a20094007801107aa045c42084cb017243b208bc2d502be132c3a487f505e613dc08b415f87aa21020a5c39700a2009400780111dea00dc870814b02b2057a0a5c02505aa052a0afc0db21e902d627780b482b712a47bf4159a1e6132c87d41558a3a06820a9c30300bd052e2f08202828b05fc25d894c812b474c5db8094827f012c04a410b83ea4452074c0e921fa00dc87140e9821601ac074910a821700dc245810a822f43ec0958ff30b3e4472085c037085e439a07cc43f17c103a687883d31df2005c05f40e587ae083c5f0812111fe10cc056832e81bb0f4c05f40db87ae2102060c001108247e42a640bf800221048fc83fc8167122c873409b8052401c0dd9016812b168421e825d12662092047c40f0e7a1e249438181117604fc1f881630ac6022203bc27b016501c649591a080af12947f94035811e0034888402d805244440dd91a4805300d426f84a1012a052c0168029006a137c4358b850942045c0738529093a12bc072829d078a12242418057033a0e2422485c9090e24148fa825104de01dc1c0855c80bb02f42c84035804200b4014809b0bbe112c02e85b102a601c401a80f9017e3cd488785d309660c1c36540bf806a055409580f9072a026c05f80c1072a02e428f91210132447a060c395006a026c0aa80f9017e04ac01680290bbe112c02e85b102a608541ca880d0ba6263c259835d0d961454153874924a647a413680db086608f47a38b5d0c0e0e7a05fc12b21f602e4501832d22ed026e0168029072a2da401a820101ba026c0a2815b025602fc80a8f35221e46741ec80e8817f00b402480350402026c095802902b2042c06084d509b60d1403680bf23ea028c129895910c225920acc02d009200d4100809b028a056c09587490fea211c92780010f66066c0ac80b902bd0566016845b044a0564435415fa36a01147a4415b82560e5487d8f1f22e202e4337917702da45d20a2c12b225e45248769001209e21247884035805a00a41ca8b69005a00d40168145044a0f0c1f685b110d61bfc0b54145840201ec07c800d028a056c0af849d0946065c16480b908e6446a0cbd03d0a5a41020afc6ff064205aa0adc0b91e01051605c90f881f3051407c41558aaa00b20a2c035005904462ef802904060b340dc806904c6111207cc14502b6044477981bf21ca438487481e50a3e128c00390ea818300b401484a1093a065c257806d01ca02fc051895902aa259204dc0f9005a00a42f3820305a20b3408b810b0182026c0c440f9805a00a42f3820305a2045c024816b02be03e20a2c145003a00048fc86ff005a00a4190816b093a128c257898d01ca226a0b5c02d009200a426a84db068a0c240364159805a00a40ac415f8052098c0d68444828b044478291290cde055c0f3912b0e8e0a9c329861d0e1e05141504111805a00a42f3811704060c84060825e81f316c40a9870b09660bd206ec0f901b901c601680290222177c228846916ba136c038415b805a01442288537116d03e6085802d024a14e40ad830f157e127a06ec0f901b904be28a81058412128207cc02d00a203e206ec02d00a2114414284690b8a136c097852709660374203403180623c0a06ec565115100c60dd8f46805b00840168037005a00c40828003055616cc12280dd09460efc87086830dad041600881cf0209034e00a8f1e816300440824031805a000c15585b3001a091406e84a30976137c1df86d7081e09e433a8ac702d500b6018802d01623df487885e3089240e406990e5089240e4887890f0f66236c77c40d38dfe03642f180d2816300c4016824f041a00341578a030fb100b637f802d0dfe00c406c80b1221a3df4887903902be439487882c911ce075600b8ef882bf43c42f380d3895a0752058c0d901a600c403f80d30062057c00e82550bbe003489e80b10f0a08d411e83030435095600e8031072a315c058415f801a4492069c0d300623d6c01785e704060b0408b84bb04f23d444f48eae81a700c40af85e7022e12ec01782030582034c00e88c320de41ac12e892b20da108c76a40d38bce414c0ea820101a5093e00182c2848b14dc31283950bce16cc1558477021902c603f80b1227a) (q (ReplayFast.packedGroup 6 0x24ac00885e703160e54013801f006200cc8d6919522ce187c024876b20ea026c7418e850bce009c03e82030582011c79c40338062007c00885e7031601dc01380330376078c78b8109139e0532019d19722b6097c05c91930ace3cb2018c01f002201dc2aa8072803f01440088033003e179c30f83590aaa057c359901f006246cc2a9908280a300440198395004e03e4501401f8022179c0c5803302be007a019c033009f1acc88f40338022179c0c588b50d6643ec20b90fb002201dc89080430bce062c45a80310c3e4a642c6811110ce447200fc6b3233a46843378f34802300440b6805d0023004403285e50c3e139c32682050c4209ac0198027003e43fc8c2917902ca454200fc0650c9a08142ff82d10bca187c135802702fa1884329807d00a2024400f804f22ce46b42698063014210848d240a18bca49f42f58040809f09ac326802702fa179430f85ff05a2280c00fc02701c2013c00f4091a0d241d40b2905480a3179430f91092226445c81d84d321e6105c1b340118066053c0089185230e090c12f80b923061a3c8a887f31e450046019814f002246b4121824922d5004600884d301de009c94c825f04c6012405e8591014a028415e8433025d0046019814f02be0044028907320ea41a483b809120a90146019814f004e223430f83230606172c15380f91036090c8ca91ab1e72469421c894a802300cc0a7815f01be097c13183870f8e00440288033004e053c16a80ab12ae13dc3d182990146475415f80a5068e10cc20983b281bf037c83b415f8172097a019c15f006605b60b8864c82bf0174019c03302da1acc8c7825f0172057c8c54033806605ec0b640639182065c14a8299053622f444c88d10486018a0cbc199084a0a7c45e8231118905ee32682050bca187c032862104d6097c0b880b905361a1421986b301a606740bd8197099a420a0cec1c50486249c84141978f4605ec8ea91b313e63d1a055c3230796255a019c03300bb187402e929904be175c003870f0b5a1b14205808103f5017601385e1017208ac101403382da097c02e86b30156034c50191b7234200cc84140d3803a034a048c417012105ee3d38c0d0f4647542a09071071e4172055c0b904c62234191895706060a9c10280ab236e46848d98f47087213e2055c243161e070a02ec25f04c6009c94c816d00ce0144359805d004e097c05c817b0b861f1c008805104c60e1c44682d50646255c27b80a3054e081414c81c701421e940cf883f01561b0c38286f5070a103c0cb91b31e8e03dc1ac4197848618da0bdc05100ce098c013861f035a07fa0b6c16d0a4505c6310825f0bae1c3c35181d882db003c2f2861f044e133400785e50bfe0b4430f826b004e05f4326816d0576215c00f416d801e1794310864d04d6097c14d807b0c521a120b2c01d0bca090c0b284170fd20e7206ac00709d6128c06a4165871e303431c415f8cde3caa039c0432229007e024801f035a0594034406580ca1f1a027c04f004e1ddc00f81710b960a2c1018073059a01a41318229098d053e00790fe8277134c4508a1d117104562cb90cc81fb236c31c40dfa0ea41cc0598ed681731784260406580a21154135806508c102ce1eb82ec815706d4436811481470df406f408387a60f547974065804e01940524043810600a4329800f008602cc87140438ca6003c04180290dfe422c0218f7b0aee10bc87e80a3206e016443f40a38ca6223430f8323129a0c0c07a85c902de145405c4043810600a4329800f06aa43f401392990dfe3fb477b805901fa40dc3a4881302761454299925307f2069421980490156028c8778263015a066402182a707360d0209dc4a103ae127a07ec0830052194c0078ef7253211b41aa90fd0c3e0b5419182f30b92440405c851521de168c881808103f6097a040c2f7045e020414d8184817303f424f40b38ca6020c014800f00b202e2041c0b30106439c7f790f3003602e2041c083016644248798fef0036194c0b685e70c3e40ec09d8f7f04ba10f443f87490f0a423c409885b16c60b74889413b8352445c16085e70c3e40ec8848e051c1201f477d8047808e27a208dc5e70405011e00d800103362d545db811b09761344262814f027610cc1e683f70086011c20a841102bd02ce059807b017102ce04188b50166122c03d80830ca605b42f3861f044e12a4927887f0e921cf43e1802310264a1c09f40b38916194c0b680b30d6643ec02bc0571e06079488e40b38bce187c94c81ab022102c60898c0d034d020e01b80b10106439a058c65302da02cc31283950bce00bc1ba861f058202c40bd81971efe40ec12e8332832f1acc87d80571e0607940bfc91f223905ee03383e6816700dc31280b282db003c0b5c52321fd02ce3b980b280af015c87d414b86ee052a0afc2870ea1052e1c382cf02d104be0bf860c81bf0c0408a400f801e037c87c822d017e3c02096c13108ea20042dd410f9002204c3fa83ac81bf003c1d380df07de10e40a58277021e1bfc06c8577025a057c12e812f04e22684819412f801e037c0a5810f02be10e41f786ff01b204bc0b584ad10fd05ae20d84a3087205ac13c821c82d717c4402903d02a640fa0afc27d02b309e4068412fa06a3de412e8c67250e1fec27f90fa821f037c0a5800f025a043c0df827c821f) (ReplayFast.packedGroup 6 0x8c4047404d80ca0074004801f007601348c3887f04ba42e442b82a70aea02448c2404d803e0024032801d03760134011892b014646aa026c02f0bce24ac0bd403b803a45e42f3802f00c5007e032801d00760134359801f140626ec0a18fcd047a3f3c12f86a30309013600f800900e900ee00f800900ca01d43598fb1037624ac7e6401f80ca007400f80f7003e1acc0048065007641c430f805f121500ee00e84cd0e92185c40091a3095603048ce800b150a097a00fc06500121acc00f803b00ba179430f90670376013202ec03b00ba419c8c8888d11020c0c011851d02dd017601d85e70376187c026c92b210500ee00e8a03009a00ec8c7825f0bae1a8c049403b803a280c02685e513760e5401782af01520104160803b0046215c1538157018a3d1a01dc7390a3a05dc118803a809b1ce491e924f0f861d24409805d009a464202ec739247a493c3e18749102601e4026c87f027e008a00fc6b300ca002400e8a0300e24602004c065012a007c0048fc300063ea42f2801d00ce3ef41e9804d00b9019e2f28623102101363fc811c8013019404a801f001217941cb801d140603148d6400980ca025400f804d0bca0e5c93e861f0012019c2f5869480cf0e5c00e80c50211002603386230bca0e5c00e84d301720a941ba8303001202dc45d850b113902e62698067072e007416088c3016f179493e8ee907161fdc90d80b70bd61a4205bc0c50229013600f809500ca000c2f28397003a280c0629184803f025400f8fc3012a007c0268f5d0a5e0b54032801d0c4a22341508303054e19b47df8233047a16fa026c01f012a01347d48065003a2284501843318723efa026c095003e0134032405d8c3e3d72026c02f0bce061c7df80fd1d61007e04a8065003e017431280b70c3e017c2f091a7003a013432a40b7803a41dc05b85e10dca41ca05bc397123e315c0a7405d80ca025400f862500ba461c0b6907680bb007402e906105aa22341918303054e08cc336823d01c6461202ec5e70c3e189405b825d12561a5483a84231dad007e04a8065003e017400e8067235e119c869405d803a134c05c884107aa3cea00fc09500ca0074033891f003e179c8c390b90f0a04040b28234803f007448f839718ae01748c391ab005e007a02ec067003a097402e81018c4a20cc501843302024612055c2d50446048c0b44095812a019405583970183179493e80c1003a1d245018801024e179430f80c52105049e2648040818300743a48a03100212ac02040ab803a000c2f2839714061acc062918e812b0254032801d0156049c00e86b31ec6187c2f08fc907a6030475c41278d66247c3a68fc88157049c0b39299003a493c50187a70d6642148db888d015609cc149828d03d5059e00e874914062004255804102ce24da093c43f00be00744938be10d660f4c48f907e812b025422f86250d66049c4958fc91f9a19bc75c409580ca0254359818b0c4a0074833852f111a0c8c18182a7103619b411e85bf231d062e00e85e7005e187c495801f210505b629780b6812b019c1cb801d14061acc0b68095125643720b6c73d23a646448c78785104a118c0b2c23d046d025639c85e7005e02a4160817704ba01e649591b680cb019404a80791f3a05b40f185e502ca187c82a416582ca45aa0b6c06500f23e7404a916b03c645a40b2805f20a90596276915a80f312c419d8065012a05942f2861f00f21acc39d916282cb059439d861722c1025603280951f3a078c8b5816d22d2179430f905509a62274501837282db019c856805f08ce415204ac4b1067605b42f28397012905b60328585087e22740b2c4cb00f2017c8bb414fa0ea41dc0a79072828b13fc2698831232d042683a8ed70ae241ca02fc25d087e22341818815028a017a01ed07520ee00f476b40eda0da3b542b8906a80cb019400a85b91e2d038616a81a880cb019425f40978bca080a032c06502da17941ca8097018a00bc92780e0812f17941ca8095940603141ac406582ca062c032914f22ae454421e85990e72493c3a48023247a1f0c409813e80cb178430f802f011a01948b4905522ce05ec12e809701da15d2032c61f0ec200bc032924f0e7a04248b9887f012e012c04a418b82ca062c8a7915722a610f41a8809122a9062e0c5916522d2456c21e83511256459a0c5c92b0b0a1acc237917482fb45fc237917c82f7493c0bd8109235505ee237887f232905960b2800302d905960b2892b02d905960b2816d8ade45420b2c16522ce11bc8b441658c4a02dc0338165216611bc39f41658bce02a4160861f005e1614359825d066641720a7c43f06a105360628fa0825f09f47e541118fea044204ad287012904a682d815d1fa504461e983fd108103de21d9253092a1cea070c10922cd037e11e80d4819b08140fe40b989a6185a030c43b07aa04a201ec2431482106405c87bb007a018205cc43f04ba0ec452040a58e9220044188617234500ee3a0803b0f05028e39c923d0e92204c92787c3027d028617d83e303f102462eb861d087a0974144823d148203343de840f10a607244824051a306461c8c2805106a101de20780f680cb3c548b0915f143e097422040639256007c8ca405da19a3ba421190ce80a3207c7d44047895e07b2019c043220900c62f2818e803f493c31c40118022)))) (q (q (ReplayFast.packedGroup 6 0xae87d80191102410c25680c28033441c001910f005e43ec2f281e112562d1c20b911e801700240ad8009001e05ac0048395005e002c00c800903ea002400589c3008500663bb80728017179c004800b0046006488a90f3221212b443f801f8c3e40ea00cc009001607d401186b3221e078434e400b8012042c01780090422010a004c009003e0064005802b03d200c42f283990e92280c0a68111008100ae004800b003e00640ac8749140600ac0a9802d02223ed413e8fc6805b3e6c13e8fa2805704bc7db4019801200a40058fa71f3214947d6839906f600a47d3929908da00a42928fad003a011a005c0090dfe0024015800b005a06441cc83710c4210bc2f2861f04f2097c132803b0a2a00fc00c80151d7500fe3b480ec805b0024015800b085e008c2f283990096026401f84d301a600b48ce80dd22c500fe01881810bca01340c088c30e7200b416092bd054203ec42082a723da020c01f8f148097179402584d301a6280c01691a0809700c40c085e50096013601c82c280971d24501802d1002457c1c58f30807700a42508151024900e621d875507e6145416087e1093d00ae00486ff0016007c01180090aee00e4015803b05e614bc446894d0096126422b404b8c3e1724028894c807741bc21d8279043a05e2015d29908da10fc02f803b003a00ac30b84bb093a128c32083d51da900ee01d80190252414a01dc02b20a500e600486ff0072007400f800b0012077c2bb80230e92119c409803b0976134c25091a30a2a015201dc01d249e1e9c39c92bd0e9204443fa818101de00a446180fb058206c416f82a1054a0a9c18191e9043e22ec123823f048214542a484a1093e049407a84a30ad60e8c08383cf04321ee43db819500b61ae45a2403980121bfc00f800b0012008c01c84bb09a6128428a91770302082c8b140398016007c011803b0072029400a8f488073002c00f80230076002401c9160807710fc12e81ef03ed00e621d88310ffa1dec014827709a603bc1cc86ff2532068c011846d030219e45958b2305821b5415082a51652229435c85e103b5007e21780088017007c004800b0bca187c0149051085e417c292819120c5007e004800b0bca1bfc21780d9003e00e400e802c80731bfc21780d9003e179401481dd005b493c4dd87c3005a0b0415082a5054e0c0c8f680cd047500b611e873d250e1d2440981811186160c25d82310942021c28a80ad02820fe40b18212803f10bc01482c3140606448be400b80720074004802900160fbc13b86ff0aee036400f802d0a4a00a494c919120ce463c21e895f007500b694c81810059007e94c8029003e012c832861f0a5e22344a6895f0a4a172426b84dd231a02bc08f864f0dea045c24f404b80960b544a6895f06d2135c0264051821a127a026c2790265012e01485250122418a00fd29908da007401481810a3e007c8c68047937608f42d584eb008e001a00fc43d003e2caa01cc0090052455c0048029040e002c00483ef0dfe4a6423680d90057097421e80f1005500b6014919108da00ae21e825d0416205428a8303093e1a6c151401f8e821dec36c86db01fd002e00580090dfe15dc00f801d005210bc82f82d5064622344a684dd054e0c0c26b866d22fa08cc11e857a803f0074014801f22fe08d43c2817d060608f40a980f2803f03bc00e80290a6e0aac31285b3024a128c34182ac80170024014842f229d00260328009003e00b47d9800b1eba00ac16a80390096025c7e0404b88720b5400e888d05420c0c153866d1f7e037c1194039805a007c0058f5d05aa00ac08d8fa88017007c01680650072179401e8fbf04be05c40628265001607fa01ec01d140500e6016801f00723ea40048fb300ca00747e082211f8500e600f8009005a3ecc03285e70376061c7df402d805a012c00f80390bca187c83c4039807a00b6025802d003e0024032801d0072466421d804d0046215c1538051235a00742be80cf2351014600e80611e79013621d873713de26ec118823d011d00e6025802d003e0024032801d233200e40118857235e0a9c12e8575012246b201cc43b003a1d240c087370e7a494c400881310b64a1c28c851b064a00e4044841104fe06cc2be889d0b3a130c05d80c90ca220d4392865d1d15012e026804b0bca00b400f800900ca007430f90690876179430f8ed707aa0184320832720e9013601684d300ca007439d8009003e012c01684d300ca01348c9825f06e2002c542404d803a1082025c04b007b00b400f800900ca013421d803d003a187c446832300be178418182a7234e19b41e991ab064e190201ed0770122007401e404da0d2017c8cb404b803e00b4004814500ca00743fc403b815e0352016c01f00120194016803b0096418430f85e50bc2461c0488050809700ec2f3861f037624ac83a403ba2f20384834402d803e0024032803b009a1794016805d001649f4791804b10ae0c5415387e704960284807405d80ca002400f803b009a00b40258857062a0a9c12f824b150a403c8c180a11e45012e0328009003e00ec026802d003a280c081402da53218842f280ef003e00240328395005e06ec05482c1059a017401188570eee0a9c0258069150a24ac016809b01423ce2025c04b10ae05d419b81f1028e1d6202ec01d13761ce45a3823d02ee) (q (ReplayFast.packedGroup 6 0x44a44de803b225600ac782404b801202ac01a800d00c1011e0148001224500d600480ab029600a41cc848d006a011c00080530a4a44d404c89bd0077175c0a5803b0e1e02bc025403584f200240558001006a0092025c0cb0d8900d600080ab00ba014402d8525006a012c7ff4051800202ac02e83990132017c00080ab0732026402e80dd02923c3201ac52500020e641b8914480131bfc004401f8732002e0138b688013008402880030012000401a8025001604f2004c02900a2000c0048001008e09e4891852500ba44d44dd873d0bae08f45db8261003e1c3c188830b0d4603aa028c39906e20142030c00121c1016e28f90ea80a3012402d8051000200a4246805500a5014613c805b00ba0144023405d800219d2028c05b0002017403087490e7220043ad806302920142031d1291fea150c782405b809e1794326826b035a016a030c061208a064416540618e92147c0889049032241ea02ec05f00ba40d202fc7490a3e0444874819122310176870804f0bfe09ac160813b21f5010e02189ae80b7013c2f74059809a0b5a019c5d70065015e010800d001d004e2de80130ef901561aa802500ae0154823405784f2448c02b91351e0e00541aa851f0049015e7838ff70bae015c1bb838706fe1c3c075405781de08e41538327068101568918525226a09e40a585d7000e12bc1f4861d00761c3c08f80af0c9d014e016802921c5014678883631e19013e0138002809b0af430e831510ae1c3c37e835f0816215c15e82ef015e032a023c00100490116131825e8057090c0154025808a0094892404580424392012c025227200a489881491e11010e0219131087a44da021c43f087644f2020c00f21c500d600b80351f1d005e00b801b8042000a00bc045002e10bc7c64017808a3e241cc801706e23e540148f8b02ba3d3400d827c802f01147c88f890082005c75440418052011406e8f8a807f134c06d40398d66453201bc5c90b86244201ac6b31f2d00ae1eb83430d9e0ffa012c6b3227d000600680010033008401b400180020064012802100121acc2aa80432241009600c8001004a008400483950d6615541b88056804b0064010832a803300840008029003201cc0108555001100660008021001208941e685e3005244241ca90f3018a444c20b855509720e8477d88731fdd000600c8001001a00840b54001801a0e6400c8025004209e477b8031008212e487e83990042493c3a4851f00021ecc42287f52206066c04c8039220100660108037001a009401585d70042003c30d801909ee0aec12582c106060d4c8ef8253000e1c3c2c684b706261b142748193006a0b9c04e40198042003c01f8047003e05cc3518315003100fe007861b000e175c38780090732126c25784b30b5a1b1415882b5007e10b409a404b849a0442015c0210056012c0279112809700ac025802100d5012e012802b0042105c174804b1386008c02682e51df5013601084e10042171a025c41705d20084023874905223bea023c01b0c1204aa015c021004a00ac010839904f212e400781df0a3e0dc4074402b805602fc77f4025804a0116010800d00110096006802500420db2012c00d004243bc023802121f60e6413c8feb06e243d40248ef500f601140728025206901061f7802103be03a401885d30081011e00790ee808b0b24249403f80da02140e5845d0e360e0c01f80688083188c5c8403f84ce0b6c053403b85a60c441524039802e011201ac1930b1e027a019c61d120900c60078032805f003c882402da1ce00460088002803f175c04940098012007c7bf839900523dec00783711f0200b47c181cd000e3de40688f4b09460f4c1d1824d0fe900b6004801f1efe0e640148f7b001e0dc47c080031eee00dc03f802d1ef2034420b86e2805b002400f8f7f073200a47bd800f06e23e040018f77006e01fc0c680e71ef2145425d841702720c5a00fc4a90013002400f802d21fe000c8738037221200d40469113072a43cc20b80b1011500b6001848b04ea141c359812a805743dc00b8efe803f0024001802b21ce00dc88490f3222e00b4889801f082e202c4f891c50dba2822016c037221200d40e9800e8057000c245802b0d6603dc13a812a805700dc45a401fa1e6442419291128033188438786fd0e3a0622004c009001e00a40164009800600a400490e321de00648818131006e09e487e805904d90066014800921c6044c0e68059249d00261cc862106de00a4074843b0012438487485f1001709e433a4009887604b2001c003001200647bf80291ef6003c2178f7d1ef2064413c8f8301a2147a001c009003200ac879800b003e43fc1ca85e300064424017927d095a2d1c20b86b48057007c0048029005600b613c8032805700a4015842f21f900ae01490ef095a00a428f81912205007e00c8009003e43cc00785e50c3e1bfc84480b5206a060487d84d3001e00e40c7401f8012003c2f280190056007c00785e50c3e00b42179038805b003c2f2818f0c0a06440e0903e80570024015802d095a003c2f2818f085e1d2408886c0805b12b421d87491002043c2798f028057002400c911709a612b442083d51df5006600484a9091a002c00486b321f6006401590970156410c0aa910f095a1d2440084ab02fd00ae004848d00161acc0158053221d) (ReplayFast.packedGroup 4 0x400c4e487a3107217dc36886cf003a27a4828402b80fa006a00fc001001a00a489980290002007c02a802121c5007e0008017004200a489b825d000a44d4347848d00a6090c1a886350866010c20786d6801b00ac00d802b001a007c0078027000a0e6407c8037140600d201bc399004e03e400282d506460a9415383030cda45b42fa8f1a803f007c0154035a2ea45b478d803f20b100ae01a802b001a00140009129225602cc782402b801a0084007800522de45dc8b9802b1e3900d6010800e801b0034010803d001d007616a846a801b0084217800f003a001401b800d2362046479f400d801a00d201bc00502923cc201ac00502923d12006c3d3003a035a002c021006e003401a8005085e009401d801700120244896403b8052448c313839900fa06fc782874904fa211c89680992252031c1eb847b024100de002803500c1001601a80290732001400081bf0082438c04c80dd21d1001601a800d003a001c19084af00de16a4002803b0049001600384af0e1e0e6462b8537000a00dc082403b87de002400384a30e1e0e6462b80290bd204143528182806b4a6400181530886097c05e8035010207ca01ac04d2532000c12f826312ae013c0248590802b00540a4827d22590026010800902960e64055803500c2011c025912f06e2))) (q (ReplayFast.packedGroup 3 0xc2178008800710bc0058021001e000c0068025000a005478240058006003401280050016008400789fd0a4a452c08c8f0e801b015c005c00d0007002c010815f000500360008029085e0094002913504f2008489185250061002e006801700160014014918d085e00848bf8525005d002e00b8029003e003400283990016462437f80210006013c88182b31e4e40441ec82170026418c190825f008a0c8c4ab82a700ee06ba005c01f0036005c014801f001a0e64024800b004e1dac018852506aa45ec2b38f20802f00a400f800d000a0e648a9915522ae4564347802b002e012400580271e261dac018807b042e) (q (ReplayFast.packedGroup 2 0x58409b4007800600340039141064e06f400481bf000e05843418003001a13ac8a04007801206f40df800d0072000c1f7804d004614740d580590bae1c3c003831101d6128c901840f09d60a5c019400d807a0022005c019000606f400886b3140626ec11e80e322990026001836a800b000c01080108007) (ReplayFast.packedGroup 1 0x2001400380210002000c01680110915001e0048007004900264fe800b000600348a0870f0bae001c01281bd037e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36688 : (runProg 6 (evenMask 217) (s36688,get4 s36688 0) p36688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h68 h70 h73 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36688 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3651,(R Z7225 u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z986 u81 81),Z5031,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1905,Z5506,Z1905,Z1905⟩,⟨Z2664,Z6371,Z2664,Z2664⟩⟩,⟨⟨Z309,Z3875,Z7388,Z309⟩,⟨(R u32 Z1210 32),Z5145,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z5721,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2834,Z6632,Z2834,Z2834⟩⟩,⟨⟨Z543,Z4774,Z7533,Z543⟩,⟨(R u96 Z1458 96),Z5261,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z5868,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z6802 u68 68),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z735,Z4934,(R Z7774 u123 123),Z735⟩,⟨(R u96 Z1649 96),Z5363,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z6178,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3706,Z7293,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z5058,Z1022,Z1022⟩,⟨(R Z1950 u6 6),Z5550,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6416,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z347,Z4068,Z7417,Z347⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5181,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5767,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2869,(R Z6696 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z573,Z4827,(R Z7562 u123 123),Z573⟩,⟨(R u32 Z1530 32),Z5283,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2317,(R Z5970 u68 68),Z2317,Z2317⟩,⟨(R Z3262 u123 123),(R Z6848 u68 68),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z771,Z4951,(R Z7810 u123 123),Z771⟩,⟨(R (R Z1735 u33 33) u50 50),Z5393,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6228 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,(R Z7132 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3793,Z7316,(R Z162 u3 3)⟩,⟨(R u21 Z1100 21),Z5075,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2001,Z5597,Z2001,Z2001⟩,⟨Z2777,(R Z6544 u98 98),Z2777,Z2777⟩⟩,⟨⟨Z389,Z4400,(R Z7459 u123 123),Z389⟩,⟨Z1360,Z5201,Z1360,Z1360⟩,⟨Z2197,Z5804,Z2197,Z2197⟩,⟨(R u122 Z2992 122),(R (R Z6754 u68 68) u98 98),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4877,Z7613,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5309,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2348,(R Z6016 u68 68),Z2348,Z2348⟩,⟨Z3323,(R Z6870 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z904 u17 17),Z4978,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1809,Z5429,Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z6274,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3828,Z7363,(R u70 Z284 70)⟩,⟨Z1173,Z5107,Z1173,Z1173⟩,⟨Z2025,Z5676,Z2025,Z2025⟩,⟨(R (R Z2810 u51 51) u53 53),Z6582,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z4751,(R Z7491 u98 98),Z504⟩,⟨(R u32 Z1420 32),Z5230,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u123 123),Z5836,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3052,(R Z6780 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R Z670 u73 73),Z4913,(R Z7744 u98 98),(R Z670 u73 73)⟩,⟨(R u96 Z1606 96),Z5339,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z6136,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,Z7063,Z3359,Z3359⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5004,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1852,Z5480,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6330,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,Z7194,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7252 u98 98),(R u65 Z24 65)⟩,⟨Z991,Z5035,Z991,Z991⟩,⟨Z1920,Z5524,Z1920,Z1920⟩,⟨Z2672,Z6375,Z2672,Z2672⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3879,(R Z7401 u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5152,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z5743,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2838,Z6638,Z2838,Z2838⟩⟩,⟨⟨Z555,Z4780,Z7539,Z555⟩,⟨(R u89 Z1498 89),Z5265,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2279 112),Z5872,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6810 u68 68),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z739,Z4939,Z7782,Z739⟩,⟨(R u96 Z1653 96),Z5373,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z6194 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,(R Z7097 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7299,(R u65 Z127 65)⟩,⟨(R Z1038 u68 68),Z5062,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u70 Z1959 70),Z5562,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2748,Z6424,Z2748,Z2748⟩⟩,⟨⟨Z351,Z4148,(R Z7444 u98 98),Z351⟩,⟨(R Z1328 u25 25),Z5185,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2159 u58 58),Z5775,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2882,(R Z6735 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z591,Z4850,(R Z7591 u98 98),Z591⟩,⟨(R u32 Z1534 32),Z5289,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2327 125),(R (R Z5990 u68 68) u98 98),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6852 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z775,Z4966,(R Z7821 u123 123),Z775⟩,⟨Z1770,Z5405,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6242,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,Z7138,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3810,Z7326,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1137 70),Z5080,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2009,Z5612,Z2009,Z2009⟩,⟨Z2782,(R Z6550 u98 98),Z2782,Z2782⟩⟩,⟨⟨Z471,Z4560,Z7464,Z471⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2202,Z5811,Z2202,Z2202⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6758 u68 68),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z647,Z4894,(R Z7621 u123 123),Z647⟩,⟨(R u32 Z1578 32),Z5313,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z6104,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3327,(R (R Z6879 u68 68) u123 123),Z3327,Z3327⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4985,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R Z6286 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,(R Z7161 u123 123),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3854,Z7370,(R u70 Z290 70)⟩,⟨Z1192,Z5122,Z1192,Z1192⟩,⟨Z2029,Z5687,Z2029,Z2029⟩,⟨Z2818,(R Z6594 u123 123),Z2818,Z2818⟩⟩,⟨⟨(R Z508 u73 73),Z4757,Z7495,(R Z508 u73 73)⟩,⟨(R u32 Z1430 32),Z5236,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u123 123),Z5848,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u122 Z3092 122),(R Z6786 u68 68),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z692 u6 6),Z4922,(R Z7750 u98 98),(R Z692 u6 6)⟩,⟨(R u32 Z1627 32),Z5345,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),Z6144,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z7072 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5013,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5488,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R Z2626 u123 123),(R Z6341 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3619,Z7202,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z7260,Z35⟩,⟨Z1001,Z5045,Z1001,Z1001⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨Z2676,Z6384,Z2676,Z2676⟩⟩,⟨⟨Z333,Z3885,Z7405,Z333⟩,⟨(R u96 Z1235 96),Z5161,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u57 Z2086 57),Z5749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2843,(R Z6648 u123 123),Z2843,Z2843⟩⟩,⟨⟨(R Z560 u73 73),Z4795,Z7546,(R Z560 u73 73)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5269,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u112 Z2286 112),Z5922,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R (R Z6816 u68 68) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z746,Z4943,(R Z7792 u123 123),Z746⟩,⟨(R u96 Z1657 96),Z5377,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6204,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7101,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R Z7305 u123 123),(R Z139 u68 68)⟩,⟨(R u21 Z1044 21),Z5066,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1971 u98 98),Z5573,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6436,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z360,Z4212,(R Z7448 u98 98),Z360⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5192,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2166,Z5783,Z2166,Z2166⟩,⟨Z2892,(R Z6741 u68 68),Z2892,Z2892⟩⟩,⟨⟨(R Z616 u68 68),Z4861,Z7597,(R Z616 u68 68)⟩,⟨(R u96 Z1548 96),Z5301,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,(R Z5998 u68 68),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6858 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4970,Z7833,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5415,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6258,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,(R Z7143 u123 123),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3818,(R Z7353 u98 98),(R u65 Z233 65)⟩,⟨(R Z1143 u85 85),Z5087,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2016,Z5658,Z2016,Z2016⟩,⟨Z2786,(R (R Z6562 u98 98) u123 123),Z2786,Z2786⟩⟩,⟨⟨(R Z480 u9 9),Z4680,Z7470,(R Z480 u9 9)⟩,⟨(R u89 Z1397 89),Z5216,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2208,Z5815,Z2208,Z2208⟩,⟨(R u57 Z3003 57),(R Z6764 u68 68),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z654,Z4902,(R Z7734 u98 98),Z654⟩,⟨(R u32 Z1582 32),Z5327,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z6112,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z7045,Z3335,Z3335⟩⟩,⟨⟨Z923,Z4994,Z923,Z923⟩,⟨Z1820,Z5470,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6310 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3542,Z7174,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3861,(R Z7375 u123 123),(R u70 Z294 70)⟩,⟨(R Z1197 u85 85),Z5133,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2041 48),Z5704,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,Z6606,Z2823,Z2823⟩⟩,⟨⟨Z518,Z4761,(R Z7523 u98 98),Z518⟩,⟨(R u96 Z1444 96),Z5248,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z5858,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 Z3139 125),(R (R Z6791 u68 68) u123 123),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨(R u70 Z702 70),Z4926,(R (R Z7757 u98 98) u123 123),(R u70 Z702 70)⟩,⟨(R u32 Z1635 32),Z5351,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2404 48),Z6152,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7077,Z3397,Z3397⟩⟩,⟨⟨Z970,Z5017,Z970,Z970⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨Z2647,Z6350,Z2647,Z2647⟩,⟨Z3635,Z7209,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3675,Z7274,(R u1 Z43 1)⟩,⟨Z1014,Z5054,Z1014,Z1014⟩,⟨Z1932,Z5545,Z1932,Z1932⟩,⟨Z2680,(R Z6396 u123 123),Z2680,Z2680⟩⟩,⟨⟨Z342,Z4028,(R Z7413 u98 98),Z342⟩,⟨(R u96 Z1244 96),Z5167,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z5758,Z2110,Z2110⟩,⟨Z2864,(R Z6668 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z565,Z4816,Z7552,Z565⟩,⟨(R u32 Z1520 32),Z5274,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,(R Z5960 u68 68),Z2304,Z2304⟩,⟨Z3236,(R (R Z6842 u68 68) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z761,Z4947,(R Z7801 u123 123),Z761⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5386,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),Z6212,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z7128 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3761,Z7312,Z158⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5070,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1989,Z5583,Z1989,Z1989⟩,⟨Z2764,(R Z6536 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z378,Z4236,Z7454,Z378⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5197,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R Z2184 u98 98),Z5787,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u122 Z2988 122),(R (R Z6746 u68 68) u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z622,Z4866,Z7605,Z622⟩,⟨(R u96 Z1559 96),Z5305,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,(R Z6008 u68 68),Z2339,Z2339⟩,⟨Z3319,(R Z6864 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z5422,Z1798,Z1798⟩,⟨(R u112 Z2482 112),Z6266,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,Z7148,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3824,(R Z7357 u98 98),(R u70 Z277 70)⟩,⟨(R u21 Z1161 21),Z5097,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2021,Z5668,Z2021,Z2021⟩,⟨Z2797,Z6574,Z2797,Z2797⟩⟩,⟨⟨Z498,Z4736,(R Z7477 u123 123),Z498⟩,⟨(R Z1411 u123 123),Z5222,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2224,Z5832,Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z6773 u68 68),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4907,(R (R Z7739 u98 98) u123 123),(R Z665 u73 73)⟩,⟨(R u96 Z1602 96),Z5334,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6120,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7058 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z932 u81 81),Z4999,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,Z5475,Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z6321,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7188,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 Z298 70),Z3866,(R Z7381 u123 123),(R u70 Z298 70)⟩,⟨Z1201,Z5140,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z5711,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2830,Z6616,Z2830,Z2830⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4766,(R Z7527 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5256,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z5862,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3151 125),(R Z6798 u68 68),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R u70 Z714 70),Z4930,Z7769,(R u70 Z714 70)⟩,⟨(R u96 Z1645 96),Z5358,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z6164 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3425,(R Z7085 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z980,Z5021,Z980,Z980⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5502,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6364 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3644,Z7219,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R Z7248 u98 98),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z5032,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1912,Z5507,Z1912,Z1912⟩,⟨Z2666,Z6372,Z2666,Z2666⟩⟩,⟨⟨Z310,Z3876,(R Z7390 u123 123),Z310⟩,⟨(R u32 Z1215 32),Z5146,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z5723,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2835,Z6633,Z2835,Z2835⟩⟩,⟨⟨Z546,Z4776,Z7534,Z546⟩,⟨Z1466,Z5262,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z5869,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R (R Z6804 u68 68) u123 123),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z736,Z4935,Z7776,Z736⟩,⟨(R u96 Z1650 96),Z5366,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6180,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7090,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,Z7294,(R u65 Z69 65)⟩,⟨Z1024,Z5059,Z1024,Z1024⟩,⟨Z1953,Z5551,Z1953,Z1953⟩,⟨(R u113 Z2719 113),Z6418,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,Z4084,Z7418,Z348⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5182,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z2870,(R Z6731 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z574,Z4828,(R Z7588 u98 98),Z574⟩,⟨(R u32 Z1531 32),Z5286,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2318 u61 61),(R Z5974 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3264,(R Z6849 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z772,Z4952,(R Z7813 u123 123),Z772⟩,⟨(R (R Z1736 u33 33) u50 50),Z5394,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6234,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7133 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3794,(R Z7318 u123 123),(R Z163 u3 3)⟩,⟨(R u21 Z1102 21),Z5076,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2002,Z5603,Z2002,Z2002⟩,⟨Z2779,(R Z6546 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R Z404 u68 68),Z4512,Z7461,(R Z404 u68 68)⟩,⟨Z1368,Z5202,Z1368,Z1368⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6755 u68 68),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4878,Z7614,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5310,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R Z6022 u68 68) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,(R (R Z6872 u68 68) u123 123),Z3324,Z3324⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4979,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1812,Z5430,Z1812,Z1812⟩,⟨(R u113 Z2506 113),Z6276,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3524,(R Z7156 u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3829,Z7365,(R u70 Z285 70)⟩,⟨Z1180,Z5109,Z1180,Z1180⟩,⟨Z2026,Z5678,Z2026,Z2026⟩,⟨(R Z2811 u53 53),Z6584,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z505,Z4753,Z7492,Z505⟩,⟨(R u32 Z1424 32),Z5231,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2237,Z5837,Z2237,Z2237⟩,⟨(R Z3075 u58 58),(R (R Z6783 u68 68) u98 98),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z671,Z4915,(R (R Z7746 u98 98) u123 123),Z671⟩,⟨(R u96 Z1607 96),Z5340,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z6138,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R Z7066 u123 123),Z3384,Z3384⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5006,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1865 u98 98),Z5484,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2613 113),Z6332,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,Z7195,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7253 u98 98),(R u65 Z27 65)⟩,⟨Z992,Z5036,Z992,Z992⟩,⟨Z1922,Z5525,Z1922,Z1922⟩,⟨Z2673,Z6376,Z2673,Z2673⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3880,Z7402,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5154,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z5744,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2839,Z6639,Z2839,Z2839⟩⟩,⟨⟨Z557,Z4783,Z7540,Z557⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5266,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u112 Z2280 112),Z5883,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u61 61),(R Z6811 u68 68),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z740,Z4940,(R Z7785 u123 123),Z740⟩,⟨(R u96 Z1654 96),Z5374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R Z6196 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7098,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,Z7300,(R u65 Z128 65)⟩,⟨(R Z1039 u68 68),Z5063,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u70 Z1960 70),Z5563,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2749,Z6428,Z2749,Z2749⟩⟩,⟨⟨Z352,Z4172,(R Z7445 u98 98),Z352⟩,⟨(R (R Z1332 u25 25) u58 58),Z5186,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨(R Z2161 u58 58),Z5776,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2885,(R (R Z6738 u68 68) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u68 68),Z4851,(R Z7592 u98 98),(R Z612 u68 68)⟩,⟨(R u32 Z1535 32),Z5291,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R (R Z5992 u68 68) u98 98),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6854 u68 68) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z4967,Z7823,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5406,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6244,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3813,Z7327,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1138 70),Z5082,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2010,Z5648,Z2010,Z2010⟩,⟨Z2783,(R Z6552 u98 98),Z2783,Z2783⟩⟩,⟨⟨Z472,Z4576,(R Z7466 u123 123),Z472⟩,⟨(R Z1381 u25 25),Z5212,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2203,Z5812,Z2203,Z2203⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6759 u68 68),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z648,Z4897,Z7623,Z648⟩,⟨(R u32 Z1579 32),Z5317,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z6106,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,Z7039,Z3328,Z3328⟩⟩,⟨⟨Z920,Z4991,Z920,Z920⟩,⟨Z1817,Z5459,Z1817,Z1817⟩,⟨(R u113 Z2513 113),(R Z6288 u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7163,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3858,Z7371,(R u70 Z291 70)⟩,⟨Z1193,Z5127,Z1193,Z1193⟩,⟨(R u48 Z2035 48),Z5692,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2819,(R Z6596 u123 123),Z2819,Z2819⟩⟩,⟨⟨(R Z509 u73 73),Z4758,Z7496,(R Z509 u73 73)⟩,⟨(R u32 Z1431 32),Z5237,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u123 123),Z5849,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3103 u123 123),(R Z6787 u68 68),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z693 u6 6),Z4923,(R (R Z7752 u98 98) u123 123),(R Z693 u6 6)⟩,⟨(R u32 Z1628 32),Z5346,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3393,Z7073,Z3393,Z3393⟩⟩,⟨⟨Z967,Z5014,Z967,Z967⟩,⟨(R Z1869 u68 68),Z5492,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2628,(R Z6342 u123 123),Z2628,Z2628⟩,⟨Z3620,(R Z7205 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,Z7261,(R u1 Z37 1)⟩,⟨Z1002,Z5046,Z1002,Z1002⟩,⟨Z1927,Z5542,Z1927,Z1927⟩,⟨Z2677,Z6386,Z2677,Z2677⟩⟩,⟨⟨Z335,Z3886,Z7406,Z335⟩,⟨(R u96 Z1236 96),Z5163,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u57 Z2089 57),Z5752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2844,Z6656,Z2844,Z2844⟩⟩,⟨⟨(R Z561 u73 73),Z4802,Z7547,(R Z561 u73 73)⟩,⟨(R u125 Z1508 125),Z5270,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2287 112),Z5934,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3232 u61 61),(R (R Z6839 u68 68) u98 98),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z747,Z4944,Z7797,Z747⟩,⟨(R u96 Z1658 96),Z5379,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z6206,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7102,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3758,Z7307,Z152⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5067,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6442 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z372,Z4216,(R Z7449 u98 98),Z372⟩,⟨(R u89 Z1339 89),Z5193,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u122 Z2168 122),Z5784,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6742 u68 68),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z617 u68 68),Z4862,Z7599,(R Z617 u68 68)⟩,⟨(R u96 Z1556 96),Z5302,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 Z2333 125),(R Z6002 u68 68),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6859 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4971,(R Z7835 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5416,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6260,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,Z7145,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3820,(R Z7354 u98 98),(R u65 Z238 65)⟩,⟨Z1148,Z5092,Z1148,Z1148⟩,⟨Z2018,Z5665,Z2018,Z2018⟩,⟨Z2787,(R (R Z6564 u98 98) u123 123),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u9 9),Z4720,(R Z7472 u123 123),(R Z483 u9 9)⟩,⟨(R u89 Z1398 89),Z5217,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨Z3005,(R (R Z6769 u68 68) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z658,Z4903,(R Z7735 u98 98),Z658⟩,⟨(R u96 Z1599 96),Z5330,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z6114,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z7048,Z3337,Z3337⟩⟩,⟨⟨Z927,Z4995,Z927,Z927⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6314,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3564,(R Z7178 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z3862,Z7377,(R u70 Z295 70)⟩,⟨(R Z1198 u85 85),Z5137,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z5706,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2827,Z6608,Z2827,Z2827⟩⟩,⟨⟨Z519,Z4763,(R Z7524 u98 98),Z519⟩,⟨(R u96 Z1445 96),Z5250,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z5859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3140 125),(R Z6793 u68 68),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z703,Z4927,(R Z7759 u98 98),Z703⟩,⟨(R u32 Z1642 32),Z5353,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z6154,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7078,Z3399,Z3399⟩⟩,⟨⟨Z971,Z5018,Z971,Z971⟩,⟨(R (R Z1892 u33 33) u53 53),Z5498,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2648,Z6352,Z2648,Z2648⟩,⟨Z3639,(R Z7213 u123 123),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3677,Z7278,(R u1 Z44 1)⟩,⟨Z1016,Z5055,Z1016,Z1016⟩,⟨Z1936,Z5546,Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R Z6410 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z4032,Z7414,Z343⟩,⟨(R u96 Z1245 96),Z5172,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u121 121),Z5759,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2865,Z6674,Z2865,Z2865⟩⟩,⟨⟨Z567,Z4818,Z7553,Z567⟩,⟨(R u32 Z1521 32),Z5275,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,(R Z5962 u68 68),Z2310,Z2310⟩,⟨(R u125 Z3251 125),(R (R Z6843 u68 68) u98 98),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z766,Z4948,Z7803,Z766⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R u48 Z2463 48),Z6216,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,(R Z7129 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7313,Z159⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5071,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,Z5584,Z1990,Z1990⟩,⟨Z2770,(R Z6538 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R Z379 u6 6),Z4240,Z7455,(R Z379 u6 6)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5198,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨(R u122 Z2989 122),(R Z6748 u68 68),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z628,Z4871,Z7607,Z628⟩,⟨(R u96 Z1561 96),Z5306,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2340 125),(R Z6010 u68 68),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3320,(R Z6865 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4975,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z5423,Z1799,Z1799⟩,⟨(R u112 Z2483 112),Z6268,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,(R Z7150 u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3825,(R Z7358 u98 98),(R u70 Z281 70)⟩,⟨(R u21 Z1162 21),Z5103,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2022,Z5669,Z2022,Z2022⟩,⟨Z2807,Z6576,Z2807,Z2807⟩⟩,⟨⟨Z499,Z4740,Z7479,Z499⟩,⟨Z1413,Z5224,Z1413,Z1413⟩,⟨Z2226,Z5833,Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R Z6774 u68 68),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4909,(R Z7741 u98 98),(R Z666 u73 73)⟩,⟨(R u96 Z1603 96),Z5336,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R Z6130 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩,⟨⟨(R Z933 u81 81),Z5000,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,Z5476,Z1843,Z1843⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6322,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3596,Z7189,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3868,Z7383,(R u70 Z299 70)⟩,⟨(R u32 Z1203 32),Z5141,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z5712,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2831,(R Z6622 u123 123),Z2831,Z2831⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,(R (R Z7529 u98 98) u123 123),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5257,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z5863,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z6799 u68 68),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R u70 Z715 70),Z4931,Z7770,(R u70 Z715 70)⟩,⟨(R u96 Z1646 96),Z5359,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z6170,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,Z7086,Z3427,Z3427⟩⟩,⟨⟨(R Z983 u81 81),Z5028,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5503,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6366,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3645,Z7220,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7249 u98 98),(R u65 Z20 65)⟩,⟨Z989,Z5033,Z989,Z989⟩,⟨Z1918,Z5508,Z1918,Z1918⟩,⟨Z2670,Z6373,Z2670,Z2670⟩⟩,⟨⟨Z320,Z3877,(R Z7393 u123 123),Z320⟩,⟨(R u32 Z1216 32),Z5147,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z5733,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2836,Z6635,Z2836,Z2836⟩⟩,⟨⟨Z547,Z4778,Z7535,Z547⟩,⟨(R u21 Z1474 21),Z5263,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2274 112),Z5870,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z6808 u68 68) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4936,Z7777,Z737⟩,⟨(R u96 Z1651 96),Z5367,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6182,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,Z7091,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7297 u98 98),(R u65 Z125 65)⟩,⟨(R Z1036 u68 68),Z5060,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u70 Z1954 70),Z5557,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6420,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z349,Z4124,Z7419,Z349⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5183,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨Z2878,(R Z6733 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z588,Z4843,(R Z7589 u98 98),Z588⟩,⟨(R u32 Z1532 32),Z5287,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2319 u61 61),(R Z5978 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6850 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z773,Z4956,Z7818,Z773⟩,⟨(R (R Z1737 u33 33) u50 50),Z5397,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6236,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,(R (R Z7135 u98 98) u123 123),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3799,(R Z7322 u98 98),(R Z164 u3 3)⟩,⟨(R Z1121 u6 6),Z5077,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2004,Z5610,Z2004,Z2004⟩,⟨Z2780,(R Z6547 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4532,Z7462,Z459⟩,⟨Z1377,Z5203,Z1377,Z1377⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6756 u68 68),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4879,Z7618,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5311,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R (R Z6024 u68 68) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z6874 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4981,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1813,Z5448,Z1813,Z1813⟩,⟨(R u113 Z2507 113),Z6278,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,Z7158,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3830,Z7366,(R u70 Z286 70)⟩,⟨Z1181,Z5110,Z1181,Z1181⟩,⟨Z2027,Z5679,Z2027,Z2027⟩,⟨(R (R Z2813 u51 51) u53 53),Z6586,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z506 u73 73),Z4754,Z7493,(R Z506 u73 73)⟩,⟨(R u32 Z1425 32),Z5232,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u123 123),Z5841,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3077,(R Z6784 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z677,Z4916,(R Z7748 u98 98),Z677⟩,⟨(R u96 Z1608 96),Z5342,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z6140,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z7068,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5007,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5486,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2614 113),Z6334,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3617,Z7197,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R (R Z7255 u98 98) u123 123),(R u65 Z30 65)⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨Z1923,Z5528,Z1923,Z1923⟩,⟨Z2674,Z6378,Z2674,Z2674⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3881,Z7403,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5156,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨Z558,Z4789,Z7542,Z558⟩,⟨(R u125 Z1502 125),Z5267,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2281 112),Z5887,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u58 58),(R Z6812 u68 68),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z741,Z4941,Z7787,Z741⟩,⟨(R u96 Z1655 96),Z5375,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6198,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7099,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7302,(R u65 Z129 65)⟩,⟨(R Z1040 u68 68),Z5064,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u70 Z1966 70),Z5564,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2750,Z6432,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4192,(R Z7446 u98 98),Z353⟩,⟨(R Z1333 u58 58),Z5189,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2162 u58 58),Z5777,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2890,(R Z6739 u68 68),Z2890,Z2890⟩⟩,⟨⟨(R Z613 u68 68),Z4854,(R Z7593 u98 98),(R Z613 u68 68)⟩,⟨(R u96 Z1546 96),Z5292,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2329 125),(R Z5994 u68 68),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6856 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4968,(R Z7825 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5413,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),(R Z6254 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3816,Z7328,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1140 70),Z5083,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2014,Z5649,Z2014,Z2014⟩,⟨Z2784,(R Z6554 u98 98),Z2784,Z2784⟩⟩,⟨⟨Z475,Z4612,Z7468,Z475⟩,⟨(R u89 Z1388 89),Z5213,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2204,Z5813,Z2204,Z2204⟩,⟨(R u57 Z3000 57),(R Z6760 u68 68),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z652,Z4900,(R Z7625 u123 123),Z652⟩,⟨(R u32 Z1580 32),Z5321,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z6108,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z7040,Z3331,Z3331⟩⟩,⟨⟨Z921,Z4992,Z921,Z921⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6294,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3533,(R Z7165 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3859,Z7372,(R u70 Z292 70)⟩,⟨(R Z1195 u85 85),Z5128,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z5697,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,Z6602,Z2821,Z2821⟩⟩,⟨⟨(R Z510 u73 73),Z4759,(R Z7499 u123 123),(R Z510 u73 73)⟩,⟨(R u32 Z1432 32),Z5242,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R u125 Z3133 125),(R Z6788 u68 68),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R Z695 u6 6),Z4924,(R Z7754 u98 98),(R Z695 u6 6)⟩,⟨(R u32 Z1629 32),Z5347,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z6148,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7074,Z3394,Z3394⟩⟩,⟨⟨Z968,Z5015,Z968,Z968⟩,⟨(R (R Z1870 u68 68) u98 98),Z5495,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2645,(R Z6343 u123 123),Z2645,Z2645⟩,⟨Z3632,Z7206,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3671,(R Z7270 u123 123),(R u1 Z38 1)⟩,⟨Z1004,Z5051,Z1004,Z1004⟩,⟨Z1929,Z5543,Z1929,Z1929⟩,⟨Z2678,Z6388,Z2678,Z2678⟩⟩,⟨⟨Z336,Z3984,Z7407,Z336⟩,⟨(R u96 Z1238 96),Z5164,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u57 Z2095 57),Z5753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2852,Z6658,Z2852,Z2852⟩⟩,⟨⟨(R Z562 u73 73),Z4807,Z7548,(R Z562 u73 73)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5271,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2295,(R Z5946 u123 123),Z2295,Z2295⟩,⟨(R Z3234 u61 61),(R (R Z6840 u68 68) u98 98),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z748,Z4945,Z7798,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),Z6208,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,Z7103,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z153,Z3759,(R Z7310 u98 98),Z153⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5068,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1978,Z5581,Z1978,Z1978⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6444 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z374 u6 6),Z4220,(R (R Z7451 u98 98) u123 123),(R Z374 u6 6)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5195,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2172 122),Z5785,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z2984 122),(R Z6743 u68 68),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z618,Z4863,Z7600,Z618⟩,⟨(R u96 Z1557 96),Z5303,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2335 125),(R Z6003 u68 68),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3317,(R (R Z6861 u68 68) u123 123),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4972,(R Z7838 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5417,Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z6262,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,Z7146,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3821,(R Z7355 u98 98),(R u70 Z275 70)⟩,⟨(R u21 Z1159 21),Z5093,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2019,Z5666,Z2019,Z2019⟩,⟨Z2795,Z6570,Z2795,Z2795⟩⟩,⟨⟨(R Z484 u9 9),Z4732,Z7474,(R Z484 u9 9)⟩,⟨(R u89 Z1400 89),Z5219,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨Z3006,(R Z6771 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z660,Z4904,(R Z7736 u98 98),Z660⟩,⟨(R u96 Z1600 96),Z5332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z6116,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨(R Z930 u81 81),Z4996,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6318,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,Z7181,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 Z296 70),Z3863,Z7378,(R u70 Z296 70)⟩,⟨Z1199,Z5138,Z1199,Z1199⟩,⟨(R u48 Z2045 48),Z5707,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2828,Z6612,Z2828,Z2828⟩⟩,⟨⟨Z522,Z4764,(R Z7525 u98 98),Z522⟩,⟨(R u96 Z1446 96),Z5252,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z5860,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3141 125),(R (R Z6796 u68 68) u98 98),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R u70 Z705 70),Z4928,(R (R Z7761 u98 98) u123 123),(R u70 Z705 70)⟩,⟨(R u96 Z1643 96),Z5356,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z6156,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3417,(R Z7080 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z972,Z5019,Z972,Z972⟩,⟨(R (R Z1893 u5 5) u33 33),Z5499,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6362 u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3641,(R Z7217 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7281 u123 123),(R u1 Z45 1)⟩,⟨Z1017,Z5056,Z1017,Z1017⟩,⟨Z1941,Z5547,Z1941,Z1941⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z6412 u98 98),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z344,Z4056,Z7415,Z344⟩,⟨(R u96 Z1247 96),Z5173,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5764,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2866,Z6676,Z2866,Z2866⟩⟩,⟨⟨Z568,Z4820,(R Z7555 u123 123),Z568⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,(R Z5966 u68 68),Z2313,Z2313⟩,⟨(R u125 Z3252 125),(R (R Z6844 u68 68) u98 98),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z767,Z4949,(R Z7806 u123 123),Z767⟩,⟨(R (R Z1733 u33 33) u50 50),Z5389,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6218,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3462,(R Z7130 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3763,Z7314,Z160⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z1993,Z5585,Z1993,Z1993⟩,⟨Z2773,(R Z6540 u98 98),Z2773,Z2773⟩⟩,⟨⟨(R u70 Z382 70),Z4348,Z7456,(R u70 Z382 70)⟩,⟨Z1350,Z5199,Z1350,Z1350⟩,⟨Z2191,Z5792,Z2191,Z2191⟩,⟨(R u122 Z2990 122),(R Z6750 u68 68),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z634,Z4874,Z7608,Z634⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,⟨(R u125 Z2341 125),(R Z6012 u68 68),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3321,(R (R Z6867 u68 68) u123 123),Z3321,Z3321⟩⟩,⟨⟨Z883,Z4976,Z883,Z883⟩,⟨Z1800,Z5427,Z1800,Z1800⟩,⟨(R u112 Z2484 112),Z6270,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,Z7152,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3826,(R (R Z7360 u98 98) u123 123),(R u70 Z282 70)⟩,⟨(R u21 Z1164 21),Z5104,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2023,Z5670,Z2023,Z2023⟩,⟨(R (R Z2808 u51 51) u53 53),Z6578,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z500,Z4741,(R Z7481 u123 123),Z500⟩,⟨(R u32 Z1414 32),Z5225,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z5834,Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R (R Z6777 u68 68) u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4910,(R Z7742 u98 98),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z5337,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z6132 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩,⟨⟨(R Z934 u81 81),Z5001,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,Z5477,Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6323,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,(R Z7192 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z300,Z3873,Z7384,Z300⟩,⟨(R u32 Z1206 32),Z5143,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5714,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2832,(R Z6624 u123 123),Z2832,Z2832⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4770,Z7531,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5258,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z5864,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z6800 u68 68),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z720,Z4932,Z7771,Z720⟩,⟨(R u96 Z1647 96),Z5360,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z6174,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩,⟨⟨(R Z984 u81 81),Z5029,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,Z5504,Z1899,Z1899⟩,⟨Z2659,Z6368,Z2659,Z2659⟩,⟨Z3647,Z7221,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R Z7250 u98 98),(R u65 Z23 65)⟩,⟨Z990,Z5034,Z990,Z990⟩,⟨Z1919,Z5511,Z1919,Z1919⟩,⟨Z2671,Z6374,Z2671,Z2671⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3878,Z7398,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5151,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2837,Z6636,Z2837,Z2837⟩⟩,⟨⟨Z548,Z4779,(R Z7537 u123 123),Z548⟩,⟨(R (R Z1489 u25 25) u61 61),Z5264,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2275 112),Z5871,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6809 u68 68),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z738,Z4938,Z7778,Z738⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6184,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3443,(R Z7093 u123 123),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7298,(R u65 Z126 65)⟩,⟨Z1037,Z5061,Z1037,Z1037⟩,⟨Z1958,Z5561,Z1958,Z1958⟩,⟨Z2734,Z6422,Z2734,Z2734⟩⟩,⟨⟨Z350,Z4128,(R Z7421 u123 123),Z350⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2158,Z5774,Z2158,Z2158⟩,⟨Z2879,(R Z6734 u68 68),Z2879,Z2879⟩⟩,⟨⟨Z590,Z4848,(R Z7590 u98 98),Z590⟩,⟨(R u32 Z1533 32),Z5288,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R Z5980 u68 68),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6851 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z774,Z4960,Z7819,Z774⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z6238,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z7137,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3800,Z7323,(R Z165 u3 3)⟩,⟨(R u70 Z1133 70),Z5078,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2007,Z5611,Z2007,Z2007⟩,⟨Z2781,(R Z6548 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z470,Z4536,Z7463,Z470⟩,⟨Z1379,Z5205,Z1379,Z1379⟩,⟨Z2200,Z5809,Z2200,Z2200⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6757 u68 68),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z646,Z4889,Z7619,Z646⟩,⟨(R u32 Z1577 32),Z5312,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z6102,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R (R Z6876 u68 68) u123 123),Z3326,Z3326⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4983,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1814,Z5453,Z1814,Z1814⟩,⟨(R u113 Z2509 113),Z6280,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7159,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3831,(R Z7368 u123 123),(R u70 Z289 70)⟩,⟨Z1184,Z5116,Z1184,Z1184⟩,⟨Z2028,Z5686,Z2028,Z2028⟩,⟨Z2817,Z6588,Z2817,Z2817⟩⟩,⟨⟨(R Z507 u73 73),Z4755,Z7494,(R Z507 u73 73)⟩,⟨(R u32 Z1426 32),Z5234,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u123 123),Z5842,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3078 u58 58),(R Z6785 u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z678,Z4921,(R Z7749 u98 98),Z678⟩,⟨Z1624,Z5344,Z1624,Z1624⟩,⟨(R u112 Z2389 112),Z6142,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5012,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5487,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2617 113),Z6336,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3618,(R Z7200 u123 123),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3666,Z7258,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z999,Z5044,Z999,Z999⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨Z2675,Z6380,Z2675,Z2675⟩⟩,⟨⟨Z332,Z3883,Z7404,Z332⟩,⟨(R u96 Z1232 96),Z5160,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,⟨Z2841,(R Z6646 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u73 73),Z4793,(R Z7544 u123 123),(R Z559 u73 73)⟩,⟨(R u89 Z1504 89),Z5268,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2285 112),Z5895,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z6813 u68 68),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z742,Z4942,(R Z7789 u123 123),Z742⟩,⟨(R u96 Z1656 96),Z5376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z6202,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7303,(R u65 Z130 65)⟩,⟨(R Z1041 u68 68),Z5065,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u70 Z1970 70),Z5566,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨Z359,Z4200,(R Z7447 u98 98),Z359⟩,⟨(R u89 Z1335 89),Z5191,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u122 Z2165 122),Z5778,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2891,(R Z6740 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z614,Z4860,(R (R Z7595 u98 98) u123 123),Z614⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2331 125),(R Z5996 u68 68),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6857 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R Z7828 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5414,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6256 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3817,(R Z7330 u123 123),(R u65 Z231 65)⟩,⟨(R u70 Z1141 70),Z5085,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2015,Z5652,Z2015,Z2015⟩,⟨Z2785,(R Z6556 u98 98),Z2785,Z2785⟩⟩,⟨⟨Z478,Z4620,Z7469,Z478⟩,⟨(R u89 Z1389 89),Z5214,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2205,Z5814,Z2205,Z2205⟩,⟨(R u57 Z3002 57),(R (R Z6762 u68 68) u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z653,Z4901,(R Z7733 u98 98),Z653⟩,⟨(R u32 Z1581 32),Z5323,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z6110,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R Z7043 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z922,Z4993,Z922,Z922⟩,⟨Z1819,Z5469,Z1819,Z1819⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6298,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3536,(R Z7168 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3860,Z7373,(R u70 Z293 70)⟩,⟨(R Z1196 u85 85),Z5132,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2039 48),Z5702,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,Z6604,Z2822,Z2822⟩⟩,⟨⟨Z512,Z4760,(R Z7522 u98 98),Z512⟩,⟨(R u96 Z1440 96),Z5243,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z5857,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3134 125),(R Z6789 u68 68),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R Z697 u6 6),Z4925,(R Z7755 u98 98),(R Z697 u6 6)⟩,⟨(R u32 Z1632 32),Z5349,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z6150,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7075,Z3395,Z3395⟩⟩,⟨⟨Z969,Z5016,Z969,Z969⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨Z2646,(R Z6344 u123 123),Z2646,Z2646⟩,⟨Z3633,Z7208,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3672,Z7273,(R u1 Z39 1)⟩,⟨Z1005,Z5053,Z1005,Z1005⟩,⟨Z1930,Z5544,Z1930,Z1930⟩,⟨Z2679,(R Z6394 u123 123),Z2679,Z2679⟩⟩,⟨⟨Z341,Z4012,(R Z7409 u123 123),Z341⟩,⟨(R u96 Z1242 96),Z5166,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5757,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨(R Z564 u73 73),Z4808,(R Z7550 u123 123),(R Z564 u73 73)⟩,⟨Z1519,Z5272,Z1519,Z1519⟩,⟨Z2300,(R Z5958 u68 68),Z2300,Z2300⟩,⟨(R Z3235 u61 61),(R (R Z6841 u68 68) u98 98),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z749,Z4946,Z7799,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5381,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),Z6210,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,(R Z7105 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z154,Z3760,Z7311,Z154⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5069,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1988,Z5582,Z1988,Z1988⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6534 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z377 u6 6),Z4224,Z7453,(R Z377 u6 6)⟩,⟨(R u89 Z1341 89),Z5196,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u122 Z2181 122),Z5786,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z2985 122),(R Z6744 u68 68),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z621,Z4865,Z7601,Z621⟩,⟨(R u96 Z1558 96),Z5304,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2338 125),(R Z6006 u68 68),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3318,(R Z6863 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4973,(R Z7844 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z5419,Z1797,Z1797⟩,⟨(R u112 Z2481 112),Z6264,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,Z7147,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3823,(R Z7356 u98 98),(R u70 Z276 70)⟩,⟨(R u21 Z1160 21),Z5096,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2020,Z5667,Z2020,Z2020⟩,⟨Z2796,Z6572,Z2796,Z2796⟩⟩,⟨⟨Z497,Z4734,Z7475,Z497⟩,⟨Z1403,Z5221,Z1403,Z1403⟩,⟨Z2219,Z5825,Z2219,Z2219⟩,⟨Z3009,(R Z6772 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z664,Z4905,(R Z7737 u98 98),Z664⟩,⟨(R u96 Z1601 96),Z5333,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z6118,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,Z7055,Z3341,Z3341⟩⟩,⟨⟨(R Z931 u81 81),Z4997,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,Z5473,Z1828,Z1828⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6320,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3572,Z7182,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 Z297 70),Z3864,Z7379,(R u70 Z297 70)⟩,⟨(R Z1200 u85 85),Z5139,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2047 48),Z5710,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2829,Z6614,Z2829,Z2829⟩⟩,⟨⟨Z531,Z4765,(R Z7526 u98 98),Z531⟩,⟨(R u96 Z1450 96),Z5253,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z5861,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3147 125),(R Z6797 u68 68),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R u70 Z706 70),Z4929,(R (R Z7764 u98 98) u123 123),(R u70 Z706 70)⟩,⟨(R u96 Z1644 96),Z5357,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6162 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,Z7082,Z3424,Z3424⟩⟩,⟨⟨Z979,Z5020,Z979,Z979⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5501,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6363 u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3642,Z7218,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3703,(R Z7285 u123 123),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z5057,Z1019,Z1019⟩,⟨(R Z1946 u6 6),Z5548,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2713 113),Z6414,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z345,Z4060,Z7416,Z345⟩,⟨(R u89 Z1281 89),Z5178,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5765,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2867,(R Z6684 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z569,Z4821,(R Z7559 u123 123),Z569⟩,⟨(R u32 Z1523 32),Z5281,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2316 u61 61),(R Z5968 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u125 Z3253 125),(R (R (R Z6846 u68 68) u98 98) u123 123),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z768,Z4950,Z7808,Z768⟩,⟨(R Z1734 u33 33),Z5391,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2466 48),Z6220,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3465,(R Z7131 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z7315,Z161⟩,⟨(R u21 Z1096 21),Z5074,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1996,Z5586,Z1996,Z1996⟩,⟨Z2776,(R Z6542 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z383 70),Z4384,Z7457,(R u70 Z383 70)⟩,⟨(R u122 Z1353 122),Z5200,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2193,Z5794,Z2193,Z2193⟩,⟨(R u122 Z2991 122),(R Z6751 u68 68),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4875,(R Z7610 u123 123),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5308,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z6014 u68 68),Z2343,Z2343⟩,⟨Z3322,(R Z6869 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z894,Z4977,Z894,Z894⟩,⟨Z1808,Z5428,Z1808,Z1808⟩,⟨(R u112 Z2485 112),Z6272,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3827,Z7362,(R u70 Z283 70)⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨Z2024,Z5671,Z2024,Z2024⟩,⟨(R (R Z2809 u51 51) u53 53),Z6580,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z501,Z4745,(R Z7484 u123 123),Z501⟩,⟨(R u32 Z1419 32),Z5227,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z5835,Z2230,Z2230⟩,⟨Z3018,(R Z6779 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z669 u73 73),Z4911,(R Z7743 u98 98),(R Z669 u73 73)⟩,⟨(R u96 Z1605 96),Z5338,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6134,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,Z7062,Z3357,Z3357⟩⟩,⟨⟨Z936,Z5002,Z936,Z936⟩,⟨Z1850,Z5478,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6326,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7193,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z308,Z3874,(R Z7386 u123 123),Z308⟩,⟨(R u32 Z1209 32),Z5144,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,Z6630,Z2833,Z2833⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4773,Z7532,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5260,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z5865,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z6801 u68 68),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z724,Z4933,Z7772,Z724⟩,⟨(R u96 Z1648 96),Z5362,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z6176,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7088,Z3433,Z3433⟩⟩,⟨⟨(R Z985 u81 81),Z5030,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1900,Z5505,Z1900,Z1900⟩,⟨Z2660,Z6370,Z2660,Z2660⟩,⟨Z3649,Z7222,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36688 ok36688)
