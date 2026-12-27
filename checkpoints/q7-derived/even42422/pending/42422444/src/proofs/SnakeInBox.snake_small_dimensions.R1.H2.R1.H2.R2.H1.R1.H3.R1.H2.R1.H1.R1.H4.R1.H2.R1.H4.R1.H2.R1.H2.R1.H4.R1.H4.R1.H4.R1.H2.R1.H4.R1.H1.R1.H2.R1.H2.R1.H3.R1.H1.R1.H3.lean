import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s14903 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 738672805616582678) (lf 2113540) (lf 2113540)) (lf 168228903354419) (lf 2105553) (lf 9372026953419035902006)) (node (node (lf 43432789811215) (lf 909818391979180070) (lf 43432789811215) (lf 43432789811215)) (lf 12819292335) (lf 2089087) (lf 10805198868)) (node (lf 972878685320454280) (lf 14027432139) (lf 3408193) (lf 8657993810)) (node (lf 161631833489447) (lf 5973385241) (lf 7822230218754297856024) (lf 675618010907705358))) (node (node (node (lf 11208351879) (lf 7305649328194964455450) (lf 11208351879) (lf 11208351879)) (lf 103366442524836) (lf 16913399980) (lf 8043744299713359953998)) (node (node (lf 1187857) (lf 111058459705418) (lf 1187857) (lf 1187857)) (lf 1515681) (lf 3219847) (lf 1157533966220705818)) (node (lf 120409073868947) (lf 61028197523471) (lf 3342675) (lf 675614718681071624)) (node (lf 11342766217) (lf 121510733373595) (lf 7822230220953321111580) (lf 738668409717555214))) (node (node (node (lf 900803498022609030) (lf 909811792627712026) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416639145) (lf 1657395039200477232) (lf 88519813005320)) (node (lf 29139004465157) (lf 113812943986823) (lf 3375377) (lf 91270270042150)) (node (lf 17044242358287) (lf 7583965257) (lf 3252619) (lf 7453376393276635529224)) (node (lf 1417381) (lf 14832853149) (lf 8043600158137004769310) (lf 82471156891668))) (node (node (node (lf 24740957921293) (lf 891802891676336164) (lf 24740957921293) (lf 24740957921293)) (lf 12685107381) (lf 139654621479094) (lf 141296640081932)) (node (lf 118207768879251) (lf 14564270217) (lf 3408159) (lf 909835987185123398)) (node (lf 270361) (lf 51132995624981) (lf 7822230214356251344912) (lf 6125057699778824273932)) (node (lf 16040452239) (lf 14967038111) (lf 8043708252224643252268) (lf 91267250044948)))) (node (node (node (node (lf 9799024774) (lf 8781388851895389683734) (lf 9799024774) (lf 9799024774)) (lf 31339638579237) (lf 16712081577) (lf 8043699252721969889338)) (node (node (lf 1216014783430770703) (lf 909835981346619442) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 516145) (lf 17114718399) (lf 88520752775190)) (node (lf 50031738724379) (lf 13758980237) (lf 3293511) (lf 7305541231908302716936)) (node (lf 100066833784966) (lf 14564384969) (lf 8043681219631762702360) (lf 78068681179150))) (node (node (node (lf 13356032135) (lf 738675009069023258) (lf 13356032135) (lf 13356032135)) (lf 12416639143) (lf 69826572574799) (lf 9298140911126400680014)) (node (lf 82209907429036952849072140) (lf 2105505) (lf 3293443) (lf 141297579606042)) (node (lf 8043618172539944263818) (lf 113813078204559) (lf 3424599) (lf 693629117190586376)) (node (lf 12550791341) (lf 122060556427418) (lf 9150422815860589019164) (lf 7453232281387094294542))) (node (node (node (lf 9597722763) (lf 747687701452734500) (lf 9597722763) (lf 9597722763)) (lf 16711622825) (lf 8389599349) (lf 88519813513224)) (node (lf 10182981059645284720644) (lf 117661167575174) (lf 3326229) (lf 1157555957258895398)) (node (lf 86441664369572614550765582) (lf 14027448521) (lf 3219847) (lf 639588114242846732)) (node (lf 11611185293) (lf 16980353229) (lf 9371783745845017919518) (lf 84670180179988))) (node (node (node (lf 9887797121270329483268) (lf 8781559996377811468324) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058221) (lf 2039993) (lf 88520215904270)) (node (lf 7895918115861830975622) (lf 181424653697099) (lf 3309863) (lf 1157555959406379078)) (node (lf 1319065) (lf 1761367) (lf 9297996761853464100880) (lf 738667310205927436)) (node (lf 8781505959783715618958) (lf 778329) (lf 7896134300734210031662) (lf 130849266090004)))) (node (node (node (node (lf 1409392645) (lf 82468875419670) (lf 1409392645) (lf 1409392645)) (lf 64324987412501) (lf 16644964520) (lf 9371873833230728282170)) (node (node (lf 113811198713999) (lf 111058459639858) (lf 113811198713999) (lf 113811198713999)) (lf 1564861) (lf 1056893) (lf 82471156981782)) (node (lf 1270064576834289691) (lf 1695823) (lf 3260747) (lf 675614712372822024)) (node (lf 26940786663433) (lf 16711884953) (lf 9371927857734559154200) (lf 6051207674188580175886))) (node (node (node (lf 22541666230281) (lf 8781397861293667696666) (lf 22541666230281) (lf 22541666230281)) (lf 12282290327) (lf 132507191861423) (lf 9372026971011221946454)) (node (lf 7674638256168252850312) (lf 1671368) (lf 3416479) (lf 90170758414372)) (node (lf 15944730714125) (lf 8781650092566125297862) (lf 3514795) (lf 7453223270889304653832)) (node (lf 11678351498) (lf 6241869909) (lf 8043708243428550230044) (lf 78070828908558))) (node (node (node (lf 10403045515) (lf 8781397866791225835556) (lf 10403045515) (lf 10403045515)) (lf 12685107355) (lf 8389566517) (lf 725164211797442572)) (node (lf 47830836387863) (lf 14027399367) (lf 3408153) (lf 141300532297778)) (node (lf 105014031999119) (lf 16174948553) (lf 3391869) (lf 747674506507747340)) (node (lf 11879702671) (lf 6375989279) (lf 9298140884738121613342) (lf 909817289648668692))) (node (node (node (lf 112711552966797) (lf 91264968441894) (lf 112711552966797) (lf 112711552966797)) (lf 4228341791) (lf 8523571259) (lf 1157555955648282638)) (node (lf 7896026205551422750854) (lf 119860593524939) (lf 3162419) (lf 141300532674630)) (node (lf 3557072901) (lf 119311441649815) (lf 9372080975723843518480) (lf 7453232280287582666764)) (node (lf 11879702701) (lf 1827025) (lf 8043744285419708792884) (lf 108859436351508)))) (node (node (node (node (lf 10134560903) (lf 82471157383190) (lf 10134560903) (lf 10134560903)) (lf 103366442524836) (lf 16980517069) (lf 9371927876426256826426)) (node (node (lf 7600842263877932630150) (lf 909835981883523142) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1548473) (lf 2105593) (lf 747686059164614682)) (node (lf 102815008776339) (lf 43435743043599) (lf 3195219) (lf 909801896485748744)) (node (lf 11342766245) (lf 6107586635) (lf 8043492070646436053020) (lf 6125057700878335901710))) (node (node (node (lf 9740205152083120300036) (lf 84670180376602) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3825541145) (lf 131957436039342) (lf 9372081028500401651824)) (node (lf 15944596496389) (lf 179225630408775) (lf 3178765) (lf 90165456699425)) (node (lf 121506572230797) (lf 8781650092566125265038) (lf 3342703) (lf 747672310437429256)) (node (lf 11068316686594672459788) (lf 8389369885) (lf 9371927859933582409756) (lf 78073110872078))) (node (node (node (lf 13624369291) (lf 90165456814116) (lf 13624369291) (lf 13624369291)) (lf 8389107765) (lf 17114800311) (lf 891789696731193356)) (node (lf 1252047977422454807) (lf 14564270279) (lf 3375389) (lf 17247649842)) (node (lf 8191210140627843072142) (lf 185823505580115) (lf 3383707) (lf 6051207673089068548108)) (node (lf 11745419407) (lf 17114587355) (lf 8043618178033072422952) (lf 891803990382395412))) (node (node (node (lf 7527046286980976582794) (lf 8781541983078813581350) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12819325111) (lf 207816154103866) (lf 91270269943828)) (node (lf 84628054252200188107194376) (lf 1679437) (lf 3309875) (lf 111061479882826)) (node (lf 12080971941) (lf 5973401685) (lf 6641539518842936737816) (lf 7453376395475658784780)) (node (lf 11879686289) (lf 2105565) (lf 9371846809433940754486) (lf 6051225692985136201750))))) (node (node (node (node (node (lf 1138823) (lf 7305649325995941199894) (lf 1138823) (lf 1138823)) (lf 168229171789875) (lf 1712289) (lf 9372062982216054931510)) (node (node (lf 43433863667727) (lf 1071947978161930278) (lf 43433863667727) (lf 43433863667727)) (lf 12819292319) (lf 8523735103) (lf 10805477396)) (node (lf 1269787) (lf 1679563) (lf 3473729) (lf 141303217029230)) (node (lf 161631833538599) (lf 8120901705) (lf 8043591147639215128600) (lf 693632409685622798))) (node (node (node (lf 13355835527) (lf 7453223280784909303834) (lf 13355835527) (lf 13355835527)) (lf 1499191) (lf 16107798700) (lf 8855401038958056620110)) (node (node (lf 9346855575561) (lf 1071967769774112842) (lf 9346855575561) (lf 9346855575561)) (lf 2105529) (lf 3227907) (lf 909815645750247450)) (node (lf 6862900449933387776138) (lf 114912858300559) (lf 3391829) (lf 6051225685288554807304)) (node (lf 11342749833) (lf 122610245001371) (lf 8043591149838238384156) (lf 8781388847497343172622))) (node (node (node (lf 900812294115631238) (lf 909811794909413402) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416639129) (lf 1974511) (lf 725164211529007112)) (node (lf 46731190509573) (lf 117661570236615) (lf 3178773) (lf 141298384650278)) (node (lf 34636696838159) (lf 5436416017) (lf 3408249) (lf 891787500795248648)) (node (lf 12684992653) (lf 14832804045) (lf 8043618172535514284062) (lf 738675003700232212))) (node (node (node (lf 42333143965709) (lf 8781541981979301953572) (lf 42333143965709) (lf 42333143965709)) (lf 12685107373) (lf 13872528070710125068344) (lf 88520082227212)) (node (lf 118208171548823) (lf 1646729) (lf 3309861) (lf 1157536168196784198)) (node (lf 270353) (lf 64327135158293) (lf 8043591143241168617488) (lf 738667308058443788)) (node (lf 105015105872015) (lf 17114587343) (lf 9298140892434703007788) (lf 108856349179924)))) (node (node (node (node (lf 872488965) (lf 738672810045767702) (lf 872488965) (lf 872488965)) (lf 33538661834789) (lf 16174882985) (lf 9298077849736501100602)) (node (node (lf 96216999387275) (lf 108857154650162) (lf 96216999387275) (lf 96216999387275)) (lf 499761) (lf 1153061708313116862) (lf 141297310908438)) (node (lf 50031738740763) (lf 1712333) (lf 3342663) (lf 639585915219591176)) (node (lf 100067236438150) (lf 14564384921) (lf 8043708241229526974488) (lf 909805195020632078))) (node (node (node (lf 1122313) (lf 7305658335394219212826) (lf 1122313) (lf 1122313)) (lf 12416639127) (lf 69826572574767) (lf 9371927887421373104206)) (node (lf 79724190736521) (lf 9445588753034933305504) (lf 3318163) (lf 1071945232335880218)) (node (lf 8043618171440365453450) (lf 122609439694991) (lf 3318163) (lf 6125057697579801018376)) (node (lf 12550791307) (lf 999920078253801626) (lf 9297996768450533867548) (lf 747675608972312590))) (node (node (node (lf 10403029131) (lf 7305658340891777351716) (lf 10403029131) (lf 10403029131)) (lf 16711622809) (lf 68727597867093) (lf 88519813791752)) (node (lf 10182981059645553156100) (lf 117661570228358) (lf 3211543) (lf 91270270582822)) (node (lf 87421577519247) (lf 14027448465) (lf 3244411) (lf 6051171644292049518604)) (node (lf 1433647) (lf 14832738461) (lf 8043699237328807100446) (lf 747687700647411732))) (node (node (node (lf 112709673787531) (lf 909817292467552292) (lf 112709673787531) (lf 112709673787531)) (lf 16980091061) (lf 8523849819) (lf 909815644944941070)) (node (lf 7896026205551489900690) (lf 181425459003467) (lf 3326247) (lf 108859436351521)) (node (lf 1319057) (lf 47834326425623) (lf 9371783738148436525072) (lf 8781388846397831544844)) (node (lf 7583703085) (lf 106390194915959185433296928) (lf 7822257255745224917044) (lf 909835981346619412)))) (node (node (node (node (lf 2483134469) (lf 82471157121046) (lf 2483134469) (lf 2483134469)) (lf 64324987297813) (lf 16107765928) (lf 8855419042361449857082)) (node (node (lf 113811198828687) (lf 130849266352178) (lf 113811198828687) (lf 113811198828687)) (lf 1564857) (lf 1056881) (lf 88520753315862)) (node (lf 102814874558611) (lf 61028331806795) (lf 3293515) (lf 738665108095533064)) (node (lf 31338833174537) (lf 1794139) (lf 9372026936926361485336) (lf 675618017215954958))) (node (node (node (lf 40133852274697) (lf 747682208323780634) (lf 40133852274697) (lf 40133852274697)) (lf 855785096552431766) (lf 140203773255855) (lf 9298239996915272777818)) (node (lf 7674638256168252833928) (lf 1736904) (lf 3482023) (lf 891802890870751265)) (node (lf 85837127663781805736280084) (lf 8191291231262545068174) (lf 3211631) (lf 738665111182671880)) (node (lf 12483657866) (lf 6241869901) (lf 8043744272225569259548) (lf 78073110609934))) (node (node (node (lf 1171595) (lf 747687705881919524) (lf 1171595) (lf 1171595)) (lf 104466222637210) (lf 68727329169461) (lf 738678858970333196)) (node (lf 47832447000599) (lf 14564270279) (lf 3244315) (lf 111061479538738)) (node (lf 122606218043535) (lf 14027399313) (lf 3416479) (lf 76969169551372)) (node (lf 16040468655) (lf 8523603999) (lf 9371927861033094037534) (lf 90165456699412))) (node (node (node (lf 774704907479523466) (lf 91267250143270) (lf 774704907479523466) (lf 774704907479523466)) (lf 4228309023) (lf 207816154382426) (lf 88520752545812)) (node (lf 1253401) (lf 113263389532298) (lf 3195187) (lf 111061479604298)) (node (lf 10773132750418941878276) (lf 14564384919) (lf 6641530511643681980440) (lf 747674509460684812)) (node (lf 11879702697) (lf 2105567) (lf 9372026952319524274228) (lf 111058459639828)))) (node (node (node (node (lf 11208302727) (lf 1071939182471790614) (lf 11208302727) (lf 11208302727)) (lf 12617973941) (lf 16174915757) (lf 9372026955618059157562)) (node (node (lf 7600842271574581174410) (lf 909835984165224518) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1548465) (lf 2105585) (lf 1157516374034399258)) (node (lf 120407194820755) (lf 61029271330891) (lf 3227987) (lf 74772293779464)) (node (lf 11879653543) (lf 50033349713947) (lf 9297870667660967264284) (lf 738668407570071566))) (node (node (node (lf 110512261177481) (lf 7453376403172240179226) (lf 110512261177481) (lf 110512261177481)) (lf 8120639529) (lf 139654017433774) (lf 9372081032898448162936)) (node (lf 29139004497941) (lf 179226167279687) (lf 3244301) (lf 90170758676516)) (node (lf 990895282853224602) (lf 8781650092016033906830) (lf 3408241) (lf 8781397851398063046664)) (node (lf 1450157) (lf 14832853205) (lf 9372026939125384740892) (lf 738672804676943892))) (node (node (node (lf 1663115) (lf 1071946878650040356) (lf 1663115) (lf 1663115)) (lf 4094009373) (lf 2089175) (lf 891789700690919436)) (node (lf 1252047979033067543) (lf 13490512009) (lf 3391773) (lf 130852689133618)) (node (lf 1318945) (lf 185823505596499) (lf 3473791) (lf 675616917704327180)) (node (lf 16040452263) (lf 14967070879) (lf 9372026945722454507560) (lf 909818389160312852))) (node (node (node (lf 918828892453707914) (lf 891803993469665318) (lf 918828892453707914) (lf 918828892453707914)) (lf 12819325103) (lf 2072701) (lf 10804936724)) (node (lf 119309428007063) (lf 44535388921869) (lf 3326259) (lf 141303216980050)) (node (lf 12081004709) (lf 5973401673) (lf 8043492068447412797464) (lf 891789699818504204)) (node (lf 16174686377) (lf 1810593) (lf 8043708257722201391158) (lf 7453178242589612261398))))) (node (node (node (node (node (lf 1204359) (lf 7453223278585886048278) (lf 1204359) (lf 1204359)) (lf 168229171806259) (lf 9445732885817342951584) (lf 9372080996614564446262)) (node (node (lf 1216014782356914191) (lf 91267250405414) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12819226783) (lf 14093889002892771967038) (lf 17247928340)) (node (lf 32437673631771) (lf 13758980237) (lf 3211591) (lf 630578715964833800)) (node (lf 100617059377319) (lf 8120901657) (lf 9371765728147973521432) (lf 738668406630416398))) (node (node (node (lf 11208417415) (lf 738675006787321882) (lf 11208417415) (lf 11208417415)) (lf 30239992635415) (lf 16913105068) (lf 9298122896727891165262)) (node (node (lf 26939175854093) (lf 130849669234770) (lf 26939175854093) (lf 26939175854093)) (lf 1450145) (lf 3260675) (lf 1157536165243994138)) (node (lf 8043492070650799079562) (lf 122609439695047) (lf 3490133) (lf 6125012661583527231496)) (node (lf 12416524425) (lf 122060556427466) (lf 9371765730346996776988) (lf 738668411999256590))) (node (node (node (lf 900812294652502150) (lf 84670180638746) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416622761) (lf 1974481) (lf 1157516372826439688)) (node (lf 46732801187861) (lf 963883583378350214) (lf 3277077) (lf 91270270304294)) (node (lf 52228882882575) (lf 7583965201) (lf 3449251) (lf 909801899304763400)) (node (lf 1548461) (lf 16980353237) (lf 9150422816960100646942) (lf 747682203089190932))) (node (node (node (lf 9887652997286160605188) (lf 891802893958037540) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12685107357) (lf 13872528070710125068344) (lf 725164211931660302)) (node (lf 118209782161559) (lf 14027399305) (lf 3211559) (lf 108862456348742)) (node (lf 1319071) (lf 12544308438262711230484) (lf 8043600150440423374864) (lf 7305649320498383061004)) (node (lf 131403384938639) (lf 14966972575) (lf 9372026947921477763116) (lf 111055640870932)))) (node (node (node (node (lf 1409359877) (lf 747680009300525078) (lf 1409359877) (lf 1409359877)) (lf 29140480991253) (lf 16711753897) (lf 8043708259921224646714)) (node (node (lf 96216999387271) (lf 108859436351538) (lf 96216999387271) (lf 96216999387271)) (lf 466993) (lf 2105473) (lf 88520753037334)) (node (lf 1270046982769180699) (lf 1810637) (lf 3195211) (lf 6051171642093026263048)) (node (lf 1384489) (lf 14564368585) (lf 8043744270026546003992) (lf 78070828662798))) (node (node (node (lf 40133852209157) (lf 7453232287984164061210) (lf 40133852209157) (lf 40133852209157)) (lf 105015642742935) (lf 1648379043718479918) (lf 9372026969911710318676)) (node (lf 7674566190327676371080) (lf 14295867593) (lf 3326211) (lf 88521021751322)) (node (lf 8043618172539877081226) (lf 131405532717199) (lf 3375457) (lf 738665109035188232)) (node (lf 102266259734666) (lf 120960977551514) (lf 9371783744745506291740) (lf 8781397854696597929998))) (node (node (node (lf 1155211) (lf 7453232293481722200100) (lf 1155211) (lf 1155211)) (lf 1531963) (lf 68727597867061) (lf 88520081440780)) (node (lf 1237015) (lf 1646665) (lf 3277079) (lf 141298385190950)) (node (lf 105014032031895) (lf 14027432137) (lf 3277179) (lf 675616911396077580)) (node (lf 61026049777679) (lf 6376087639) (lf 8043744273325080887326) (lf 90163309215764))) (node (node (node (lf 112711552835723) (lf 1071946878650302500) (lf 112711552835723) (lf 112711552835723)) (lf 12684992669) (lf 8523849787) (lf 1157536164438687758)) (node (lf 7896026202252887867526) (lf 181425459019851) (lf 3457321) (lf 108862456627270)) (node (lf 1351717) (lf 12617996333166656897046) (lf 8043708236831480463376) (lf 738667312487628812)) (node (lf 3288670225) (lf 1827037) (lf 8043618184630142189620) (lf 108857154650132)))) (node (node (node (node (lf 2483200005) (lf 891795197376643094) (lf 2483200005) (lf 2483200005)) (lf 93091568025198314593222676) (lf 16644636840) (lf 9150566947541339553850)) (node (node (lf 6420178585566483398790) (lf 7785300018) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1564833) (lf 2105599) (lf 82472030076950)) (node (lf 102814874558603) (lf 44535523139599) (lf 3342667) (lf 74770146295816)) (node (lf 10920724719606218129416) (lf 6241869899) (lf 9372080980121890029592) (lf 6051225688587089690638))) (node (node (node (lf 40134926082057) (lf 909811792090644506) (lf 40134926082057) (lf 40134926082057)) (lf 3825639449) (lf 139654084813006) (lf 9372026973210245202010)) (node (lf 10403111059) (lf 1736908) (lf 3514795) (lf 891802894830452772)) (node (lf 85837127663781805736280076) (lf 8781587041621250719886) (lf 3244399) (lf 8781388844198808289288)) (node (lf 12483674250) (lf 6241820749) (lf 9150566931048665137180) (lf 891790799330131982))) (node (node (node (lf 13624270987) (lf 891802890870865956) (lf 13624270987) (lf 13624270987)) (lf 4094124085) (lf 7852433461) (lf 1157516373094875148)) (node (lf 47832447049751) (lf 1646791) (lf 3277083) (lf 141300800766002)) (node (lf 8191210140627843104918) (lf 16174948497) (lf 3473789) (lf 76971317035020)) (node (lf 131403519221927) (lf 14967070935) (lf 9372026940224896368670) (lf 1071946878649925652))) (node (node (node (lf 918820095555379338) (lf 7453376409769309945894) (lf 918820095555379338) (lf 918820095555379338)) (lf 4228243487) (lf 207816154382394) (lf 90170758299668)) (node (lf 13745439023113) (lf 119860459298954) (lf 3227955) (lf 141300800831562)) (node (lf 99517413531813) (lf 14430036119) (lf 7895909108658213191704) (lf 747674511742386188)) (node (lf 11879702673) (lf 1826977) (lf 9372080995515052818484) (lf 7785299988)))) (node (node (node (node (lf 13355786375) (lf 6125057707475405668378) (lf 13355786375) (lf 13355786375)) (lf 12349513892) (lf 16980222125) (lf 9372026963314640552008)) (node (node (lf 7600842271574581174406) (lf 108859436449862) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1548449) (lf 3162371) (lf 88521021210650)) (node (lf 102815008776331) (lf 52232104534031) (lf 3277139) (lf 74774575480840)) (node (lf 101716168335497) (lf 6107586587) (lf 9371657643955939688476) (lf 7305649321597894688782))) (node (node (node (lf 110512261243017) (lf 891797394118197274) (lf 110512261243017) (lf 110512261243017)) (lf 8120639513) (lf 1974385) (lf 725156514947497992)) (node (lf 46731190542357) (lf 179226167328839) (lf 3211535) (lf 90168611192868)) (node (lf 990895282853224588) (lf 5436465229) (lf 3457393) (lf 747672312719130632)) (node (lf 12684992677) (lf 14832853197) (lf 7822230222052832739358) (lf 82466727706644))) (node (node (node (lf 1155085) (lf 90167738515492) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 2089143) (lf 909815644810723340)) (node (lf 1252047979033116695) (lf 1712329) (lf 3490077) (lf 141303216980018)) (node (lf 270367) (lf 1744981) (lf 8043465042451602014224) (lf 6051225687487578062860)) (node (lf 12819226767) (lf 14967038159) (lf 7822230229749414133804) (lf 91264968343572))) (node (node (node (lf 1171471) (lf 909818389697478694) (lf 1171471) (lf 1171471)) (lf 12819325087) (lf 14020102025498824769596) (lf 108862456250388)) (node (lf 972878685320454294) (lf 51132458688525) (lf 3391797) (lf 7785300001)) (node (lf 1368103) (lf 8120901719) (lf 8043555118842196099096) (lf 909804098328018956)) (node (lf 16174686353) (lf 2105561) (lf 9371900852629469298742) (lf 693636813771980822))))) (node (node (node (node (node (lf 1204363) (lf 738672807764066326) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 958501) (lf 8043681238323460374586)) (node (node (lf 1216014783430656015) (lf 1071947978564812838) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 17114325167) (lf 17114718431) (lf 725164212468531222)) (node (lf 50029859676187) (lf 14832738507) (lf 3260743) (lf 6051162634893771505672)) (node (lf 95668787273862) (lf 14564384981) (lf 8043618169236979400728) (lf 747675606019375118))) (node (node (node (lf 13355901063) (lf 8781388854094412939290) (lf 13355901063) (lf 13355901063)) (lf 101717107859607) (lf 1957999) (lf 9371909873022863589454)) (node (lf 26939175854089) (lf 2105521) (lf 3285391) (lf 88521021472794)) (node (lf 8043618172539944263826) (lf 131405532717255) (lf 3359063) (lf 7453178234893030866952)) (node (lf 6789194545579406164104) (lf 999920078253801626) (lf 8043618171436002656284) (lf 7305658328797149446158))) (node (node (node (lf 900812294652559497) (lf 1071941381495046170) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416524441) (lf 1974449) (lf 88519813251080)) (node (lf 46732801122309) (lf 113263121064070) (lf 3293461) (lf 141298384912422)) (node (lf 86441664369572614550798350) (lf 14027448525) (lf 3187075) (lf 74774575988744)) (node (lf 1417357) (lf 14832803997) (lf 9297996769550045495326) (lf 909811792090447892))) (node (node (node (lf 9887797112474236461060) (lf 909817290185850916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16980091067) (lf 2040025) (lf 1157516373229092878)) (node (lf 6715326495144419672198) (lf 1663051) (lf 3227943) (lf 141300532396102)) (node (lf 1319069) (lf 14765719765) (lf 8043618164838932889616) (lf 7453223273088327909388)) (node (lf 131404458745999) (lf 17114587295) (lf 8043591159733843034158) (lf 5503336468)))) (node (node (node (node (lf 2483101701) (lf 909809593067388950) (lf 2483101701) (lf 2483101701)) (lf 64324987412517) (lf 16644964552) (lf 9298086856935755857978)) (node (node (lf 113809185431687) (lf 111056177938482) (lf 113809185431687) (lf 113809185431687)) (lf 96718788214909369626001440) (lf 1056895) (lf 1157555956185153558)) (node (lf 1270064576834273307) (lf 1679501) (lf 3244363) (lf 6124958618387998687240)) (node (lf 22542605918217) (lf 14564368537) (lf 8855419023669752184856) (lf 78073110364174))) (node (node (node (lf 40134925950981) (lf 747682206042079258) (lf 40134925950981) (lf 40134925950981)) (lf 12819292327) (lf 1648386740299874350) (lf 9372081013107238862932)) (node (lf 7674638256168252850316) (lf 14228750536) (lf 3350935) (lf 1157516374705487908)) (node (lf 1286173) (lf 131405532684431) (lf 3440993) (lf 7305649318299359805448)) (node (lf 12483674284) (lf 122060489179290) (lf 8043699236229295472668) (lf 747675611254013966))) (node (node (node (lf 13624254603) (lf 747687703600218148) (lf 13624254603) (lf 13624254603)) (lf 3959840795) (lf 66528305913909) (lf 1157507577001721868)) (node (lf 30238650343447) (lf 48933166964745) (lf 3293463) (lf 108862456250418)) (node (lf 122606218076311) (lf 14027432081) (lf 3309947) (lf 738667307118788620)) (node (lf 11879702695) (lf 6376054863) (lf 9150566932148176764958) (lf 891802890870751252))) (node (node (node (lf 112711552868493) (lf 90167738777636) (lf 112711552868493) (lf 112711552868493)) (lf 16980091053) (lf 8389353531) (lf 88520216166414)) (node (lf 7896026205551489900678) (lf 120410416455883) (lf 3391789) (lf 108860309143622)) (node (lf 3557105701) (lf 12617996333166656798742) (lf 9372026932528314974224) (lf 7305658327697637818380)) (node (lf 7583703057) (lf 1827033) (lf 8043708256622689763380) (lf 1071965570347876372)))) (node (node (node (node (lf 9597689991) (lf 909809595886157846) (lf 9597689991) (lf 9597689991)) (lf 103366442524836) (lf 136355549610152) (lf 9298140900131284402234)) (node (node (lf 7600770206283894702214) (lf 130849669234738) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 2105535) (lf 2105597) (lf 738678859909857306)) (node (lf 120409073885339) (lf 61028197556295) (lf 3162451) (lf 891787497707831304)) (node (lf 92919941079177) (lf 6376087627) (lf 7895918118056491204636) (lf 693632415725469710))) (node (node (node (lf 9740061028098951421956) (lf 84667898675226) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8120639541) (lf 139654084812974) (lf 9372063014101892137072)) (node (lf 10335994003) (lf 1630279) (lf 3211529) (lf 1157533966891794468)) (node (lf 85837127663781805736230924) (lf 8781650092566125297806) (lf 3285391) (lf 7453232278088559411208)) (node (lf 1417261) (lf 6241755165) (lf 9298140883638609985564) (lf 909805197839646734))) (node (node (node (lf 1269899) (lf 909817289648783396) (lf 1269899) (lf 1269899)) (lf 8389107771) (lf 2089209) (lf 88520081686540)) (node (lf 1252030385236410391) (lf 13490512009) (lf 3293467) (lf 10805198898)) (node (lf 8191210140627843104910) (lf 185823237144659) (lf 3506557) (lf 76973598736396)) (node (lf 12819226791) (lf 14967070927) (lf 9371765736944066543656) (lf 90167738400788))) (node (node (node (lf 918828891648401546) (lf 891803991187963942) (lf 918828891648401546) (lf 918828891648401546)) (lf 8523341855) (lf 207816019886138) (lf 90168610816020)) (node (lf 84628054252200188107210772) (lf 119860593516682) (lf 3277107) (lf 1157555959674814538)) (node (lf 11544101029) (lf 999917878962077846) (lf 8043483061248158040088) (lf 76973598982156)) (node (lf 11879686313) (lf 1810649) (lf 8043618185729653817398) (lf 130849669234708)))) (node (node (node (node (lf 10134610055) (lf 738675004639838234) (lf 10134610055) (lf 10134610055)) (lf 12617949348) (lf 16913400012) (lf 8043708269816829296716)) (node (node (lf 7600842271574514024582) (lf 1071965570750857286) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 2105533) (lf 3195139) (lf 891801247240732698)) (node (lf 120409073901723) (lf 61028197556239) (lf 3293523) (lf 6051207670890045292552)) (node (lf 12416524455) (lf 6107521051) (lf 7379508363183486566428) (lf 7453223274187839537166))) (node (node (node (lf 756688309946753158) (lf 891797396399898650) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416639157) (lf 13577380161132323012656) (lf 1157502079175065608)) (node (lf 46732801155093) (lf 118211393167559) (lf 3244303) (lf 1157555957124677668)) (node (lf 1302559) (lf 5436448841) (lf 3482023) (lf 909801896485994504)) (node (lf 11611185293) (lf 16980353243) (lf 8043591150937750011934) (lf 1071939182068416532))) (node (node (node (lf 15944059559941) (lf 7453376408669798318116) (lf 15944059559941) (lf 15944059559941)) (lf 8389107741) (lf 1761463) (lf 88520081948684)) (node (lf 100615582834835) (lf 1777865) (lf 3359007) (lf 10805477426)) (node (lf 270365) (lf 48933972369429) (lf 6641530507245635469328) (lf 7453178237092054122508)) (node (lf 16040583343) (lf 17114587351) (lf 8043618180232095678508) (lf 1071947978161569812))) (node (node (node (lf 25840603766799) (lf 8781559997477323096102) (lf 25840603766799) (lf 25840603766799)) (lf 17114325179) (lf 140754468700348) (lf 111061479538708)) (node (lf 7969822190145161576584) (lf 14027432139) (lf 3350935) (lf 10805477458)) (node (lf 161631296618535) (lf 8120901717) (lf 8043564126041450856472) (lf 76973599244300)) (node (lf 32439284441139) (lf 1777825) (lf 8043744286519220420662) (lf 6125057705276382412822))))))
set_option maxRecDepth 524288 in
private def p14903 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x125424c863b05460a7c34280a70c5e113c10d85f4825322d41718128826707640da40a7814e22d2094c497092a0aa41fe83f905460a7c08085950252086c31780bf0be9046e1dc8543023611f208ec2d70561046e2ab80ff8a621372068c0d10b7216b4085859c81c7126c24c88d081a303442e481070c31038647f844081a3042408285d2814b0b54163407185aa0aca01ec49b092a0fe4154829f01c200f409e85ba807b047424a8499093618dc1538297053e0a8c01e80cd014a242c2c9840105520384059856f092e18e4068844b089a18b42f982ad0c3a105c019863f00c201c2068c4950932126c31b82a7052e0a7c151803d019a02944858593047a0e1424b8639091a1192052c497092a126c31c83b904be00ac06882370b26126431b8385047a038c05d80a481c7057c07140d181a200f4066849b092a0fe41f982a9052e040c0aa85850ba9038e07c84b302650346071823b093612541c1863500b200f408d80cd093612541fe83f305520a8c14b8009002e00740ac83770baa18c406880fe8237033424d849507fa0aa4151811b01fa14fc2ea40e389361264207849b092a038c053862c81c7125424c849b0c6e0a9c14b829f054600f4066890b0b2608f41c284970c721234225890d01c50e0e1c9823b06fb0164144c30305e908ee24d8495047618d424b8495093618e414f829708de094c30d423b87e60fe41d44237807a03342a940ff81fa164a01ec03d0962154424b8495093618e41dc84990c6e1234151829f0476086c2f940f780b60022072c0530011038e24a849b0aa2125c31c825f0772126431b848d089611f2053c2ad023900f624a849b007a029648e85f280e324442f2403d8a0213842688497092a126c31c825f02be038424c8637091a100415482a7046e03dc2c9846307d20df41c186310c3a154c07180e50baa01c4139828f029201f4057856f014e126c24a83fd05460a240f680a50bb6052401e85d501c603fa053c4950936126431b8463070618741be863107d2134407b8593046e140427084970c72097c0af80e1091a193c07180e50baa01c4139828f029207b405385db007a18fa231c4950936126431b8237092e18e4226846281ef08dc0af8385017603da29fc59301a2033c318845f00e113b629f84ec84bb02d4025800881c3125424d80e10b26125c24a849b0c72126431b83fd07f20a8c14f821b06ce18b412e85f28a4b126c24c8410896b12d429240e19236154c2d284950932038406f84608b4b01340044585820e0eac31a455385520a8c1fe80fc8a87097c09b423b889a08ea29ec52d0ab2137a277c3571196080220bc49b0932105a12ec44d118907ae17182b0837307ac12e81b9088223f42774463891a118a01dc40105520a9c01d80b289b7126c24c8199082112ce26d855309a10dfe259853c8683126c24c8411007a103a036c06d001101c624a84990c06126c24b841f06fe01c2146c39f0de909660f78345088108ee12c847c80e3126c24b841f084212541fc82a9053e150c11d85a500e204f211dc4950932180c24d8601092e181424683fd05520a8c1dc825f08fa11942a8828d047608f425885d70b0a14ec0808441007a0d042fc4543892a126430184970c0a0ff41fc844b11c1119612f83b908ca11f42a185fd8aa615421bfc37f070617f415685f8923b0a7c151821a92370ff415482a301fa00640804919853e0a5c129491780a204b2478c35b0a3b000428e8537094913ae27588f1057524561cc8358823b126c24b841e822b09f408e81568227045408980088277059c09d49138a0a0aea488c175042d04a61c68366824f04a40038126921f0d241eb89131222243c1c6840492270eec1de82b492230d2420282d30665243e17782b485830b040044523809601ca0c2c185046513f62a98522899715242654215842a0a3c27e85530a01243625884638a86118a28dc51b09a71504269490b82d203fc1fe82aa9213013c182807481ff05a407f4907897a1524286490585d6240e287851a920322ac28648e586d6239415d44bf8a8212fa250c2b90a0a128428682e8890b123c24248ff851e14f429f8502894f044426a84a70a220bb247ec5530a7523ee28d854b8a82152a47cc2d5058523de02681bf00e5149e2ac8526899b14dc266411b87f20fcc08d83a88a1314ac28448f5802223ce46f8001117722ec26944ab827e0442254c001095612a2257c4af09d523c6257850a91df152425e48c7918e060a476c49b0932103c20882cd031a0ae40bf85090a5613a2475c5050942143417648e991c60af2473c2bd11cb0d6c471c5050a921462287c5410a1d23861b385fc91a7126c24b88ce8a8f126c24b88d28987151c26148df8262043a46ec44d0896236e10188cb06b12366295851e91af06a421048d58a6e1472469c1c10841234616a840e919f0c0c20f48cd86b60814465c51f0a5613e2464c1cd0305032e09880110195231e27284a109e60812462c0bf0d09230e10084f3094213940c048c1841e080a25cc547097113de29b84f6917f0bac45ec0010a1e22ee2a084a28093012445d45138a56144a45dc023001122e617682bd115e143245bc18d02fd22d624d8499081d22ce00f80089163012400448af8a921412456c2bb059a103a455c54909c922a618b82bc914f126c24a81db086d) (q (ReplayFast.packedGroup 6 0xa40c54585850a055a1f4c3e9057115be16684128ab30c5c174426984d207c415545538cc2197c15545518d521a9c1554549871e03f22a3c20702f112b6256849505f2146415888af007915160cc81868a830be415a453f8052008c3cc453b85c60aca29bc4f70851127618c849d057114d616a82b08a670b34158452f833e061a296c19f044e0622295c00d085114a616682ae8a4b0bb428fc90306b107560ea819b030d04e6092816702721012282c36306ad140e48182ec8a0314741ab44ff805213ba27dc2d5055d046608c82ea89df0b5416444e585660ac41c383c30809137e2fe853a89bb0b341ae82b289b7004425444d985620ad4166835d0576135e471835689ab036c2668428899f12a427c820089930d741ab44c78682145417444c5801a0d0225ec14b047502fe10080bf06ad12ee176836906220b2a25bc39b058e0b24188836905da240c24a44ad8736241424a427586c6084427740698146002c25183f100d1052613a8148893f014428f449d85d2126e16682f905610f161e2833a89330b5c00e8040892f08142458514892b0e6c1ad415f804e0972054c15f0151046e0af811a837312440dc40f982c203e223ec49108f90d0627f8340891713fc27d447f89fe132222fc52b09ad10fe29584ce880314ac26343fd8a8a14a21fcc53709a90fce29b84c487e3150425d43eb8a9212da1dbc52f07d50e1629683ea851f140c1474001893a00021a0c4ad00010cee24f8000827b125c09e42598926096208ac165022902ce0b580b2815b05ac05640b182d602c2057c16b015d05660b2815882ab05940aa410182d2040207ec16901f9055e0b28156866b125424542a9892e11fa153c04d08bd0a8e02d82f6853f052c04b4297816a052c48b428d85d60d640dfc2f906ba0ad20c2c05107090486176811992060d6a053c33b07e20cd201ec2cd057500ee29981bf08020fcc090803b067214f424d8121014e08c426d802503160fe41f983a5080206fc01d8339092e046446b803c82330a7c15182190dba1bec37b86710e061afc1cc8319041e17ba053c3f907e60e940df81210076126c24c849507fa0a8c14b837708c2103c20882cd030a126424a83fd07e60ddc23084010672046421f83b7014e0ae412685050a9213cc2a886d906d61a2a08cc6f70ce2136426e403b837e126c24c840107e60a7c14b813304a6103c01d88d3066100ee01081d9030e014c26f8099023222c401d412189ca016c0df840107f20fcc1538297051a0ce40f482f7036a0ea4090805b0a6a149415382a30a8d0a3629a82a907fa0a8c00f84bd016a052c1a0828c897b154c29a84e50a7e0c4424c849707f20fcc14f82970752094c25e81cb11da1b1c36186cd0a021a6a2a9c53509ca14fc18881bf0d9223b40e585528a7f007c02d83f907e60bdc29f83a88aa7007c02d829f052e06d4129853f816a0022272c1bf052e0a9c29f81e90a6a126c24c82a3053e139425e825300ae02d420885478a86151c0d345518446081229fc53500a606fc14f829709ca00f4129851f816a22ca272c49b09321b2436e86fb0dee0e64272836906b614642a485051159139624d8499092a118411184110e0606340c084e909ca14ac2a4851f09e60d6422a82008a7b016c298c30305e5137e02981d90042027a099c053026512f601e84a580b606d222fc1c7036510fe26f83170cd910a62528000869b009407842ad83b200840c5428d81ce117c074403d87f20fcc1d28401037e0cc405384df062e1b543368053087e0fe41f983a5092a0a34352803d049e10a430c40a7855a029c24b8495069912ce029809e837f126c24c849508020fcc15382a3114e10d421b831103960784199805b0a6214d405a853f0cce1b3420884b3036614f42a484bd0a86069c32281bf0caa153605180868a870064004453d893e101c35781a3037e191429e86548967125424d84b3086d14fe24a849b086a0c4421b81cb11da14ca29ec00b000114d624c849507fa0fcc151829704660ddc23045338de2151c20386b68a63125424d843507e610dc0e58311114e126424b83f9053e0a5c29886c30d361b1c366825307521402298c499092e0fe41f98919075223b436886a10de21b9c280c24f073a185446e861686830d0408044eb873a0d62251c4a30001138629b854c89bf138426f86e889c30c7c19086e289bb0c6426e44df86321bda146c4df051a1aa226fc39d07321a9201ec49b092e00f4319846d0c25137624b84950c4a189c235862089b31bec1b5868e8983150429a44b3892e235a258c399091b22f41764465873e0bb2220c01f0881118e0c1844f895213a21dbc49b092a0edc2f4444d8396231a225c36b082d110605a814b01e110fe05a814b025910ae1b5835a882f0af41f4c0010a0a152424f43c58a92244a1dbc6270856188a1c2c01f0296027a1c1c5490a65029e238846f014d0d36156862b08da18a2156c497092a1834308846b0c1d0a2e2a482cd0a0a0ae20a3c46b08e2182a09ac5df08da178a054c14709be156426084d901520a2c09a425b869a0ef4202423d892610fa09ec3c508fd044e0b3813c811b0234089423b803e02520a4c15d067a020c1f5853d029104de0b18063076e04da11bc15f04b6018409b4213841e084c3f1410d800222ec086412989d60602053c129092e) (ReplayFast.packedGroup 6 0xaa4084813708a21244203805f02d605940ad816702d2115c06881470b4e161c2b382730bda097c01881350bb100c60f6803104720a3c2768194826b05ac2b381670b4e04dc206840902ea181c3098135068601840dc414782ca059c02f829d07f60aa422b85c701a104de02f816502ce16da084c29d07f60aa402f810901fe0a741fd82a900be16ac22485a900be05940b385af08ae034207fc29d07f60aa402f86df049e03fc2138443083e04dc1cf83030df104de0b581670b4e159c30b861304be0ee423e81ef068a137c11e40ff80be1b7c127829d07f60aa41fa816b02ca059c14a8169066a03442d785a70b0e159c30b825f077211f42aa855706fe03fc12c861308da08dc09b85df0836051a236c3ff05420a741fd80bd0176086c1b385ea87fb0e6c47842198196130c00041af82ca059c2da406386720bc202fc16502ce049c02f8063083a1a8a031c2a1053a0a9414a84d680bf05940b38127035e0ff40ed81e10cca0a9c328829d07f61074351805f0552018c0e084210862181423640638d3a1ab4150816b02ca059c14e86970432004c10784a30b7e158c2d1850f0102018c174446d8d0e1a64150816b02ca0a5434e8233044a15942fd80810b81017e0b28167024e0ff420e86a3035e078433282a70ca20fd40b584030d3e0ccc18c856d0b620bb402f88bc883b016c14443fd82ca059c09386ab07ea0a5419a83fd083a1a940d981c10d2e101c356441d82ca059c09382a70ca205ac15186a3083a0c7c18b86650d3e014c338441d82d6059c2b6862b0c1a16c4236806100c618a42f0841d0c3d0ff614a816502ce049c150829d054a0ff4332847109ae1a8a238c05305110ff60b28167024e0fd414a8335035e0a9c328816b053a0fec152807d03d20aa435683fd0146190c0cb846e835f05940b38127036a06bc0e080530cca129435182a1053a0a9414a847109af0e642a8447182ca059c09386ad0d2e0a840b5829d0d3a086410785bf0ac601fc2f3446f880e1a5a21bc443086d11ae19682f688b3013c18482f487fb0ff4237846b0ad50ff62b484710ae10ede26b82bc84e705942e1816704ee09cc06884590bed0db61db83fd06d904260b2816702160424237859a8b5305940b385c5020e16a22d5c16502ce16aa2dac5b5020a173a2e3c16502ce11c423685b68b5f05940b3846b0b5716ac2e3414782ca059c0a385ae8d4b0fd4201805300b60cda25bc2d5096d18d618285a505ea18d420282b08d4318dc15543c1878204ea0c3c1d9030d1a6e0fc80b28b9307840da4089863e0734044441985920d2416541c985ea0d1c17b409d8392027418784230832109216bc2d70b91077618f848c83a307740e8821e811b071c07182a7061e1794046807a8bd30c5c2f488a88d1f0e64345c35911f611da342c53107ae0bd2338c023012d14ce29982b88cdb05940b480270ccf0dd4074466183b610e232ac16502d2009405a823101cd09d61b5822504e9193e1b58225119919160b5816500460ca404b43eb87d60cea31fc243031102760e4817a8137026c001809c85b7048c1e08112803b0b6c00e82c68c770c6420b463983de0d1411e4637871a0e1c164463580aa0ca41794633865a0bca116c025045a062a1a9c36b06ad0a061a980b0847f0f5c19c403b83120a0411f803a8c630d2c059462f8382108a316c1c102ed189e143827f0949189630882b505ea0ac41c683d707760d2415546238c220a8c16382cb07130f541c443e187c21612292c3990a4918860e581b08c3b000c30dc1b3036205dc0bd824504c209ec0f9821e848b05ec12281768c3300a416341e5804207940c5429180520b2a0dec1bd05360a440d781b300a605dc0cc81e88c23016c17943e387320d6a141c3e3066904861cc81208267014c0ec8021050604ca1f3c1b504c606c21c4c38904b509e618f82ec822f00a40c38279036901e60e382a700f2099408b813a87cb016c01484a50507061c13cc1b104f209043084227836a18440d84157863e02261768907011104560ed83e502ae09f408a8159036200940c58187044e18420abc1db07ca16ec0da828302ad0f961f283e70875055e02b81568c2307dc131821e88ff0d6423f85208c170084305419782d605a400d8197007d183e0b581650c17076404a460986d6239a20cc26b083204f415a45e38842108c13583c987920aa22ddc1db036a000c0c5415584fa0f6c08f8154872308942dd40ad816602b40fa85e284970e44125810083fb07f4059438b87220e2c2304605804e0dd416540ef85be1052075c0eb000a03ba301c30f0561180602681b104f606ca2fec443087117e603d807503f202c2134c443084500ee01d826889cb00ec2724139807604e212dc03b04b5101601d890e855700ec202421f80760aaa10ec21f053208722fac1bb036117461c982a28b6f16dc2e845ab820e16aa2cbc537040915d62cb80cf0ae9172e111836904e916be2d785cb020a18222f9c0ab008117a61cf88ea853f014414f45b78c2e04142db45e5809a01da2f1c0530361176e1cd83588baf00a40c445d5803600222e9c05b0365128616683190941151e0c685468b93007416440e3838e01340d8403b81c600ea08cc399023116ee22781808b73002c1a045ad801612a22d2c04f06120bca2cec01b030d165602a80088b27))) (q (ReplayFast.packedGroup 6 0x494126852c80670ffc1fd8367006601c433e4033806602d402582110cda1bb21adc24d00620e4c478404b816a1a5c1ff83f502d6059420181690aa21bb401380e701d2088c1b4820109f223641ad83930096126433185ad0c95154605a816502ce0d8c237800302460494126855088df05940b480e70b9603a2019c29d0542086c1fd83ff06ce1a5c01986ad04220d8c237816b0ac2059c2d088f70ca201840e085dc820f0e4c09c40338d2e00cc10886ed020b0fec1ff836700e100ce14e82a104360fec1ff836702d6059c0b4810506c61bb424c864b020e15cc2af803305aa167a083c3f502d605940b383fb02d202f409885790cc6041c48483a70b0504160b281670b4216f4083810511b51a5e1a286e48d0f015c12c4685880e1aea12cc3f504b10d1616a83448ce30064338403f82d605a401f8041031a0b34094467182d605a417180408c7b0034008863c8ccb00441a046458da619fc10886f88c870144092463582d6059419786708c570b8c301462987ea05940b383fb074a0492310c36b11e1011e0d180468c370fd41fd83a48b2b005c2ca4409878e1022309c7a90f5a0c5c3d345f98bf220ec1ce88988bf30e641cf883c8b83110c209426d809e00220d6c26d035911fe1b182110c261712065c36308fe032a11ec3630479077e11880250311074e0ef81d28ae315344128399104515361cf839d10cd151e35083388a8b1514417839f10f915161ce8399105914be02d81b0811f023c08444bf80ae15c40914239877608e41b34493862214c2047c3a9077a184203ac0750696023c2fc40c981ea0034064413d8886108c20f826f02790f561dd838707aa0aaa239c39908e50f4629b820286eb0c1415842d9873a1702113c4bf0a99085627484f90a8e060a0a4c3d10291017e249805e83df006c1ba419380a6089a099c0570c350086099802103dd06460c9819104290b2e0f085fc84b70b6412d40e5804203920e9c1d3043d089e01081d903de14bc113419b864e0b2a0c3c44f044a149c2a2818282bb061c01081ef02ba067c0cd410b844a0dac21488f10216149a08bc02903b207bc029811687cb06841f24615862217f2113c18703b20574113432980460ca22b7c61502c11246221840e82eb05d404c448f838e10920f1c4071029058645788ab057215bc0bf410b899a042c06e415d845e078c0c540d782ba058406b4475891e124423a461f87320c5c3044179844a05e224ac51d0929097e12f835a823711dc248811b021d187630b82a708b203861df80e08c2f071c30b461b838a09440d9461987360bb2302c3110c0915be0c6856e8c2f0c2421243ad85f20eb230ac43d0859184e27880c88c1f101c3a3451f828204421d6c39b0a3e0eb2293c2250b2d12ee1a088f10a2a12ea1b7c52706dd182e1cd848c8c0f001c0e0861a84b30a541fd829d04a609622fbc1c102f517ce1cc81dc847b084411e45e38bc605ea162c371058917b61ce824f0b8305042e084288ba30e4c2e845eb84a600c22f3c24f040917861c981468a8f08142a2c1cb049a12920bcc1810a8e080201dc545033205e401d81768bbf06dc0d64463844a118a2ecc21110c9174617c81468b9f093410245c9844a133a2e3c26104351136071844d054d171610882008acb1594102419d839e075c0ce45c381aa08122e0c3f902211136126844c86530ca40ca86228ad308942b445bf844a23221c4c2f707120bca2dbc4e909f209ca259c15509650e26177861907120a422dac36306b116c618c848c8b5f203c05a88348b570c6445c45a9904a02d440344ab83c212aa2d3c805016a208a255c005000e06d4259824d095512561b584948b470784071459b8a2a15622c9c24d035d161e09d88e306a513c626184f08ae309b40d9456989d213e42b4456b86c60d4a2b4c00704e5159e0ed80fe810b23bc04245658222158e22f84f88aab09fc12945518726236a296c393119913b6276881e89fb03cc06444ed816a200226fc1d901fd135e40480b5104d134624081b888e3084406440fd8156001407e446d873604e207ec5f301fa010a224c36b05790f2e1b588e906a504ee1b582ba80ef076c0c5407380e601dc1e5813a88230bdc17983d5077a0ea2206c16702d601ca0cdc19b043d1026132813a833b087c114819c87cb006c0c4419d833a06220acc28502b102c60fa80b0850f0a1c19a43af83b60f9a1d6c39b05d50dd60d0804483e307c40f44355836e18821a4c39b117d0d161ba802705910a3e240847884e708140c18267849a072c0da425f8622174212cc3a9006108f6127839d11b508e61f783a882c70dac28041398a3a0d6202fc16300bd012e0258138846f013c31a4079809a01e208bc1170b25046e12f811a826b0d1c09a422186061a12046c051011902b634d80ac83fb0f942c941878042061a0f2c1c10c3904ce09981e483df014c307411582ca04520f6c0530c1506e60ed843a81ff009407f41af80a617220cac0550c8905d61aa81fc82b7009429640fd848e03f20a3c05b05e904de2218410826b0d241584109875e0fb41d640ff8462062a07cc3bf0551038613382a881a303e41b284fd09a1017e0f7834501c100c6150829d07f60aa407f8407021204dc224845101a200c402f82210bd9017e02f824f0d61034602f81af0c2900c607f829d07f6) (q (ReplayFast.packedGroup 6 0x6600c81d2832f00641ea41958032151a0bbc01904b500ee00c803a82d70064303416980320e220b3c0190339059600c823682c700640f24145803207420a1c0190c45049e00c81fc820b006431240eb8032139206fc0190809034e00c82aa819f006410f40bd85a20bfc15840bb8606000c002853105820ac2054c30309f502061f281ef01be090c2a4407f80aa11aa037c06f0d35012e0bb82b10836104a01bc31907d100ce07480318486040200cc07f05f200cc0258037010202ec1b5835b056e0fd400c83ff06ee012c1b580330682145425484f902ca059c0b480310152058c2b982030aea03141cc867e81770204198824d006612a427c80ce806f00dc04081050dc20e6437240a986aa1b4a040c30300ff020403f8037072614d405d407f82d6059404081ed0066012c1fa83fb056e02ec1c983a5015201fc0c386c48177096402b846f028e0014075407f80960dac03f40818066012c040866f01760e4c0a383990cd502060198081095213e405e8037073209640b28167006e0e4c093824d019f113c36b40bd80660d0428583190a6502ee310803681030964019816502ce020401b8393024e051c12686d3095213e43228202810300cc02584a9068213e429080810726051c37982b506d61322040c2b707ea100c040861106220ce405d80a980961b5c1b580a8817700cc20b804b06d60fac019804b0406133c2e4824d044616ec362408180961bcc1b58030806f00dc04086cf006e020433e80bb017a1b9205dc037010219f4019842907e602ec23886ec817b0d8c37640bb806e020402586cf01a600cc254867d09f21714376408181020da400184ee81030da405d8369010102ee12c816502ce13bc002861b02490206277825902ce0da40b28005024a0b5416182ef0561018601184ee806f05ac02581690102126403080a9006e02ec07a80bc817700cc26a804a815300cc47886d6806f088c0188081032a033c0b4816b093201840b389090066012c47882250cbe1b1405185d7031a02f407a8036810300cc47886e480ff00cc4784061806623c4324403184b2040c00c83ff07ea0a840b5816502ce0a741fd82a5052a05a41d28031049a065c1bb80bb0af615dc2ae807f00fa008c0288097012a18d415f81a9066a1624291857d0b220d0c159806104ee0f4c054835d0cba154c1dc868e80ff02ec1fa83fb074a033c0b581690aba05942bd804b07ea100c0a28143010201fc2c5857f066e109c21884330b1e1644242855b06fe18e2067c03311e219ba05dc16902d600641fa83ff032e0ddc24c83fb074a00c4126804b02ca059c05e80f5017619243238599019e233205ec03311e21a0205dc04b01ea02ec05e84da832f0fd41fd83a5006209340258019054205940b3829d052a05a42c685cd0b66033c2ff82330aa203d405d80bd0be2136c0cb82168aa31a04466867a8a6f0e64478452d87260a22294c31905d106fe1a481bf08d90e9e18b8464808f0e641754033874e00cc0238011002619d2023c0330ca600543264033808e18f4019404782d605a4171804689b7192446d864688bb0154319444f84060fae34082110dfd0d5617583990dad0cc61fa83fb074a00c2113c2270945012e00c804b0d25048e1ac810785720d7429440b983b606c2036c363020d012e02580190d1a006434480190ce60d8c1fd83ff06ce05a4108858102ce168405c821106c614741ac839300da00c2075c3f502d6059420180970662025201bc3eb006d00e61f58038807f088c07340198a5a0ffc1fd8019059a0d9c1594019803219c432383550d9e19ec006833b115600fc0b28169089e0da40758123044608c433486c107d223240c183110db6072c22e843a889f0064338864706aa1b3c33d800d07890d560b48165004e199c2278311003219c4323803f032a19a402d816b02ce02d433d869d001a0cec000890911de12e432b80a30262021c1aa8064889f00643388647007e0654334816b02ce184417c89090cae002c051866d016a19ec000869d097204c4033440d889e05fa1d5c30303d500fe00c803f0cae0e9e02681c7081900fe00c86d307ea0fec01f80b50cf61a7436b83a700220e6c018824d11e500fe00c803f0d3a015c314403f807e0fd41fd810307550cc60f08330807f00fc14a829d0bd511be0b281670c85048e00f80f6807f05940b38057024900ce0198640807b0c0c15840338016193200cc03300321bfc1ff82a102d605940b3829d07f60a9414a816906ce1a0401f88f70aa6136c008834109f2142c2e2822301d60acc1b4803c80db09341e8403f80321a1437f4019807e006400280030ac205940b3825902460934025806d0c8201cc2fb867480e72304007853680db08442a8404b85420a7410d403f8a5a15e4019856108de05940b480e70462012c074822306d20ffc1fd8679007e0d9c2b9864102d60a74005864d056a01b4039457982ca05a40738231044603a41b4856108de00cc33c803f0ae61904005804d0c99012e0b2816901ce088c074836900ae012a2b9c8f109520e4c27c85cf006115860b2816904b202d4343856102ca059c12c80b50d0e04941c986290caa1b2c0b480190c9615cc10a822301d60da4341800d11e115ce254800d0d05158607480e706d2088c025455f831e05fa296c0b504b1012e0b281670246) (ReplayFast.packedGroup 6 0xb5c383800d0e9d0e963b280110f9d0106055804082470c0c144853107260c440914377802a1d4a1bac0150e090b861ae853a8427084c15842ad880e22520f2c407113906c602981e10361066e009848c8043066c07982ad00520b84010837503ca0dda199c0210665079607984070ffa21140f282dd0f2d0dd641287f910420a3c3ca42e1833600a4156804301e6064c1d488250ff20dd441342ad8336010c012823105c20ab41d283a981e6101c3cb81e50e520eb442343a5833608c4156802505c20ea41d28722875b003c0ee43a981e615c441381dd0f2900a601480ea824300a4090433587320cd21d2c00d0f850e06221842086df126c47242cb8a3a16d2147c36b0351066e0cd8381103907b6126828e83370dbc0f6819b01e60e64203883f05961f2400a848c87130c3c0e382a700f6102415a42cb86320c5c3cb884700a60e220cdc345003a066c19b84070e52063c007839083db0dbc40f81ed104220a4079857107520e94188831905950ea6410882901e6209c18b83a583ea1f0a145c52505da0d74286828b056507b61a2801d0ff21c8c112844d03d90e3e01180ea814b008c052436f86de20921c6c51d12290e260d781e107ce10dc2448252870f083410043858682166a1c1c3830add0e062038832861714ec18581ea86ef101c41f43758c3e2082165c2cb0f290dbe203884483db1d7400581ed099d0d561b48536865f0cbc16540e781ce0f8407643338886076c330830d86de04d419940c98a2e130c0644211861e13620c8c30d055d03ce1bb87270f8e21041ba8843106a148428283690f8e08444208363001a0d540ea8429099e1fec1f9822308e203cc0c881f286ff014c0f9437780960d521bac355013a16e43af436f890e10da094c36b044a04a21aac35510450d9e28084dd0789068620a81a1081d0d6e2e781b486ab101c42142e1846201da109c2e1042501061c7838d00810d4610683d0869f0fbc080434d88860ce21a3c2db02590d0e1d48288866f101c41c4335862e1232198c45108aa1a2a193c07106170be41ae82eb060f240c48a412189fe02941b4831102410a6e14d81e885ef0cfc1b6403d86a200f2178c24f040503e6467828901f2108a161c323058509be211841f01f309bc07c404f809e037a172c3ed07de0d9a019c03301e10a7e00f829e857f0894035417b82f609142e3419781520c0c05e819705e20afc01e41d18616074216ec36b0b550b5e008801300161c4a10cc30704310b563a680130f750a863e580130ea1066e20387fc82ef0c9c10f817708b6066a0bbc327043e110c150800305ee0bcc0bb845709210a8619382a107b2066c00182f6834b11a40d2813685a30154082c30302090b061608837073216ba121c1f70485054e02a845d00fe0cb41de818502aa054c1d44277842209da074c02901d10b262fa80ce858f0dac06e4155803e027a04dc051013d01be02d807f08ba0cb40d781e102aa06c4037809a85870cac06940bf817e036a123c2470c7d0b061ce839f111d0aae008842884c30d8c46d41f58a0616d20eac52b07e603220d1c62706690646001800701d905fe118834c81d30eec31b80e882f3009413040858016021203ac00300e903a601480e8822b008408a40d9831e0642059c1cf0be9025e0d182b0806b0014075402d915e00b415d402b8a4200ac1a0402f800a001c041402d9156132c06d8035030100ae28c84cb06d622bc0178179027600b406c813f057a0c8445482cd0622002c006802b012e1e2c1ba8748812f0ac40028007013e025c0fa834f0c0602ca017c005000e00bc041c1d500ee0ebc0a1403b800a00ea017c51906d60034017800b0ea2003c04e87ca805f003445584cb115e001400382bb057a00bc0168311030205fc06c8225039604fc041809f0f1105e6007800d0a32148424588ab000a1fa43ea803b02f21f7a152c1f50c0207a2150c3dd07be10d214ec4071101084e17280d2841f083c446821310a90a560c681fc841f0a54106820f0fe10a562ec87ce845f101c439422986de0e120cac39b03b9050e1178229019d02ee194805b017602f414482210a6202a40a183bb032902660f08053036201bc04c41a38c5a102c317404b83460b8c02540eb85aa03aa148c86f04222162140c80b100208443dd42778fa61fd410787e684330bfc06941fb849603b20d0c1fb034d03461c080d081d70b2407582c6823b0b3418182ae8163007c458409186960242057c5090a261272021c1a10085021605180850675007616b853b023a00741c383c307ba04d4069408b86ba0eb2040c011043101ae10084f10191010e2ce801b05c614ec0f5808100860d3c2ea808b00d602ba048c0910161050e1938142846f015c0f9c1c10c5a06cc0d8817b048a07cc11b4261846203fc2c280f084b707d414041678036059a057c1f5015d0966129827b03610926203888c84870924067406f869e01ba11bc26104f6033a119c4f711aa1384101835908a611da10fc4430869037e298828901be00f2049c05302a2052c04981b507ce094a10bc24f07a107f610688c283df063c007840c83db20a410887c283cb210c1cc884481d30a4420c83d701a500c607480f1071e00c20e9c251097d02fe2798519017d074616e82b081d70f74158834701d506a618c8120833b0ad415982f90941)))) (q (q (ReplayFast.packedGroup 6 0x1e84190804f109e16fc0e684e7098210b421e80f8809f1e842ea886f0e6601ac027876880d70c840058085077a0d0406a850b00d5053e0728055023a0b6c224850b095e187c3cf83a90c3e0b6c304857100ae0dac2ea873101da0f04095c00b0ecd047602d8107839e0472072c05501ca014c1f98733020e219c0c9884f044a04ac010824f092e0e9a095c0e500a60fcc3998193109e014c04687690016099a083c0530326213c11282150a1221bc035c3030a621f4c13b8311020e01aa072c05307e6039c07286090ae218241c9812b0c3e1cc40a7884c81cb0c5c02983f30e62053c072884c829f0dac112802d09e61464100835308aa21aa095c05303b2057412881ad0255039e02980e706220476296860881cf014c298405580aa047416d80e7100e1e4424d880481cf0b6c073814f00ae013401085710ed2093c47a87d2829f1e842a18733029e213c0e6822701da1da20a7c0250011039e16d82b7014e039c02b80210ae204240a78179011614ec426879f06ba0f1428c84ea82f308c407f85fb0356183410e81ff0bdd053e02b8021009a0b6c127860d035603fc0a740e78a86039c076c30f0c06071c071825b0bc9039e2a182db01da15c44738369029e150c11880ff03be00940bc80e7033e0d3a076c54301da053e0d082db03ae068c386814f0e61068e16d800b090a068c3cf41d7909a1cac0d1c399023d06863b3874b0ec2053e1cc814d878a0f72076c543046203fc01282d707820da40bf80ed029e092c1438460823b0474403844d1009047e005848c823b014c1f980b105ae047435e86b910ce1ccc3b48317070a12341f4841707660bec1e682cf06d9047616b811d093e00843058767055e1f4208ec3170ece1f44157846a80ab016c02a88070a861ccc08e87a10642047c42781cd009e128208fc0ff004a072c13684a0823b016c2a181930162213c3e9808f06220c8c04980ad0476072c1c1829109e60bc41018825049a0a5a047c01f0162016c2a1811d011d015602a805b056e0406298822101f200f419c407580ea09b2077c14d023e12940f885d280ab00cc02a81d70ff10156080859500b6073c1418369083a0e841d181a300aa119c16f81a101de090423041cf80b6124a019c59500b6007c0e7808f0622024c19581fb06d200cc1fb834283f7016c141408f80b60a8c208808f07de0f6c01941cf8162165402d814b03a604741888323065602b411d8145045611041b48373075a239a08ec611053e0bfc056410180b617540fd8321023a073c08081d7901608f43dd41018326016c2ea823101fe0094073824702020fbc0d1838a839f1fe439180ff004a072c1368159844e1d7208ec1fb0642016c07b880b076e0da420e83930746068c0ac824d04660cc428388db05720d7408e4159832612940e781d702b2074c067814308d211821dbc321050714b447340f7804a03da0fdc19300b617543c887a5046203fc01281d70f0a0d8c29e831105060edc1b481fb08c10b6e18b83210f3d0a5e02b80b102960a5c0e982da88b7116c3b344a1844e1da21e0c3bd082e0c5c3cf41c3839606dc2974075860a16940e18147078201d224ec05b01bd126e292849986ba0672243c49f060a16940a38135047d086630882a307460862061c0c309d5114e2298735019a022c26b445388a6121c3ea44538faa135c00681be86df0c6422942dd87360b7208cc36b07320dbc08c448991ea1f52243c00d06cd12161e2833a88df0c5c22942278016089a235c49f00411176045802088b700443e8428b862e0a2a229c4c709360fa2226c31707320a2a036c28900da1f32157c24f089902fe112813b06d602fa018c031055d113e00381048593006416440e181c21092226c39d11e9015602a82c304320bca174c399097501c61a085210a2a14d403882f906ba0ba21abc54105d50ba61ab836905d20c4447c4391831e0e4221ac44f089a10d41a28807044a21bc13b84ce889f10d400e843388661cca226c4350052213a089c2510226049221ac435089a0074307444d831e0d142038819044a07f43fa44358052101c4424433801a1f4a20fc2070bed08b606781d704590a6e112841e84f7072c2ef425980b614bc2e9827b0536096220ac015042f083410b43a990ae21342df8868811305041cf808886eb0dd438a800f0f990dd600a841485af0ea416b800f06e910c6218870d002a1c2a218c00f001a1e12211c71f001a1eea210c72b001a1f2a20fc141049e0e7c2b242678a4e099c23140f9860603e220dc2ff0569106626e8352882b00343964041800a010205fc507115e133405f440b86ba13f2204c05107e503f628485130811010602080fc88130c5c2ac849b0571101600a800f0e310f561ea818f03fa08940f54403880e1fca1b3c36b06cd0ffe112833b0b9222ac1fdc16f0301026e0e5813f01350fd620387f687e7005c00443ed86d612b21f5c013002a1d521bbc01306ed0f9620387b287c30c5c30c43df863e0ba21eec50d04f10f6620387f487af02bc274433f867e0dec1b643d5880e1d120f5c407102d022e0f5808b0a750c7618e822887a70e6c2d843c5864207341c143c3861e0ad41ae846c877b0c8420b409980221f4a037c06f003e02621ddc0b50a850266196809908b90ee61a085210a16048a1d7c00301d50eb610c85e08753) (q (ReplayFast.packedGroup 6 0x120c02f40298952085c27184f9004208342678203044609340c485d3031a06dc0b9401b81d2034c00d80610052048208ec04d0105034e030802910c20184014879d093a217c074805701120e642f9848d09520474069412180ae020c01340e980c200a424e885f10aa1e74410824f073e03a401288030282147c253845f06220c7c2a780d309a211e2074c02900c2127442f8821073e215412787cf004e23d40748082823f04bc092411d8a9e0c440ed81b903da06d2030c02900c2101c3da4069873a093c034411786f20d8418a831c817b0e641a085210a2a0a32030c04300c2045c01484070fd603b405e811d0952153c3f683410a2a14841cc83e3122a1234175837906220ed40dc8365090212d423984790aae095c23e411d8fda17cc3f740618086045c0148407113622741cc833300c1045e02d8029022703e41108531007a0d3207fc05b010503f6007807081f70084111824f0b2d03de012825c81df005400787168073028c01c40e9809a1d92072c12b0e61035602a87d480c31d0c3da8061113d034e0168862818b015443440bd8026003c38440b3802a003c38d40b180aa21b2054c20311b613e41ae851306ad01d621a885880db00b4430406980d2158c46f4069841a0bc2013c02710c5019e1d2834080c300340ee4055884e009a020c36308e1009e020801d004e015442c87cd06ea207c1ce83410a4216d442e405580c201040138067086a0084016802900da01a4054834500a901b63cf84310f0a0abc1e1874a80d3065401887d080cf0184020802700d21f4c39987a1104a0034127842909460fe41f8806702ca1da2033c00d0262028c46f85d100cd00c6127839d068212a4214852109f20fe401884ea80d301040308069049e059416b806d0f0a0b6403a87ba80db08f4157876c80d3009c02080610e461e540368259103a06dc0e680690c220c4411381650eb901a617c830500d21d72036c05b024e05a40b281cb06220562030c38f008100c6018810e8083009c01687cf10aa2184410803f847a2192018c0c505e1009e013801d004e00b44308031074a00fc42f80410f3a0c7c17085248083015c1dd84090a760b8c020403f860a051c1d083a3042500c60168855005a010c42580570776099c4014027804e00c401f837505ae057c21a839908460184210838f086209e448085be80c3009c018803f06ea048421a403f8062009c01f806101a900fe01380b30063009c01687cf10aa2184044802d0e5e0e640ee879d00ae00c4425803f011a1d9201fc3990d6a1acc08f84a3085223c4189831b0a1e2354175891504ce0bf41af822880630e640ee81930f39009e016802701520b5c0b28088804f00fc01380bb10ad009e058803f0062219c036884f004e061c4034031816200fc01480bb0fa21cc4426879f00621d9c0af80e48063073423182270c0a2012013c057051203a419280b5004e02f41d080ef05de034c1698371006103a6013821905a60b1203ac02700e9039e02b8113025902c601f80b10652215a058c03f01620ca443340b1816200fc19487d10e620ca4426834501cb201407a822508fe21aa058c117007f00b442f802d0e5e21843e78057007e1e7405883a301ce03943b240e78b4a04d419c40e5805a1e740588393055623541ac835d08360ce429840b1828e0a8c17c830506221d9403481c3044d00fe01688550e5e21840c9884b06fa0e8401f880301ea0894047c47f10c900fe02b80b5011e02c400f814b052e0c8c16181d3049a02b411d81cb028a231c07d803e81ab21642f9879a80c321641aa8060816701c421a40a990be1f4400e800d0e6102263e7800d0e5d01d60cb84ee80db01640cb828901d202a202ac43108420224211404f81da0b5a019c459038e0c2407182a500f100b6027802d101200cc436811910d100b6027803310d221b4229802c8067113c016c04f10da00cc434805510120dac01681a90f4500b6404836b10b6014c1f9873503262144112802d0a320f8a02ac04f006621b402a87a310d201ae18c849a80ab014c4594033809e21b4019811d101100ce027803300b621b442d854300aa209c07b825900ea093c1ce84890ed50156027805b0a861cd443682b7090e1dac00583b88067013c436803301ce2022019c04f006621b2027c04f00aa2164227885700da0c5c27683e10a1a22bc15c82cd05660d742924055809e216402a806b00db187c42b406b80aa01ac400884910ae0e6418b806d00a6126c3cd406d862e01b40a6879a80db150c39680b1023e1d8a035c0551002215c26f80ff07321e6c0e585ab02ae0da409f817e80ab047402d880110ba150c30e82d700d9013e027805500d50216059815b045901ae035808510ce0c5c06a80210ae20bb412785e90a22129c27b85c281ab001400387d3026603543d080af033a15a41ae884f01660a440a181d50316059c39940d58326213c07e8568810b01ac1b582110c3e0dac3e8876700220f040c9884d0ad202fc46c841880d701ac3e985a910ce153412783a70a220fe427088df08ee1da423d830f091d01ae035854d05161f4411e886a80d711342d34055889e013e0728055029e013c43387a100d6213c1eb85be80d71e844338321008602bc39984f901da1da408f8227001602142b881cb0782035402b835a809f03940a7805500b6) (ReplayFast.packedGroup 6 0x5ac0748855007e1f3a01ac24f0151006e02780970036101c064803510290326027816b005a032402180cf002a101c237881a819f1efc16a846e8193113c0f5404f819205ac01380cf009e113c20388170d2a1a443e0806b002a017a067c027006a078a064c00703e6034c064408d811a0e22064c0c90eb2101c3ad40c9889e032408988050f76201c067880a8227004c203810d8f82164c1a840c9901e20043de837710220324409407b880e1d5c03d87f2820b113c040403b8076000a07fc43510e1038e22180e2810f000404e803d880e212a008c4070003221402c8081002200f4000887b0732058c25d400180b20004040403d80b20204008803d0e7a007443d8001800201ac05e403d80160432008c85300b20204008887b003a03f439e401180b2020400080bd01fe021a000c059010200f43ba810510f61f84008800108de221a000c113106600f43ba8115101a014c00f87e1026200440d781b103c209340db8000822b041443d81131066016404083ed1109044e02c8081020a21ec442849f0232203201ec09d10a6168c01e4105865e008c01e8853020a043604e8774820b01640408885003a1cf400582e881ff00543f040f3880e00ba040c081053a2132040c09d0ee2012c39b81f3046e18b42fb805301e6063410380bd00720b3415980810fb503ee07d8875063e21e207dc321063221fa076c02d1095038e0e085e2817b028402c80bd0f560eac03087a8817b1c3c3d487ab0f0e0d8c006838d0f55028604b87b9004e1e3c00a80bd00b21eda032c1990c590146028806503f212f2032c1850c6212f200cc01900ca06d204ac3e700cb10dc13f81a505910006000810d097204fc03280a1012901fe04b8225004e0fec100406f87020f24134401783c206bc037832d00fe054c00b84b281230bd411f82f2807b00f40b68002807b00f41174079811a03b201ec03d00f2220c05d887f003a03f439d407982da00f40718435008601e4048804300f205b42038023086a0ba44404091880e02443d740e3817600f2048c5f3110100f6048829d00b6088429880f9007a0b4419c40918122101c4434091880e21ec18b8407110a0e64021819b0ee902061ae808080f305b400a82a08067038c30b830908b216941df8079006602ac04840f7880e21ea074c1bf00c203ba072c0970041037e0f3827d0475030e1ce845f11b2030c087409f828a027a04bc1c10bee05ec122821b037a09ac1c0406385f2025a02cc0bb020a0164014830303a20b4415a82e50472018a067c01101930d8c1c640b986c603242b540af873216d2023c307008d02660a280cf02a2020a042c2250b6d020e029815504760d2c0564073844a01ca03dc013037d01ce10a836b00e500e60058038805f213c001c1930005009e01387a1004e00bc3cf805500521e8a017c0270f0a1e941b189150a42010c332874a804f009c017807510c1009e0178003004e212c03d801d084101ee425805510a205dc038884c80ef131429085b480c30e64185402780c2009c033c399064e14d2013c061005e009c069886500ce0e6429085b50f9d01860308857017600bc014802680c301dc03080bb005e009a03bc02900c300bc42f801d075e0d1440282250b6e03b4030407391b2142412f82bc805f00bc014802c80c303942544043809a0c3c15381c7056a01ec21283c704ca0aa2017c02f005a000c035884d01a6116c25484e900860c4410f85fd08ae072c45b813680870cec22183e9059a058424881cb08ae10da017c8670006213c016802f01a6010c112829b015e209427484f900ae09ca021c6b90d7a010c02fc319006e18ec1a0848d079a0dec28a839505ee14a2021c0990ed100be42c802d005e00a442b402f90ba0c641cc81f50f9900a61818084804b00b4013401b80aa2022001c00300522164021802510021e6c00d802f051e215a021c01b0052000c3cd802d01fe020c42b80210ace0b7440040038086017c001843080bf000c014805f004a1e44014800300360d9c3d0405f8086000c014870d003600bc016811d0e9616b427c8060805f017c014801b01fe00b2001c04301da0b5c014800300e61ccc3b4801b06320b9c014802d056e00ba039c087003500be11381cb061a17f2001c029093a219c3b387310b5a028c27c801b09460fc4014802d005e04540308003004a02e440281b70bda188403280210726047a030c01b005200b404180770042088c2f34029808601842188061001e0054014801b00e606741ae82d701ee180c16680b30b0e1c42039c061005201cc20240d3861e021609e82b48107015c041407380b2037a030c0290036018420387b900ae04cc04283670f25018620380290036018402b813306de0adc4508085102e0ccc039844a810f0c64258407386420c644514061803600a402c82b7022500a6014837500520cdc030802907c9018624e80290036101c1a0851500c22242027c4070f2500a602780290036021c0398021004a085c3c0878d092a1e2a043c01b00e6008410b84070fe60f4c3fa40738052017e00180de8053013c014805f0e161e0c12780730f1d017e02f808300ee016c07d405f8052017c20387c880bf093c25484f9040a088c014818b0396017a030c31908c9017e00d84a909f20bc41058209067623bc1a0853907ea0c84216842f010e))) (q (ReplayFast.packedGroup 6 0x99c4034025804a000404b802705a2215c3e8880504ea21aa012c097004e00b40d7824d073200943e6872d100221741b180b908a21a3a012c001012e009c01681af049a193c3dd880b0502098200dc0010952138c0c781ef04f605ca006c05300f20032007c09705ad001e012801b0012101c44d802f00c20114000801b001200bc01280970732010400380210076093c384865b0cb2003a003c041004a101c003877a8083006c0008009012e00bc0128003008a01a40108057041a101c00a84a909d213e4101824d036a072c2af8742807f025c020800d807e003200dc01b008b0924012401b8002025c107802f004a006c022840700161fc437786eb002a0e64478848d0272172408b4045804a101c014889a8037025c1078053035e01e4126801b07a100960178097004e013c42f8855004a1f3c0d7824d0732083c1308864805f0794017400f801e182c23688f10692149c19e8379079e0ed4114404180fa117201ec0790e7d007e02482d68017002c013400d83c2003400f4033880e027a00fc1e100a6007c0ba8438802f066c2e4838507d2105c1ca8397067d004614c82930826090c207400985a202ec004400b880e0282004c05b0201000e001800102fa00cc00582b700b6025c06a840700120eac08383030f8203e40238045088e02440e28099012e0354203800300b6002400581070f82007c298831105120e4c04988e704560da4026400d8126020a005c09701aa101c3f880bb0007025c06a84070fe6000c04b83f501a9000e001844d0013025c1ec80d48007025c06a8407012e03543fa87f1003a03f438e40018002019400180018002002c07980e30016002411b882e8013040c00580590012220c04e877301020c5c15b81f303a2012c02980ad0e7202f405380a30a8a04242b6400b802e002415b801101da0dfc00b805900120adc02080bd0102002c30c851111aa12642ed400b8012002c00b82b7002203b4036800d0f89005e005801101c6009c40e81af0362093402c80810736071c3b088f50f95002e00b8011046e0164040805d00120adc076802700fa07840d8872b00a2002c1cc86210ffd005e008823700861d82004c03d0012025c00880168013018c02c80970012008404084b70079002602b800880c7025c07f803c801b0164040800d0682145403183df069220c201ec001007a016404088770002021c3b7882b07361f6407b80cb083e212a01ec23700790016002834680ff0014073407d800a102203cc00507e501260028048809b00140784009800a0022023c301088a09bc0e44045828e016c07081b2808303ec309403f80a6023201dc04d071100ae0598432803703bc04440178a7e01f401340078c5601e2002c03b007e041400d8061000a011401f803b000e07cc3954005807600fc00d8017005600ec01f800501d61f6401d803f0002022c00d8017001a03d41b180410986145c48a810480570dac01583e30209011601f803b002100fe045801b012a005c01f80bf000a03ac022808b0036025400b803f017e0014075809700fe1cbc171804680ff025c00280eb0116006c04a8017007e02fc11280f5001a023a01fc0950036005c06680b70116089404b803f06d601fc09482bb11ca141c1d884cd09ee035c16380db04020814138823508aa05bc12a80d10cee036201fc017000a03ac04580970f9e113c01f82e30e2e03bc1c84095859a011e227803f802e033405b82b306ba01fc00280eb0116089404b80470fd6217c1c38015041a13e415f84010e820a5401f407f8116005c112801b000a0dac1a983cb0a32148418884cb1156122c06e8183013601fa023c2b105f20acc1ae80470035022e045801b002e05ac1ba83670129027e0218776812b0014075816b04922152045c00501d6006c227808b00c22222045c16b000e022c013802d03c202540d7408b8036005c315837706cd01ee0f0861480db012c392402f812e218200dc16b005e216400d87e6805f05ac01783d90fa500be036816b00761f7400d802e80db006c00b8225012e21bc2e284f3115602c40c181810396063421b8457026d011600b8225041a080427c8401002a07f4203818d031e00fc3a1401b855a006c0b68003002100fe00282e30a76102c022401b841a00542e48017889e00fc00b807b012e01b400d80b5012e008400b8867004e1f4c0028007035e06c42b8824d04c623d412987690526037c0a8809f01560c44219848c80f7005c00d80b502da008401f807b11161f9c44782c1002a11bc251848d0b62224c269831109561ec203dc017003602d40b68021082a0f6201fc3450035005e00d8345002d00d6013832f0189005e064803f012e00d4013802d002e01ec42b81bf01160dd203dc097007e00d40168027035e093400b80c900f603043e8407b812e00fc01a802d004e06bc126801701920e6c05480c106621f5a01ac0c9018601ec1cd81bf02e200d203dc0c30192006c05a8007071201ec227823d055e1df203dc44f00f5030e0618407089e2242061c0c9003602d400381bf07120dda060c0970a9a03040df82cb10d5030606180c1018e043c28d83588187080c06184f8807f00fc064c44f003602d4072403f889e00fa027c027002e009201fc01b016a001c0b5803f10be22243f5820d0bf20bc412784f908be237c1c48778807f) (q (ReplayFast.packedGroup 4 0x1400482d1073a014c001803d0fca01dc448400380120014081860b0622000c0d881af03c207142aa843a80070014004860b06220e7400180a5000d000e00480050682148400185b50a2a0f8444b4009802e025c1568858800b007c00e8007000a101c44a80330012016444840098026101c04b839900d60cd40cd800b00f6225a002c01f080e0014014801f003a001c00b80010086001404b80210012004416682e3001e00643be88170e8a00340c780390141006601b80a1007e0432008c13300ae000404b817d08861704037801103ee00640d340098002025c039822506d6008402b80850a1210fc46c813b01ba10ac1a982cd027e0e4c1ae819100fd0016000801f000600541ff8009012e007c010813300ae00040018015080e0834021817d07a2093400d81b3036a00140dd828503d201e40a58720802f000400e8007003e010c1f5802b0012000c10684070e021bf4452877f11420c5c00b402b803a001c00f800100860fac04b802b041a101c38086fd005222842e4881900be0034005402b87b2007a00ec097003a10d400f82ad003b019c05d801f068a0074011c40711210076000801f017600741ea80bb0806007e04b802700a601e41688025000e008c01a801f05d201d2012c001012e009c0298079005a003401288590056) (ReplayFast.packedGroup 3 0x7c00080bb000e002402d800b0771000600580090002001c038800c800300340018005049e00241ce80010016042c23683fd0692182c254842907a20de41da854f07f205bc23a811102921032006c00300160014004840700621fca005c003000a00241278407073a004c00a817105e213e427a845f0a96046a001c00300160014081803b06ed002e0018097004e014c03c83748007025c001802700aa216c1978025000d000e00280090006002c1cd800d000e16c41a087890a4202bc050400d80e20022005c00b000e00241a085210a16008c02d81228017001400480bb073a1f9416588908007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14903 : (runProg 6 (evenMask 217) (s14903,get4 s14903 0) p14903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h61 h66 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u123 (R u121 (R u113 Z2921 113) 121) 123)
  have u105 := (R u123 (R u121 (R u113 Z2933 113) 121) 123)
  have good : Claims4 f s14903 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z7309 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2484 112),Z5704⟩,⟨⟨Z309,(R Z7609 u122 122),Z309,Z309⟩,(R u96 Z1603 96),Z3211,(R (R Z6206 u74 74) u105 105)⟩,⟨(R Z617 u74 74),(R u118 Z1953 118),Z3615,(R (R Z6643 u105 105) u122 122)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2255 48),Z4984,(R Z7037 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7402,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1359 u74 74) u122 122),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5823⟩,⟨⟨Z353,(R (R Z7800 u105 105) u122 122),Z353,Z353⟩,(R u96 Z1653 96),Z3320,Z6316⟩,⟨Z663,Z1996,Z3706,(R Z6776 u122 122)⟩,⟨(R u116 Z1025 116),Z2330,Z5120,(R Z7088 u105 105)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z7461 u105 105),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1444 96),(R (R Z2866 u52 52) u54 54),(R Z5962 u74 74)⟩,⟨Z476,Z1798,Z3392,(R Z6406 u89 89)⟩,⟨Z735,(R u48 Z2047 48),Z3854,Z6848⟩,⟨(R u118 (R u85 Z1128 85) 118),(R u112 Z2378 112),Z5253,(R (R Z7185 u74 74) u122 122)⟩⟩,⟨⟨⟨Z261,(R Z7532 u105 105),Z261,Z261⟩,(R u96 Z1546 96),(R u123 (R Z3050 u115 115) 123),(R Z6076 u105 105)⟩,⟨Z542,(R u98 Z1859 98),Z3462,Z6570⟩,⟨(R u48 (R u32 Z796 32) 48),Z2143,Z4831,Z6946⟩,⟨(R u85 Z1190 85),(R u112 Z2434 112),Z5483,(R (R Z7224 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z7316,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1309,(R u116 Z2672 116),Z5720⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7697 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1629 32),(R u123 Z3255 123),(R Z6250 u89 89)⟩,⟨Z628,(R u118 Z1960 118),Z3649,Z6722⟩,⟨(R (R Z986 u81 81) u115 115),(R u112 Z2273 112),Z5016,(R (R Z7042 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7408 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u123 Z1395 123),Z2795,Z5830⟩,⟨Z377,(R u96 Z1657 96),Z3325,(R Z6324 u105 105)⟩,⟨Z668,Z2016,Z3719,(R Z6790 u122 122)⟩,⟨(R u85 Z1070 85),(R (R Z2344 u105 105) u125 125),Z5145,Z7099⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7490 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1457 96),(R u50 Z2957 50),(R Z6002 u105 105)⟩,⟨(R Z483 u9 9),(R (R Z1815 u97 97) u115 115),Z3420,Z6436⟩,⟨Z749,(R u112 Z2061 112),Z3868,(R Z6884 u74 74)⟩,⟨(R u118 Z1140 118),(R u112 Z2388 112),Z5267,(R (R Z7199 u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7542,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1556 96),(R u123 (R u116 Z3087 116) 123),(R Z6126 u89 89)⟩,⟨Z560,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3505,Z6588⟩,⟨(R u112 (R u96 Z822 96) 112),Z2189,Z4857,(R Z6952 u105 105)⟩,⟨Z1199,(R u48 Z2457 48),Z5560,(R (R Z7244 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7346 u89 89) u105 105),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1317,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5731⟩,⟨⟨Z336,(R (R Z7709 u89 89) u122 122),Z336,Z336⟩,(R u96 Z1643 96),(R u48 (R u32 Z3280 32) 48),(R Z6281 u122 122)⟩,⟨(R (R Z644 u5 5) u9 9),Z1977,Z3666,(R Z6748 u74 74)⟩,⟨Z995,(R u112 Z2287 112),Z5050,Z7054⟩⟩,⟨⟨⟨Z158,Z7419,Z158,Z158⟩,(R u123 Z1406 123),Z2823,Z5859⟩,⟨Z404,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3331,(R Z6358 u89 89)⟩,⟨Z676,Z2024,Z3763,Z6798⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R u48 Z2349 48),Z5167,(R (R Z7121 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7497,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u85 Z1500 85),(R u50 Z2964 50),Z6042⟩,⟨Z519,(R u98 Z1845 98),Z3433,(R Z6500 u89 89)⟩,⟨Z767,(R u112 Z2073 112),Z3874,(R Z6904 u74 74)⟩,⟨(R u85 Z1177 85),(R u48 Z2410 48),Z5305,(R Z7207 u74 74)⟩⟩,⟨⟨⟨Z293,(R (R Z7581 u89 89) u105 105),Z293,Z293⟩,(R u32 Z1575 32),(R u61 Z3121 61),Z6156⟩,⟨Z564,(R (R Z1918 u97 97) u117 117),Z3553,(R Z6592 u122 122)⟩,⟨(R u50 Z903 50),Z2224,Z4903,Z6963⟩,⟨(R u96 Z1229 96),(R u112 Z2474 112),Z5638,(R (R Z7262 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z7380 u105 105) u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1355 u89 89) u122 122),(R u118 Z2774 118),Z5746⟩,⟨⟨Z349,(R Z7769 u105 105),Z349,Z349⟩,(R u96 Z1648 96),(R u112 (R u96 Z3309 96) 112),Z6298⟩,⟨Z656,Z1990,Z3699,(R Z6756 u74 74)⟩,⟨(R u116 Z1019 116),(R u61 Z2312 61),Z5068,Z7082⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z7441 u89 89) u122 122),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u32 Z1430 32),(R (R Z2836 u115 115) u117 117),Z5871⟩,⟨Z470,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3372,(R Z6373 u105 105)⟩,⟨Z706,Z2028,Z3825,(R Z6811 u105 105)⟩,⟨(R Z1121 u54 54),(R u48 Z2364 48),Z5186,(R (R Z7155 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7515 u89 89) u105 105),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1532 32),(R u123 Z3032 123),Z6065⟩,⟨(R (R Z534 u3 3) u9 9),(R u116 Z1852 116),Z3451,(R (R Z6508 u89 89) u105 105)⟩,⟨Z775,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3881,Z6918⟩,⟨(R u85 Z1186 85),(R u112 Z2430 112),Z5368,(R Z7218 u74 74)⟩⟩,⟨⟨⟨Z297,Z7601,Z297,Z297⟩,(R u96 Z1599 96),(R u61 (R (R Z3131 u53 53) u57 57) 61),(R Z6182 u74 74)⟩,⟨Z591,Z1924,Z3560,(R Z6618 u122 122)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2243 48),Z4924,Z7001⟩,⟨(R u96 Z1241 96),(R u112 Z2479 112),Z5671,Z7293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7311,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2485 112),Z5706⟩,⟨⟨Z320,(R Z7614 u105 105),Z320,Z320⟩,(R u96 Z1604 96),(R u61 Z3226 61),(R (R Z6222 u74 74) u122 122)⟩,⟨Z618,(R u118 (R u98 Z1956 98) 118),Z3617,(R Z6692 u122 122)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2259 48),Z4986,(R Z7038 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7403,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1360,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5824⟩,⟨⟨Z354,(R Z7812 u122 122),Z354,Z354⟩,(R u96 Z1654 96),Z3321,Z6318⟩,⟨Z665,Z2007,Z3708,Z6779⟩,⟨(R u116 Z1031 116),Z2336,Z5122,Z7091⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z7465 u122 122),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1445 96),(R u118 (R u116 Z2867 116) 118),Z5970⟩,⟨Z477,(R (R Z1812 u97 97) u115 115),Z3412,(R Z6408 u89 89)⟩,⟨Z741,(R u48 Z2048 48),Z3859,(R Z6853 u122 122)⟩,⟨(R u85 Z1129 85),(R u112 Z2385 112),Z5263,(R Z7188 u74 74)⟩⟩,⟨⟨⟨Z262,Z7535,Z262,Z262⟩,(R u96 Z1547 96),(R Z3075 u59 59),(R Z6090 u122 122)⟩,⟨Z545,(R u116 (R u98 Z1860 98) 116),Z3495,Z6572⟩,⟨(R u48 (R u32 Z797 32) 48),Z2146,Z4833,(R Z6948 u89 89)⟩,⟨Z1191,(R u112 Z2435 112),Z5501,(R (R Z7239 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7317 u122 122),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1312,(R u116 Z2673 116),Z5723⟩,⟨⟨Z329,(R (R Z7698 u89 89) u105 105),Z329,Z329⟩,(R u32 Z1633 32),(R Z3261 u125 125),(R Z6252 u89 89)⟩,⟨Z634,(R u118 (R u98 Z1962 98) 118),Z3651,(R Z6731 u74 74)⟩,⟨(R (R Z988 u81 81) u115 115),(R u112 Z2275 112),Z5031,(R Z7045 u74 74)⟩⟩,⟨⟨⟨Z141,Z7414,Z141,Z141⟩,(R u123 Z1396 123),Z2796,Z5831⟩,⟨Z380,(R u96 Z1658 96),Z3326,Z6334⟩,⟨Z669,Z2018,Z3756,Z6793⟩,⟨(R u85 Z1082 85),(R Z2345 u125 125),Z5146,(R Z7100 u105 105)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7492,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1458 96),Z2958,(R Z6018 u122 122)⟩,⟨(R Z484 u9 9),(R (R Z1817 u97 97) u115 115),Z3424,(R Z6438 u122 122)⟩,⟨Z761,(R u112 Z2065 112),Z3869,Z6887⟩,⟨Z1148,(R u112 Z2389 112),Z5280,(R Z7202 u74 74)⟩⟩,⟨⟨⟨Z277,(R Z7543 u122 122),Z277,Z277⟩,(R u96 Z1558 96),(R u61 Z3108 61),Z6138⟩,⟨Z561,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3506,(R Z6589 u122 122)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2204,Z4858,Z6955⟩,⟨(R u32 Z1216 32),(R u48 Z2471 48),Z5601,(R Z7257 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7350 u89 89) u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1327,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5743⟩,⟨⟨Z346,(R (R Z7714 u89 89) u105 105),Z346,Z346⟩,(R u96 Z1644 96),(R u48 (R u32 Z3284 32) 48),(R Z6282 u122 122)⟩,⟨Z650,Z1980,Z3668,(R Z6750 u74 74)⟩,⟨Z997,Z2295,Z5053,(R Z7065 u122 122)⟩⟩,⟨⟨⟨Z159,(R Z7420 u122 122),Z159,Z159⟩,(R Z1407 u89 89),Z2833,Z5864⟩,⟨Z405,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3335,Z6365⟩,⟨Z694,Z2025,Z3820,(R Z6799 u105 105)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R u48 Z2350 48),Z5178,(R (R Z7125 u89 89) u122 122)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R Z7498 u122 122),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,(R (R Z1515 u89 89) u125 125),Z2965,Z6046⟩,⟨Z522,(R u98 Z1846 98),Z3445,(R Z6502 u89 89)⟩,⟨Z768,(R u112 Z2074 112),Z3875,(R (R Z6906 u74 74) u89 89)⟩,⟨(R u85 Z1178 85),(R u48 Z2411 48),Z5306,(R (R Z7208 u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7585 u89 89) u122 122),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1578 32),(R u61 (R (R Z3126 u53 53) u57 57) 61),(R Z6170 u74 74)⟩,⟨Z565,(R (R Z1920 u97 97) u117 117),Z3555,(R Z6602 u105 105)⟩,⟨(R Z904 u17 17),(R u123 Z2225 123),Z4908,(R Z6964 u105 105)⟩,⟨(R u96 Z1232 96),(R u112 Z2475 112),Z5649,(R (R Z7269 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z7392 u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1356 u74 74) u89 89) u122 122),(R u118 Z2776 118),Z5749⟩,⟨⟨Z350,(R Z7773 u122 122),Z350,Z350⟩,(R u96 Z1649 96),(R u112 (R u96 Z3310 96) 112),Z6300⟩,⟨Z657,Z1991,Z3701,(R (R Z6757 u74 74) u105 105)⟩,⟨(R u116 Z1022 116),Z2313,Z5071,(R Z7084 u89 89)⟩⟩,⟨⟨⟨Z186,Z7453,Z186,Z186⟩,(R u32 Z1431 32),(R (R Z2839 u115 115) u117 117),Z5872⟩,⟨Z471,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3375,(R Z6374 u105 105)⟩,⟨(R Z720 u74 74),Z2029,Z3827,Z6814⟩,⟨(R u118 (R u85 Z1125 85) 118),(R u112 Z2375 112),Z5189,(R Z7174 u74 74)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z7518 u89 89),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R u32 Z1533 32),(R u123 (R u121 Z3037 121) 123),Z6067⟩,⟨(R (R Z536 u3 3) u9 9),(R u116 Z1854 116),Z3452,(R Z6518 u89 89)⟩,⟨Z777,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3884,(R Z6929 u122 122)⟩,⟨(R u85 Z1187 85),(R u112 Z2431 112),Z5414,(R Z7219 u74 74)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7602 u122 122),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1600 96),Z3158,(R (R Z6190 u74 74) u89 89)⟩,⟨Z601,Z1928,Z3561,(R Z6640 u105 105)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2247 48),Z4932,(R Z7006 u122 122)⟩,⟨(R u96 Z1245 96),(R u112 Z2480 112),Z5682,Z7299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7312,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2487 112),Z5707⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7615 u105 105) u122 122),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1606 96),(R Z3236 u59 59),(R (R Z6224 u74 74) u122 122)⟩,⟨Z621,(R u98 Z1957 98),Z3644,(R Z6714 u74 74)⟩,⟨Z967,(R u48 Z2261 48),Z5001,(R Z7039 u74 74)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7404 u105 105),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1374,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5826⟩,⟨⟨Z356,(R (R Z7827 u105 105) u122 122),Z356,Z356⟩,(R u96 Z1655 96),Z3323,Z6320⟩,⟨Z666,Z2014,Z3713,Z6780⟩,⟨(R u116 Z1035 116),(R (R Z2342 u105 105) u125 125),Z5137,(R Z7092 u122 122)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z7471 u105 105) u122 122),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1450 96),(R u118 (R u116 Z2878 116) 118),Z5980⟩,⟨Z478,(R Z1813 u97 97),Z3417,(R Z6422 u105 105)⟩,⟨Z742,(R u48 Z2050 48),Z3861,(R Z6860 u122 122)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u112 Z2386 112),Z5265,(R Z7189 u74 74)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7536 u122 122),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u96 Z1548 96),(R Z3078 u52 52),Z6110⟩,⟨Z548,(R u116 Z1863 116),Z3500,(R Z6574 u105 105)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2162 u34 34),Z4844,Z6950⟩,⟨Z1193,(R u112 Z2436 112),Z5505,(R (R Z7240 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7329 u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1315,(R u116 Z2674 116),Z5727⟩,⟨⟨Z332,(R (R Z7702 u89 89) u122 122),Z332,Z332⟩,(R u32 Z1636 32),Z3264,(R Z6266 u105 105)⟩,⟨(R (R Z639 u5 5) u9 9),(R u118 (R u98 Z1967 98) 118),Z3663,Z6734⟩,⟨Z989,(R u112 Z2279 112),Z5042,(R (R Z7046 u74 74) u105 105)⟩⟩,⟨⟨⟨Z156,Z7415,Z156,Z156⟩,Z1403,(R (R Z2810 u51 51) u53 53),Z5849⟩,⟨Z401,(R u98 Z1749 98),Z3327,(R Z6338 u122 122)⟩,⟨Z670,Z2019,Z3758,(R Z6795 u89 89)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R (R Z2346 u105 105) u125 125),Z5147,Z7103⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z7493,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,Z1466,Z2959,(R Z6034 u74 74)⟩,⟨Z512,Z1818,Z3427,(R Z6440 u122 122)⟩,⟨Z762,(R u112 Z2067 112),Z3870,(R Z6901 u74 74)⟩,⟨Z1167,(R u48 Z2402 48),Z5298,(R (R Z7204 u74 74) u89 89)⟩⟩,⟨⟨⟨Z283,(R Z7548 u105 105),Z283,Z283⟩,(R u96 Z1559 96),(R u61 Z3109 61),Z6140⟩,⟨Z562,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3512,(R Z6590 u122 122)⟩,⟨Z883,(R Z2212 u59 59),Z4878,(R Z6956 u122 122)⟩,⟨(R u32 Z1218 32),(R u112 Z2472 112),Z5603,(R (R Z7258 u74 74) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7367 u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1333,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5744⟩,⟨⟨Z347,(R (R (R Z7715 u89 89) u105 105) u122 122),Z347,Z347⟩,(R u96 Z1646 96),(R u112 (R u96 Z3300 96) 112),(R Z6283 u122 122)⟩,⟨Z652,Z1981,Z3670,(R (R Z6753 u74 74) u89 89)⟩,⟨(R Z1015 u52 52),(R u61 Z2303 61),Z5056,Z7068⟩⟩,⟨⟨⟨Z161,(R Z7436 u89 89),Z161,Z161⟩,(R u32 Z1425 32),(R (R Z2834 u115 115) u117 117),Z5865⟩,⟨(R u65 Z443 65),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3337,Z6367⟩,⟨Z695,Z2026,Z3821,Z6802⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R u48 Z2359 48),Z5184,(R Z7142 u122 122)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7513 u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1520 32),(R u50 Z2966 50),Z6052⟩,⟨Z531,(R u116 (R u98 Z1847 98) 116),Z3446,(R Z6504 u89 89)⟩,⟨Z773,(R u112 Z2076 112),Z3877,(R (R Z6910 u74 74) u105 105)⟩,⟨Z1181,(R u112 Z2428 112),Z5309,(R Z7211 u74 74)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7597,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1580 32),(R u61 (R (R Z3127 u53 53) u57 57) 61),(R Z6178 u74 74)⟩,⟨Z567,(R (R Z1922 u97 97) u117 117),Z3557,(R Z6604 u105 105)⟩,⟨Z920,(R u123 Z2235 123),Z4915,(R Z6968 u122 122)⟩,⟨(R u96 Z1235 96),(R u112 Z2476 112),Z5652,(R (R (R Z7275 u74 74) u105 105) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z7398,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1357 u74 74) u89 89) u122 122),(R u118 Z2780 118),Z5785⟩,⟨⟨Z351,(R (R Z7779 u105 105) u122 122),Z351,Z351⟩,(R u96 Z1650 96),Z3317,(R Z6306 u89 89)⟩,⟨Z658,Z1992,Z3703,(R (R Z6761 u74 74) u122 122)⟩,⟨Z1023,(R u61 Z2314 61),Z5072,Z7086⟩⟩,⟨⟨⟨Z187,(R Z7454 u105 105),Z187,Z187⟩,(R u32 Z1432 32),Z2840,Z5954⟩,⟨Z472,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3384,(R Z6375 u105 105)⟩,⟨(R Z723 u74 74),(R u48 Z2032 48),Z3829,(R Z6815 u122 122)⟩,⟨(R u85 Z1126 85),(R u112 Z2376 112),Z5240,(R (R Z7177 u74 74) u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7519 u89 89) u122 122),Z247,Z247⟩,(R u32 Z1534 32),(R u123 (R u121 Z3038 121) 123),Z6070⟩,⟨(R (R Z538 u3 3) u9 9),(R u116 (R u98 Z1856 98) 116),Z3456,(R Z6520 u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2136,Z4746,Z6932⟩,⟨(R u85 Z1188 85),(R u112 Z2432 112),Z5436,(R (R Z7220 u74 74) u105 105)⟩⟩,⟨⟨⟨Z300,(R Z7605 u105 105),Z300,Z300⟩,(R u96 Z1601 96),(R Z3184 u54 54),(R Z6198 u74 74)⟩,⟨(R Z614 u74 74),Z1933,Z3564,(R (R Z6641 u105 105) u122 122)⟩,⟨Z936,(R u48 Z2248 48),Z4961,(R Z7013 u122 122)⟩,⟨(R u96 Z1247 96),(R u112 Z2482 112),Z5692,(R Z7304 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7313 u105 105),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1307,(R u50 (R u49 Z2531 49) 50),Z5712⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z7627 u122 122),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1607 96),(R u123 Z3254 123),Z6234⟩,⟨Z622,(R u118 Z1958 118),Z3647,Z6717⟩,⟨(R (R Z985 u81 81) u115 115),(R u112 Z2269 112),Z5007,(R Z7040 u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7407,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1394,Z2787,Z5827⟩,⟨Z359,(R u96 Z1656 96),Z3324,(R Z6322 u105 105)⟩,⟨Z667,Z2015,Z3716,Z6785⟩,⟨Z1036,(R Z2343 u105 105),Z5143,Z7098⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z7483 u122 122),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1456 96),(R u118 (R u116 Z2879 116) 118),(R Z5986 u89 89)⟩,⟨Z479,(R (R Z1814 u97 97) u115 115),Z3418,(R Z6424 u105 105)⟩,⟨Z748,(R u112 Z2058 112),Z3866,(R (R Z6866 u105 105) u122 122)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u112 Z2387 112),Z5266,(R Z7194 u74 74)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7539 u105 105),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 Z1549 96),(R u123 (R u116 Z3086 116) 123),Z6120⟩,⟨Z559,Z1871,Z3501,(R Z6576 u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z2185 u74 74) u105 105) u122 122),Z4854,Z6951⟩,⟨Z1194,(R u112 Z2437 112),Z5516,(R (R (R Z7241 u74 74) u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7345 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1316,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5730⟩,⟨⟨Z333,(R (R Z7705 u89 89) u105 105),Z333,Z333⟩,(R u32 Z1642 32),(R u48 (R u32 Z3274 32) 48),Z6280⟩,⟨(R (R Z643 u5 5) u9 9),(R u118 (R u98 Z1969 98) 118),Z3665,Z6735⟩,⟨Z992,(R u112 Z2281 112),Z5047,(R (R Z7050 u74 74) u122 122)⟩⟩,⟨⟨⟨Z157,(R Z7416 u105 105),Z157,Z157⟩,(R u123 Z1404 123),(R (R Z2813 u51 51) u53 53),Z5852⟩,⟨Z403,(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3328,Z6352⟩,⟨Z671,Z2022,Z3760,Z6797⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z2347 u105 105) u125 125),Z5160,(R Z7104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7494 u105 105),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u61 Z1485 61),Z2962,Z6040⟩,⟨Z518,Z1827,Z3428,(R Z6498 u89 89)⟩,⟨Z763,(R u112 Z2071 112),Z3871,(R Z6903 u74 74)⟩,⟨(R u85 Z1175 85),(R u48 Z2406 48),Z5304,(R Z7206 u74 74)⟩⟩,⟨⟨⟨Z289,(R (R Z7549 u105 105) u122 122),Z289,Z289⟩,(R u96 Z1560 96),(R u61 Z3115 61),(R Z6142 u105 105)⟩,⟨Z563,Z1899,Z3528,(R Z6591 u122 122)⟩,⟨(R u50 Z898 50),(R Z2214 u59 59),Z4900,Z6962⟩,⟨(R u32 Z1221 32),(R u112 Z2473 112),Z5627,(R Z7261 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z7374 u122 122),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1354 u74 74) u89 89),(R u116 (R Z2680 u114 114) 116),Z5745⟩,⟨⟨Z348,(R (R Z7727 u89 89) u122 122),Z348,Z348⟩,(R u96 Z1647 96),(R u112 (R u96 Z3306 96) 112),Z6294⟩,⟨Z654,Z1989,Z3697,(R Z6755 u74 74)⟩,⟨Z1018,(R u61 Z2309 61),Z5067,(R Z7079 u122 122)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z7437 u89 89) u105 105),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u32 Z1426 32),(R (R Z2835 u115 115) u117 117),Z5870⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1765,Z3352,Z6368⟩,⟨Z697,Z2027,Z3823,Z6810⟩,⟨Z1095,(R u48 Z2363 48),Z5185,(R Z7149 u122 122)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z7514 u89 89),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,(R u32 Z1523 32),(R u123 (R u121 Z3026 121) 123),(R Z6058 u89 89)⟩,⟨(R (R Z533 u3 3) u9 9),(R u98 Z1848 98),Z3447,(R (R Z6506 u89 89) u105 105)⟩,⟨Z774,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3878,(R (R Z6914 u74 74) u122 122)⟩,⟨(R u85 Z1185 85),(R u112 Z2429 112),Z5362,(R (R Z7212 u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7598 u105 105),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1582 32),(R u61 (R (R Z3130 u53 53) u57 57) 61),(R Z6179 u74 74)⟩,⟨Z588,(R (R Z1923 u97 97) u117 117),Z3559,Z6616⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z2237 u105 105),Z4916,(R (R Z6989 u89 89) u122 122)⟩,⟨(R u96 Z1238 96),(R u112 Z2477 112),Z5658,(R (R Z7287 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z7400 u89 89),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1358 u74 74) u89 89) u122 122),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5791⟩,⟨⟨Z352,(R Z7791 u122 122),Z352,Z352⟩,(R u96 Z1651 96),Z3319,Z6314⟩,⟨Z660,Z1993,Z3704,Z6765⟩,⟨(R u116 Z1024 116),(R u61 Z2315 61),Z5117,Z7087⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z7458 u122 122),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1440 96),(R Z2865 u52 52),Z5956⟩,⟨Z475,Z1796,Z3385,Z6388⟩,⟨Z724,(R u48 Z2041 48),Z3830,(R Z6831 u89 89)⟩,⟨(R u85 Z1127 85),(R u112 Z2377 112),Z5242,(R Z7184 u74 74)⟩⟩,⟨⟨⟨Z258,Z7531,Z258,Z258⟩,(R u32 Z1535 32),(R u123 (R u121 Z3041 121) 123),(R Z6074 u105 105)⟩,⟨Z541,(R u116 (R u98 Z1858 98) 116),Z3460,(R (R Z6522 u89 89) u122 122)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2140,Z4755,Z6938⟩,⟨(R u85 Z1189 85),(R u112 Z2433 112),Z5459,(R Z7223 u74 74)⟩⟩,⟨⟨⟨Z308,Z7608,Z308,Z308⟩,(R u96 Z1602 96),(R (R Z3207 u122 122) u125 125),(R Z6202 u74 74)⟩,⟨Z616,(R u98 Z1951 98),Z3613,(R (R Z6642 u105 105) u122 122)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2254 48),Z4974,(R (R Z7019 u105 105) u122 122)⟩,⟨Z1255,(R u112 Z2483 112),Z5693,Z7307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14903 ok14903)
