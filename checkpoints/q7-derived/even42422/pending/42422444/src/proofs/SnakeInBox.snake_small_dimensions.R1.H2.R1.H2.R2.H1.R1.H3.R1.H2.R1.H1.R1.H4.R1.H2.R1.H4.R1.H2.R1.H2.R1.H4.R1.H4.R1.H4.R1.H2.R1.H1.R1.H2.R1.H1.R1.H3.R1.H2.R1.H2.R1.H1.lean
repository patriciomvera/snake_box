import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 8707809036785230168078) (lf 57349)) (node (lf 1319069) (lf 6198817661073102192664) (lf 9002902928456405270596) (lf 1319069)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 909835987185123398) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 5033385995) (lf 3506477) (lf 115462009143366) (lf 5033385995)) (node (lf 90673421238059478307602444) (lf 7379535382582227583000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 725157614459142152) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 111059801817096) (lf 1810641) (lf 1810641))) (node (node (lf 97316510998665) (lf 3408225) (lf 7453223280784909303834) (lf 97316510998665)) (node (lf 1089973376620331187) (lf 7527109337371195686940) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197556295) (lf 1062938032275816462) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 6051171644292049518604) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738740763) (lf 927848736225869854) (lf 8707773020082839044132) (lf 50031738740763)) (node (lf 12416622745) (lf 7379508369780556333096) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 1157522971775352868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1702429936701104218) (lf 82472901722126) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 10067230742) (lf 11074084997)) (node (lf 98967322140804) (lf 6346436649659320827928) (lf 909835983762571334) (lf 98967322140804)) (node (lf 1564849) (lf 9372026955618059157562) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1098989370558283850) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293082253) (lf 3350935) (lf 137454792163436) (lf 95118293082253)) (node (lf 1433647) (lf 7600977376260437671960) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 1062938031873163272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 196819963920422) (lf 693629116787933192) (lf 196819963920422) (lf 196819963920422))) (node (node (lf 30238247673863) (lf 3482023) (lf 9002812833374113513498) (lf 30238247673863)) (node (lf 134702859460787) (lf 9150566931048665137180) (lf 134702859460787) (lf 134702859460787)) (node (lf 999912930287337614) (lf 17248436274) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073868947) (lf 6715299469142098378768) (lf 9002812839971183280166) (lf 120409073868947)) (node (lf 12819325107) (lf 9298113870836938735660) (lf 12819325107) (lf 12819325107)) (node (lf 14430134471) (lf 1125990077601628196) (lf 14430134471) (lf 14430134471)) (node (lf 9372081034554964132026) (lf 7231799294908138962958) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122313) (lf 3162395) (lf 107763145932836) (lf 1122313)) (node (lf 26940786647049) (lf 7379472332187444281368) (lf 9224317903835385970762) (lf 26940786647049)) (node (lf 1663171) (lf 8855401038958056620110) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 137449758998638) (lf 6376054815) (lf 6376054815))) (node (node (lf 17043571204103) (lf 3424585) (lf 7453232285785140805654) (lf 17043571204103)) (node (lf 7583703087) (lf 6198817663272125448220) (lf 7583703087) (lf 7583703087)) (node (lf 44535388921925) (lf 1157516373094875148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 9002758780282980319240) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 3195259) (lf 9002956948562189631514) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 7379481342685233922078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 16778535034) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863540) (lf 738667312084975628) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 121506572230797) (lf 8043564121643404345360) (lf 8707809049979369701414) (lf 121506572230797)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 91270270533670) (lf 14564384981) (lf 14564384981)) (node (lf 9445872510601273245884) (lf 8707601871202370748430) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110511187370117) (lf 3178789) (lf 137450094542886) (lf 110511187370117)) (node (lf 11879653513) (lf 6715425574329711493144) (lf 11879653513) (lf 11879653513)) (node (lf 918844288368394372) (lf 9150666044325327929434) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1056863) (lf 6051171642093026263048) (lf 1056863) (lf 1056863))) (node (node (lf 113261375783055) (lf 3162451) (lf 9224254824853300346902) (lf 113261375783055)) (node (lf 16174686377) (lf 7379454319987958022172) (lf 16174686377) (lf 16174686377)) (node (lf 112713566560397) (lf 10805690382) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 9002902895471056437256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462601) (lf 3473791) (lf 7305712384087305895972) (lf 101715094462601)) (node (lf 12282290327) (lf 9297996769550045495326) (lf 12282290327) (lf 12282290327)) (node (lf 8929206032956583854226) (lf 738678859909857306) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139654621479094) (lf 7453367388276404027404) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 86441664369572614550765582) (lf 9298140877041540218896) (lf 8707755013380910923826) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 8043708256622689763380) (lf 1564735) (lf 1564735)) (node (lf 67626341195803) (lf 97867340300338) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105597) (lf 7305793436785970806798) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1062927584767868942) (lf 1204357)) (node (lf 29140078370853) (lf 6715326495137909162008) (lf 9002920942854914785348) (lf 29140078370853)) (node (lf 516157) (lf 8043699252721969889338) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1157554859894734918) (lf 6241869909) (lf 6241869909))) (node (node (lf 24740152582155) (lf 3195187) (lf 137452242026566) (lf 24740152582155)) (node (lf 12684992677) (lf 9150422813661565763608) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 1157507576733286408) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 134149546344456) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 9002749782979330211866) (lf 7674638256168252833928)) (node (lf 1482805) (lf 8043618171436002656284) (lf 1482805) (lf 1482805)) (node (lf 61029271330831) (lf 1125988427059118094) (lf 61029271330831) (lf 61029271330831)) (node (lf 1153054011597390000) (lf 7453124193896525578252) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404369013426501156891) (lf 1144021519950659638) (lf 945846089083928612) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 8043618178033072422952) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 1157533966891794468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1702429936633724986) (lf 97866064740366) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 91269800181786) (lf 13221798021)) (node (lf 3691323431) (lf 6862945483724127797272) (lf 945864780781600838) (lf 3691323431)) (node (lf 1548465) (lf 8043735291414593568844) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1062964971585765458) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835717) (lf 3473729) (lf 6051225692985136201750) (lf 112711552835717)) (node (lf 61026049777679) (lf 7896134288639582126104) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486230763086635018) (lf 1098966828892192776) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16711753897) (lf 7231862342004387381256) (lf 16711753897) (lf 16711753897))) (node (node (lf 47830836371463) (lf 3309941) (lf 8707745992987516633114) (lf 47830836371463)) (node (lf 846777897163571364) (lf 9372080982320913285148) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5436448785) (lf 17248600134) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 6051207673089068548108) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 981886983818403986) (lf 5829873768000938803216) (lf 882796793812254758) (lf 981886983818403986)) (node (lf 16845889723) (lf 9372080991117006307372) (lf 16845889723) (lf 16845889723)) (node (lf 14430036119) (lf 882796797234806822) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 6125012664882062114830) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541129293829) (lf 3293467) (lf 129753378816036) (lf 22541129293829)) (node (lf 97318121824421) (lf 6641611576436974796824) (lf 1126010965705211978) (lf 97318121824421)) (node (lf 42336097181701) (lf 9150566958536455831630) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 1126034055919255668) (lf 14967070927) (lf 14967070927))) (node (node (lf 43433863553039) (lf 3195211) (lf 9002758787979561713686) (lf 43433863553039)) (node (lf 3288670225) (lf 6862900449926877265948) (lf 3288670225) (lf 3288670225)) (node (lf 59928551710733) (lf 891801246301208588) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 7748434226463977652232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 3309947) (lf 1125984577426145306) (lf 118209782210711)) (node (lf 12416639155) (lf 6863008537417445982238) (lf 12416639155) (lf 12416639155)) (node (lf 1522266157846528083) (lf 1157516373765963798) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114800371) (lf 7453232280287582666764) (lf 17114800371) (lf 17114800371))) (node (node (lf 8117414157133615939724) (lf 8855256889685120040976) (lf 9003074048749571244070) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 9298140893534214635566) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577273406) (lf 6567788565847425204238) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110512261177481) (lf 3326245) (lf 115460666966066) (lf 110512261177481)) (node (lf 15772115117) (lf 8043591147639215128600) (lf 15772115117) (lf 15772115117)) (node (lf 5302198343) (lf 9372063014101892137072) (lf 5302198343) (lf 5302198343)) (node (lf 1056861) (lf 7453124191697502322696) (lf 1056861) (lf 1056861))) (node (node (lf 26939175854093) (lf 3293523) (lf 9002902903167637831702) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 8043555121041219354652) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 130306155323533) (lf 738678859104550926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 9224281838754483224584) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 972878685320454294) (lf 878294296514854936) (lf 801730901007810596) (lf 972878685320454294)) (node (lf 3825655833) (lf 8043699237328807100446) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 891801247240732698) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756377656) (lf 7453376395475658784780) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 105014031999119) (lf 5829873772398985314328) (lf 8707773027779420438578) (lf 105014031999119)) (node (lf 8523341883) (lf 9298140896832749518900) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 1125997774183022642) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 9224254820455253835790) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 90170020102166) (lf 1089541)) (node (lf 1315079681447600132) (lf 7600770210677578252312) (lf 9224317900536851087428) (lf 1315079681447600132)) (node (lf 499761) (lf 8043708259921224646714) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 1157559257941311558) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3326259) (lf 134153975529546) (lf 42334217707533)) (node (lf 15906349229) (lf 7600959361861928157208) (lf 15906349229) (lf 15906349229)) (node (lf 14027399367) (lf 801729253485199368) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 6124994647185017716744) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 12013756563) (lf 3244397) (lf 7748380193164053757978) (lf 12013756563)) (node (lf 64325524299827) (lf 9371783744745506291740) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609439695047) (lf 10335821850) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662515) (lf 84671790792716) (lf 16443662515) (lf 16443662515))) (node (node (lf 102815008792731) (lf 1135020368882270286) (lf 1098968476817408036) (lf 102815008792731)) (node (lf 34638576115739) (lf 9298059825442386935848) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470487) (lf 1157540563961659428) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067032763) (lf 115458251046926) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 111061009776666) (lf 2617319431)) (node (lf 100067236446375) (lf 7822176175558769311768) (lf 9003074066341757288518) (lf 100067236446375)) (node (lf 1515681) (lf 9298140910026889052236) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 1098993768604794962) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 918828891648401540) (lf 3178821) (lf 9002704744784033169430) (lf 918828891648401540)) (node (lf 97318524477583) (lf 9371873814539030609944) (lf 97318524477583) (lf 97318524477583)) (node (lf 129206509478091) (lf 10805673996) (lf 129206509478091) (lf 129206509478091)) (node (lf 16644636840) (lf 738665113061720072) (lf 16644636840) (lf 16644636840))) (node (node (lf 10256777031044749778950) (lf 3408249) (lf 7748524308352129875994) (lf 10256777031044749778950)) (node (lf 1098981675319574692) (lf 6715371534432717832222) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027448525) (lf 14094180434) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320629) (lf 6567734521552385032204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 51129237069837) (lf 6346391609265000529936) (lf 8707755006783841157158) (lf 51129237069837)) (node (lf 16845856923) (lf 8043618181331607306286) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 891803994342080550) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 7748326143371455447054) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 97867675353126) (lf 40134926016521)) (node (lf 97318121824393) (lf 7527055291976643887128) (lf 9224435001823744327762) (lf 97318121824393)) (node (lf 1459208065542299652) (lf 9372081009808703979598) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587351) (lf 6567671468958578475016) (lf 17114587351) (lf 17114587351))) (node (node (lf 81605370651179753903570950) (lf 3342667) (lf 7748434234160559046678) (lf 81605370651179753903570950)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 1062938032141598732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788193594314162220) (lf 7748515291257270468616) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 963870386419859607) (lf 3416479) (lf 7305658340891777351716) (lf 963870386419859607)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1157540563022135318) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114800311) (lf 9002758782482003574796) (lf 17114800311) (lf 17114800311))) (node (node (lf 34636696870935) (lf 7822320286348798918672) (lf 9224471006431507546150) (lf 34636696870935)) (node (lf 16980091067) (lf 9372026949020989390894) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 891810593559330866) (lf 14564270233) (lf 14564270233)) (node (lf 17114816703) (lf 747675610851360782) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 900812294115631236) (lf 3309863) (lf 137450899849266) (lf 900812294115631236)) (node (lf 15704998060) (lf 7527091320773662916632) (lf 15704998060) (lf 15704998060)) (node (lf 5839052807) (lf 88519813898248) (lf 5839052807) (lf 5839052807)) (node (lf 1056849) (lf 9224011622776840503304) (lf 1056849) (lf 1056849))) (node (node (lf 44531361882121) (lf 3539285) (lf 8707809041183276679190) (lf 44531361882121)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306960629901) (lf 1157532865903755278) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 9224317867551502254088) (lf 8523751535) (lf 8523751535))) (node (node (lf 17044376608779) (lf 927848735823216664) (lf 9224254832549881741348) (lf 17044376608779)) (node (lf 3825541145) (lf 8043735266125826129950) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230546) (lf 1157540563290570778) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039993) (lf 9224263826554996965388) (lf 2039993) (lf 2039993))) (node (node (lf 8191210140627843104910) (lf 6641530511643681980440) (lf 8707809056576439468082) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 945863684692525124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 891790798927478798) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 2483134469) (lf 3162383) (lf 108861718052886) (lf 2483134469)) (node (lf 99517413499013) (lf 8855148807692109463576) (lf 1098986069003452484) (lf 99517413499013)) (node (lf 1056817) (lf 8855419042361449857082) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 1157540566511796298) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136398098436) (lf 3424567) (lf 134154512400466) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 8855337958876459368472) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 909815644542287880) (lf 13490512009) (lf 13490512009)) (node (lf 16242262210) (lf 9002686722688942260232) (lf 16242262210) (lf 16242262210))) (node (node (lf 1237015) (lf 3375473) (lf 7305712378589747757082) (lf 1237015)) (node (lf 11363716799950966136868) (lf 8043708243428550230044) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 17248321572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 107761535320076) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073885339) (lf 1144034165206794330) (lf 7453286337776762372134) (lf 120409073885339)) (node (lf 12685107379) (lf 8043618180232095678508) (lf 12685107379) (lf 12685107379)) (node (lf 14564384979) (lf 90170758905892) (lf 14564384979) (lf 14564384979)) (node (lf 138004481663163) (lf 137448483930126) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 134150754304026) (lf 4764852231)) (node (lf 1384489) (lf 9150341748868272947224) (lf 9224471024023693590598) (lf 1384489)) (node (lf 2105505) (lf 9298276018015710412876) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 1157559260491448428) (lf 8523604059) (lf 8523604059))) (node (node (lf 1171471) (lf 3293509) (lf 8707601875600417259542) (lf 1171471)) (node (lf 105015105872015) (lf 9371909843336049639448) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053955576194228418) (lf 1157509776025010188) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1941739) (lf 7453232278088559411208) (lf 1941739) (lf 1941739))) (node (node (lf 100615582834835) (lf 3506553) (lf 909811794506760218) (lf 100615582834835)) (node (lf 31339772698647) (lf 8043537107742221467678) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 1319022) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 7231862344203410636812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958042) (lf 7895918111459421437968) (lf 7748542329347709157414) (lf 10478164998020239958042)) (node (lf 4094124077) (lf 7896134300734210031662) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 945847192018108454) (lf 8120901705) (lf 8120901705)) (node (lf 139104664527037) (lf 6125057700878335901710) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 115459861659686) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 8043564126041450856472) (lf 1126034055449444462) (lf 11342766217)) (node (lf 112713432342661) (lf 9372026969911710318676) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 9002641686692668473352) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198713999) (lf 3490125) (lf 7305793441184017317910) (lf 113811198713999)) (node (lf 11879686313) (lf 9150296715071022415900) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323595) (lf 1098966829160628236) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 9224254817156718952456) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 747687705479266340) (lf 10330428900450345598984)) (node (lf 12282388631) (lf 7896044219945569435678) (lf 12282388631) (lf 12282388631)) (node (lf 133605092909203) (lf 1098966829831716886) (lf 133605092909203) (lf 133605092909203)) (node (lf 17114521783) (lf 7748434228663000907788) (lf 17114521783) (lf 17114521783))) (node (node (lf 34636696838159) (lf 9371846788543219826704) (lf 882803390882021426) (lf 34636696838159)) (node (lf 12684992669) (lf 9371765743541136310324) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 945853789087875122) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056893) (lf 7453286324582622838798) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1812045835) (lf 3506473) (lf 129755526299716) (lf 1812045835)) (node (lf 59927477723173) (lf 8043600154838469885976) (lf 59927477723173) (lf 59927477723173)) (node (lf 113263121064130) (lf 134151224172660) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827025) (lf 91268592222216) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3359067) (lf 9224434968838395494422) (lf 82209907429036952849072136)) (node (lf 102816619585683) (lf 7379517370382741323804) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132620) (lf 909815644944941070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1125974681821495304) (lf 8523735119) (lf 8523735119))) (node (node (lf 50029725442059) (lf 878304192388087836) (lf 891802893555384356) (lf 50029725442059)) (node (lf 12416639145) (lf 9298140884738121613342) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 1125988427864424474) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979483) (lf 945832894944395276) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 7526974227183351070744) (lf 7453376426261984362564) (lf 270365)) (node (lf 12819325087) (lf 9371873831031705026614) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 1098986072023400516) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 8707773007988211138574) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 945833994456023054) (lf 90117)) (node (lf 1319065) (lf 6346391613663047041048) (lf 7748542345840383574084) (lf 1319065)) (node (lf 12819226783) (lf 9372062982216054931510) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 1157536168196784198) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9814001127880497659915) (lf 3457327) (lf 129755660517446) (lf 9814001127880497659915)) (node (lf 11879686309) (lf 7600896311467144855576) (lf 11879686309) (lf 11879686309)) (node (lf 40136939708425) (lf 10805641224) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 115457848393736) (lf 2105565) (lf 2105565))) (node (node (lf 114908697043081) (lf 3440993) (lf 7748371185964799000602) (lf 114908697043081)) (node (lf 1089971177462849682) (lf 7600896313666168111132) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 43435743043599) (lf 1157554856136638478) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323012656) (lf 6124958620587021942796) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738707979) (lf 981891931754414110) (lf 909817292064899108) (lf 50031738707979)) (node (lf 16711622837) (lf 7379517376979811090472) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 882795697723179044) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1702429936701104186) (lf 84671925010446) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 134150485868566) (lf 13221568645)) (node (lf 98967590576260) (lf 6420223625954293252120) (lf 9002920943954426413126) (lf 98967590576260)) (node (lf 1564833) (lf 9372026963314640552008) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1157559258209747018) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3375425) (lf 16375513198) (lf 112710479126669)) (node (lf 61026184060967) (lf 8043699234030272217112) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 1157554855733985288) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 9002704737087451774984) (lf 16712081609) (lf 16712081609))) (node (node (lf 47830433718279) (lf 3506545) (lf 9224173762259030786074) (lf 47830433718279)) (node (lf 134702322573477) (lf 9298140883638609985564) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 13154656324) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 9396142092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 837756402579759250) (lf 7379382255796850196496) (lf 7305793449980110340134) (lf 837756402579759250)) (node (lf 105015911276699) (lf 8855419034664868462636) (lf 105015911276699) (lf 105015911276699)) (node (lf 118211661586583) (lf 1157562554194542628) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 7305586271203111387150) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13745036271623) (lf 3195163) (lf 108862657576996) (lf 13745036271623)) (node (lf 10920724715757726105608) (lf 7527046284777389129752) (lf 1062960570116702282) (lf 10920724715757726105608)) (node (lf 1728707) (lf 9298122896727891165262) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 141304022384750) (lf 8523604047) (lf 8523604047))) (node (node (lf 43431850270727) (lf 3490121) (lf 7748380190965030502422) (lf 43431850270727)) (node (lf 3288703017) (lf 6346391615862070296604) (lf 3288703017) (lf 3288703017)) (node (lf 51132458688581) (lf 801729253753634828) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 9224119709167897591816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488019) (lf 3219847) (lf 1062934181837635610) (lf 100615985488019)) (node (lf 11437260579666835849238) (lf 8043564129339985739806) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16174948497) (lf 17249026170) (lf 16174948497) (lf 16174948497)) (node (lf 1117027414004367540) (lf 9224110704167666089996) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 121508719730843) (lf 7822230214356251344912) (lf 945847188595556390) (lf 121508719730843)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 141298385141798) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 738668411596603406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261111941) (lf 3227941) (lf 107764085456946) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 7379508360984463310872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954873085387358340) (lf 9298239996915272777818) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778273) (lf 6124958618387998687240) (lf 778273) (lf 778273))) (node (node (lf 113261375897743) (lf 3195219) (lf 7748524306153106620438) (lf 113261375897743)) (node (lf 16174686353) (lf 8043537106642709839900) (lf 16174686353) (lf 16174686353)) (node (lf 130306960629963) (lf 17248141326) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 9224263824355973709832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507017) (lf 3506559) (lf 7453286336677250744356) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 9371783745845017919518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929206034056095482002) (lf 747686059164614682) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139654218825910) (lf 7748515293456293724172) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 87421577519247) (lf 9371927853336512643088) (lf 891810590136778802) (lf 87421577519247)) (node (lf 4228341815) (lf 9298086853637220974644) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 141299190448178) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105593) (lf 7453367389375915655182) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1098956382189502478) (lf 1597573)) (node (lf 1315079681447624741) (lf 6862900447727854010392) (lf 9224281871739832057924) (lf 1315079681447624741)) (node (lf 516153) (lf 9298077849736501100602) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 108862456578118) (lf 6241869901) (lf 6241869901))) (node (node (lf 24740957888523) (lf 3227955) (lf 115462277578826) (lf 24740957888523)) (node (lf 11611185293) (lf 9297996766251510611992) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125765) (lf 725164211529007112) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 137448081276936) (lf 1777825) (lf 1777825))) (node (node (lf 10403111059) (lf 3539297) (lf 9224110711864247484442) (lf 10403111059)) (node (lf 31339638579237) (lf 8855274910680699322396) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 10805755926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007283) (lf 7748272099076415275020) (lf 2007283) (lf 2007283))) (node (node (lf 10404369013426366930954) (lf 981891933633462330) (lf 9224317882944665042980) (lf 10404369013426366930954)) (node (lf 1531963) (lf 7822320299542938452008) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 909817295487451172) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204713140467) (lf 107761669537806) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 882795696314450053) (lf 3162391) (lf 97866870046746) (lf 882795696314450053)) (node (lf 3691372583) (lf 7379454317788934766616) (lf 9002956972751445442630) (lf 3691372583)) (node (lf 1548449) (lf 9371900864724097204300) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1157554860700041298) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552966797) (lf 3506497) (lf 6567734527049943171094) (lf 112711552966797)) (node (lf 11142328850567594819598) (lf 8043708241229526974488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1486237360156401674) (lf 1157559253780561928) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16644964552) (lf 7305649318299359805448) (lf 16644964552) (lf 16644964552))) (node (node (lf 47832447049751) (lf 3342709) (lf 882790196742488090) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 6346436652957855711262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 13556596769) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 7305586270103599759372) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981886983952621714) (lf 6862891436130552741904) (lf 9224254833649393369126) (lf 981886983952621714)) (node (lf 12550824091) (lf 9371756733043346669614) (lf 12550824091) (lf 12550824091)) (node (lf 8191327264458147414166) (lf 1157532867514368038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 6567734522651896659982) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40133315338245) (lf 3326235) (lf 11006754852) (lf 40133315338245)) (node (lf 101716168335525) (lf 6715398552731947221016) (lf 9224471026222716846154) (lf 101716168335525)) (node (lf 46734412128261) (lf 9298140911126400680014) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587355) (lf 5239505895649074839560) (lf 17114587355) (lf 17114587355))) (node (node (lf 25840603750411) (lf 3244363) (lf 9224119716864478986262) (lf 25840603750411)) (node (lf 7583703081) (lf 7379409283991684235292) (lf 7583703081) (lf 7583703081)) (node (lf 59928820162629) (lf 909815644810723340) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441600868428) (lf 8707664918298619166728) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 819742003801809042) (lf 3342715) (lf 9224470999834437779482) (lf 819742003801809042)) (node (lf 101717107859607) (lf 7527091324072197799966) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 1157532866440626198) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712098007) (lf 7748380185467472363532) (lf 16712098007) (lf 16712098007))) (node (node (lf 990895282853224588) (lf 9371765723749927010320) (lf 9224434977634488516646) (lf 990895282853224588)) (node (lf 12685107381) (lf 9371927869829187059758) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 7231871352502177021966) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 129754318340146) (lf 110512261243017)) (node (lf 15772115119) (lf 9150395792063801491480) (lf 15772115119) (lf 15772115119)) (node (lf 5839069255) (lf 9372081028500401651824) (lf 5839069255) (lf 5839069255)) (node (lf 729169) (lf 7748272096877392019464) (lf 729169) (lf 729169))) (node (node (lf 26939175854089) (lf 3342675) (lf 7748542320551616135190) (lf 26939175854089)) (node (lf 168228903354419) (lf 9297933718055750565916) (lf 168228903354419) (lf 168228903354419)) (node (lf 130306960629957) (lf 747686058359308302) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 8707809033486695284744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7969822190145161576584) (lf 878297595049787416) (lf 7453367401470543560740) (lf 7969822190145161576584)) (node (lf 8120639543) (lf 9298077834343338311710) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 909815645750247450) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125068344) (lf 8707754992490189996044) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7010483411371519295630) (lf 6198808653873847435288) (lf 909824988646293554) (lf 7010483411371519295630)) (node (lf 4228309039) (lf 9371927873127721943092) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961290) (lf 1157562555134066738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7453376396575170412558) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 872488965) (lf 3244301) (lf 91269531746326) (lf 872488965)) (node (lf 99517413531813) (lf 7822131139562495524888) (lf 1062957271581818948) (lf 99517413531813)) (node (lf 1056829) (lf 9298086856935755857978) (lf 1056829) (lf 1056829)) (node (lf 8389369941) (lf 1126008769299300422) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217805837) (lf 3391797) (lf 137452510462026) (lf 42334217805837)) (node (lf 15906218125) (lf 7822320290746845429784) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614601) (lf 1157532865501102088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 7231799291609604079624) (lf 1990891) (lf 1990891))) (node (node (lf 14161240211) (lf 3309933) (lf 8707610884998695272474) (lf 14161240211)) (node (lf 64324987412517) (lf 8043681221830785957916) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 17248239642) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056435) (lf 90169349013516) (lf 2056435) (lf 2056435))) (node (node (lf 120407194837147) (lf 1144027568137027662) (lf 1125990074984284196) (lf 120407194837147)) (node (lf 67623924949019) (lf 9371864816135868874792) (lf 67623924949019) (lf 67623924949019)) (node (lf 47834326425623) (lf 1062939682818326564) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578791643) (lf 129751902421006) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 115459056353306) (lf 4764803079)) (node (lf 11678318759) (lf 7895963151853741735960) (lf 9224434995226674561094) (lf 11678318759)) (node (lf 2105529) (lf 9371927886321861476428) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 1126015366369067090) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453732493) (lf 3195205) (lf 7231862349700968775702) (lf 918828892453732493)) (node (lf 12819226791) (lf 7896161310237346398232) (lf 12819226791) (lf 12819226791)) (node (lf 129207314784459) (lf 17248124940) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549610152) (lf 9224110701968642834440) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10256777044238889312262) (lf 3424633) (lf 891797395997245466) (lf 10256777044238889312262)) (node (lf 1098981675520925860) (lf 6862945487022662680606) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448521) (lf 17248698450) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 7305604284502109274124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51131384569883) (lf 6862900443329807499280) (lf 891803993067012134) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 8043699246124900122670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401625) (lf 1157533967026012198) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 693632415322816526) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40134926082057) (lf 3473693) (lf 107763280150566) (lf 40134926082057)) (node (lf 11879653543) (lf 7600842268271616311320) (lf 1098993765584846930) (lf 11879653543)) (node (lf 1459212463588810756) (lf 8855419056655101018196) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038111) (lf 7453115184498247565320) (lf 14967038111) (lf 14967038111))) (node (node (lf 81605370723237347941498886) (lf 3375437) (lf 8707664925995200561174) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 7895918118056491204636) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947084) (lf 1157554856002420748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399271468) (lf 8707745983091911983112) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 963870386419851410) (lf 3441021) (lf 7453232293481722200100) (lf 963870386419851410)) (node (lf 12819292339) (lf 7527109338470707314718) (lf 12819292339) (lf 12819292339)) (node (lf 118211795902611) (lf 1062938032812687382) (lf 118211795902611) (lf 118211795902611)) (node (lf 16711868599) (lf 9224119711366920847372) (lf 16711868599) (lf 16711868599))) (node (node (lf 52228882915351) (lf 7896107262643771342864) (lf 7453367409167124955186) (lf 52228882915351)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 1157533967831318578) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118423230) (lf 9002758783581515202574) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 900812294652502148) (lf 3326247) (lf 108864805060676) (lf 900812294652502148)) (node (lf 15704998062) (lf 7600878297068635340824) (lf 15704998062) (lf 15704998062)) (node (lf 12027664488512367419398) (lf 88520082333708) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 106390194915959185433296928) (lf 82472499068936) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82208726765350394861289480) (lf 3359063) (lf 945838392502534166) (lf 82208726765350394861289480)) (node (lf 100617462112403) (lf 7822230220953321111580) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132676) (lf 891801246435426318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 1062924286232985608) (lf 7584210991) (lf 7584210991))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 7453376408669798318116) (lf 32437673631771)) (node (lf 8120639529) (lf 8043744273325080887326) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262509879364) (lf 1062938033081122842) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114393) (lf 7748542315054057996300) (lf 16712114393) (lf 16712114393))) (node (node (lf 8191210140627843072142) (lf 6715317487938654404632) (lf 945853785665323058) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 8043618185729653817398) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 1157540566109143108) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 9002902898769591320590) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 4630618117) (lf 3211535) (lf 111060741341206) (lf 4630618117)) (node (lf 810742502202318980) (lf 9150296712871999160344) (lf 1126007667170328644) (lf 810742502202318980)) (node (lf 96718788214909369626001440) (lf 9150566947541339553850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157554860163170378) (lf 8389369885) (lf 8389369885))) (node (node (lf 86321394720901) (lf 3473719) (lf 137453047332946) (lf 86321394720901)) (node (lf 130303739076749) (lf 9150485864056349065240) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 909801900177178632) (lf 14027399365) (lf 14027399365)) (node (lf 909383) (lf 9224047651573859532808) (lf 909383) (lf 909383))) (node (node (lf 17044108140551) (lf 3408241) (lf 7748434236359582302234) (lf 17044108140551)) (node (lf 101716973740197) (lf 8043735265026314502172) (lf 101716973740197) (lf 101716973740197)) (node (lf 936862535504150670) (lf 11141390374) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315699) (lf 108861046964236) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815008776339) (lf 1144046259834699888) (lf 7748434242956652068902) (lf 102815008776339)) (node (lf 138001394393267) (lf 8043699245025388494892) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384967) (lf 141298250924068) (lf 14564384967) (lf 14564384967)) (node (lf 9372081034555501134042) (lf 5682272792713718054926) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 2617434119) (lf 3473689) (lf 137449289236506) (lf 2617434119)) (node (lf 26940786663461) (lf 9297915701458217795608) (lf 8707809069770579001418) (lf 26940786663461)) (node (lf 9445588753034933305504) (lf 9372062994310682837068) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 1126029660020228204) (lf 6376087583) (lf 6376087583))) (node (node (lf 17043571204107) (lf 3342661) (lf 9224110709665224228886) (lf 17043571204107)) (node (lf 855780697969049742) (lf 9372026936926361485336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173263995074) (lf 738678858970333196) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16846250187) (lf 7748380183268449107976) (lf 16846250187) (lf 16846250187))) (node (node (lf 118207768879251) (lf 3539321) (lf 9002920919765170602010) (lf 118207768879251)) (node (lf 34638307680279) (lf 6862963501421172195358) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948557) (lf 2105454) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 7305649320498383061004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280076) (lf 8043492064049366286352) (lf 909818391576526886) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 8043708253324154880046) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131196) (lf 7231862345302922264590) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92918464454789) (lf 3408159) (lf 129753513033766) (lf 92918464454789)) (node (lf 11879653541) (lf 9150368770466037219352) (lf 11879653541) (lf 11879653541)) (node (lf 117111478853765) (lf 9372081013107238862932) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 9224002615577585745928) (lf 778333) (lf 778333))) (node (node (lf 113811198828687) (lf 3359055) (lf 7453367393773962166294) (lf 113811198828687)) (node (lf 11879686289) (lf 9297870667660967264284) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 1157559254048997388) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 7748524298456525225992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573028833030774806) (lf 3359103) (lf 9002758795676143108132) (lf 10330573028833030774806)) (node (lf 105015642742935) (lf 8043618172535514284062) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929206034056162730178) (lf 1157559254720086038) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139654621708502) (lf 801717706868277260) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 52228882882575) (lf 9371864802941729341456) (lf 9224254840246463135794) (lf 52228882882575)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 1157540564901183538) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 7748434229762512535566) (lf 1056889) (lf 1056889)))) (node (node (node (lf 5033271307) (lf 3391789) (lf 13154238532) (lf 5033271307)) (node (lf 59926403915789) (lf 9150404799263056248856) (lf 59926403915789) (lf 59926403915789)) (node (lf 117661167575234) (lf 137449759055994) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105567) (lf 97865662087176) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 3391835) (lf 6567779565245240213530) (lf 82209907429036952849055752)) (node (lf 133603213631667) (lf 8043600157037493141532) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854107422429315212) (lf 909805198712061966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 9224470989938833129480) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738724379) (lf 981891931620196380) (lf 9002902910864219226148) (lf 50031738724379)) (node (lf 12416639129) (lf 9371927861033094037534) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 747687708901818404) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 9002956940865608237068) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 7600761203478323494936) (lf 7748524331441874059332) (lf 270361)) (node (lf 17114325179) (lf 9371900852629469298742) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 1157559257807093828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 909805197436993550) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 9002956941965119864846) (lf 90119)) (node (lf 1319057) (lf 6420178589958019465240) (lf 8707773037675025088580) (lf 1319057)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 945864784204152902) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1155085) (lf 3211569) (lf 13288456262) (lf 1155085)) (node (lf 11879686285) (lf 7896044216647034552344) (lf 11879686285) (lf 11879686285)) (node (lf 12101460473106039095304) (lf 17248092168) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810593) (lf 129751499767816) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 8707601877799440515098) (lf 7674638256168252850316)) (node (lf 1089973376486105234) (lf 7822257242551085383708) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 61028197556239) (lf 141296774529038) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132188794928) (lf 7231763265011608305676) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10404224882845128286218) (lf 927848737702264884) (lf 9224281854147646013476) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 7896026211044618059816) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 1157532867380150308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445753914) (lf 90169483231246) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 137449020801046) (lf 11074117765)) (node (lf 1368103) (lf 6641584554839210524696) (lf 9224281872839343685702) (lf 1368103)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1126010968322555978) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3408193) (lf 16778215534) (lf 112711552868493)) (node (lf 34637770711055) (lf 9371864807339775852568) (lf 34637770711055) (lf 34637770711055)) (node (lf 50033081294923) (lf 88519813742600) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 6125057697579801018376) (lf 16712081577) (lf 16712081577))) (node (node (lf 47832447000599) (lf 3539313) (lf 7453367395972985421850) (lf 47832447000599)) (node (lf 134702591025317) (lf 9371927859933582409756) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 17248583748) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 134149814779916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981871590655615122) (lf 7526956208386795044880) (lf 7453367402570055188518) (lf 981871590655615122)) (node (lf 138001528610995) (lf 9298140892434703007788) (lf 138001528610995) (lf 138001528610995)) (node (lf 14430134423) (lf 801732003941990438) (lf 14430134423) (lf 14430134423)) (node (lf 9372076526007534436538) (lf 7748308128972945932302) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 22541129293831) (lf 3244315) (lf 111061680865316) (lf 22541129293831)) (node (lf 10920724719606218145800) (lf 7600833261072361553944) (lf 9224434997425697816650) (lf 10920724719606218145800)) (node (lf 1613893) (lf 9371909873022863589454) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1126034055449444385) (lf 8523603999) (lf 8523603999))) (node (node (lf 25840603766799) (lf 3539273) (lf 8707610882799672016918) (lf 25840603766799)) (node (lf 3288702993) (lf 6420178592157042720796) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710789) (lf 882794047046451212) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532435) (lf 3244411) (lf 9003074042152501477402) (lf 118208171532435)) (node (lf 101717107957927) (lf 6862999530218191224862) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1157515274254319638) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 7231871351402665394188) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846764701413228684) (lf 7379517363785671557136) (lf 9002956955159259398182) (lf 846764701413228684)) (node (lf 4094009373) (lf 8855419035764380090414) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 1098969579348983846) (lf 16711885015) (lf 16711885015)) (node (lf 69827243663455) (lf 9002749776382260445198) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 92919001391241) (lf 3260709) (lf 108863597101106) (lf 92919001391241)) (node (lf 12550791341) (lf 7600869289869380583448) (lf 12550791341) (lf 12550791341)) (node (lf 954875284410613892) (lf 9372026973210245202010) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 761945) (lf 7231763262812585050120) (lf 761945) (lf 761945))) (node (node (lf 1187857) (lf 3227987) (lf 8707754997987748134934) (lf 1187857)) (node (lf 1466419) (lf 6862963500321660567580) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1157507577135939598) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 7748542312855034740744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828750302635278472) (lf 3539327) (lf 7748434241857140441124) (lf 828750302635278472)) (node (lf 1515577) (lf 7600959365160463040542) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 801729254693158938) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 882782500161093644) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 9372026932528314974224) (lf 9002902918560800620594) (lf 122606218076303)) (node (lf 4228341807) (lf 9298113875234985246772) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 1098976176418750514) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 7748515294555805351950) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1597587) (lf 3326217) (lf 9224470993237368012814) (lf 1597587)) (node (lf 1315075283132653572) (lf 7379409281792660979736) (lf 945863681269973060) (lf 1315075283132653572)) (node (lf 516145) (lf 9371864826031473524794) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 141300532625478) (lf 8389369947) (lf 8389369947))) (node (node (lf 24740957921293) (lf 3277107) (lf 129755928952906) (lf 24740957921293)) (node (lf 15906218149) (lf 9371783742546483036184) (lf 15906218149) (lf 15906218149)) (node (lf 13490512069) (lf 738678858701897736) (lf 13490512069) (lf 13490512069)) (node (lf 2105553) (lf 5682272789415183171592) (lf 2105553) (lf 2105553))) (node (node (lf 12013723795) (lf 3424615) (lf 7305658335394219212826) (lf 12013723795)) (node (lf 64325255864371) (lf 9150422815860589019164) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858300615) (lf 17248206870) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 9002650696090946486284) (lf 16846332147) (lf 16846332147))) (node (node (lf 10404369013426501148682) (lf 1144026468625399884) (lf 1062939679395774500) (lf 10404369013426501148682)) (node (lf 33539064487963) (lf 7896107275837910876200) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 1157536165915082788) (lf 1761367) (lf 1761367)) (node (lf 140204713140459) (lf 108861181181966) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 107762474844186) (lf 1006706695)) (node (lf 10846928735012546469894) (lf 7527028270378879615000) (lf 9224317901636362715206) (lf 10846928735012546469894)) (node (lf 2105533) (lf 9298122895628379537484) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 115459526344786) (lf 14832738461) (lf 14832738461))) (node (node (lf 774704907479523460) (lf 3522881) (lf 8707556839604143472662) (lf 774704907479523460)) (node (lf 11879702695) (lf 9150512885654113337368) (lf 11879702695) (lf 11879702695)) (node (lf 1486237360290619402) (lf 1125988426656464904) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16644964520) (lf 7453223270889304653832) (lf 16644964520) (lf 16644964520))) (node (node (lf 47832446984199) (lf 3252619) (lf 9224254827052323602458) (lf 47832446984199)) (node (lf 1098981675520925874) (lf 6420223629252828135454) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5436416017) (lf 13557309514) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9224047653772882788364) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 7453376409769309945894) (lf 1286173)) (node (lf 16845856947) (lf 7600878309163263246382) (lf 16845856947) (lf 16845856947)) (node (lf 1777753) (lf 891803990382395425) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 7305604285601620901902) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 134151425392676) (lf 22541666230281)) (node (lf 92919941079177) (lf 6862972505321892069400) (lf 1062964968163213394) (lf 92919941079177)) (node (lf 1459212463857270853) (lf 9371927887421373104206) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 76974940848136) (lf 14967070879) (lf 14967070879))) (node (node (lf 43432789794827) (lf 3260747) (lf 7231925400095752077334) (lf 43432789794827)) (node (lf 7583703057) (lf 7526983236581629083676) (lf 7583703057) (lf 7583703057)) (node (lf 59929625468997) (lf 945844441829752844) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639378441600868396) (lf 9224173752363426136072) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 963857191877664914) (lf 3375485) (lf 6567788577942053109796) (lf 963857191877664914)) (node (lf 12416639143) (lf 8043600158137004769310) (lf 12416639143) (lf 12416639143)) (node (lf 185823505580115) (lf 1157533965952270358) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712097975) (lf 8707610877302113878028) (lf 16712097975) (lf 16712097975))) (node (node (lf 1302559) (lf 7896044212248988041232) (lf 1098969576329035814) (lf 1302559)) (node (lf 12685107373) (lf 9150666020136072118318) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 882803394304573490) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002892771967038) (lf 7453232281387094294542) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 756688309946753156) (lf 3211559) (lf 11946278962) (lf 756688309946753156)) (node (lf 12483674284) (lf 6863008534118911098904) (lf 12483674284) (lf 12483674284)) (node (lf 4899528711) (lf 9372081032898448162936) (lf 4899528711) (lf 4899528711)) (node (lf 1056857) (lf 639585921259388936) (lf 1056857) (lf 1056857))) (node (node (lf 44531361898505) (lf 3391829) (lf 9002920917566147346454) (lf 44531361898505)) (node (lf 168229171789875) (lf 7379481341585722294300) (lf 168229171789875) (lf 168229171789875)) (node (lf 121509793800333) (lf 801729253887852558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 945830695921139720) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 972878685320454280) (lf 878301993096364056) (lf 8707745998485074772004) (lf 972878685320454280)) (node (lf 3825639449) (lf 9371864810638310735902) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 1157536165243994138) (lf 64327403610181) (lf 64327403610181)) (node (lf 2040053) (lf 891789699415851020) (lf 2040053) (lf 2040053))) (node (node (lf 8191075032088930599054) (lf 6346382606463792283672) (lf 9002920932959310135346) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 9298239976024551850036) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357961242) (lf 891820489163980868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 7748524301755060109326) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483101701) (lf 3293453) (lf 97866601611286) (lf 2483101701)) (node (lf 95119098552453) (lf 7895918115857467949080) (lf 9003074065242245660740) (lf 95119098552453)) (node (lf 466993) (lf 9371873833230728282170) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 1157562556476244038) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 129756465823826) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 7896107267041817853976) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 891801246032773128) (lf 14564270279) (lf 14564270279)) (node (lf 1925315) (lf 7305586267904576503816) (lf 1925315) (lf 1925315))) (node (node (lf 14161436819) (lf 3342701) (lf 747682207921127450) (lf 14161436819)) (node (lf 11363464596172608782372) (lf 8043699236229295472668) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439662223) (lf 11007172644) (lf 122609439662223) (lf 122609439662223)) (node (lf 1990867) (lf 91268860657676) (lf 1990867) (lf 1990867))) (node (node (lf 102814874558611) (lf 981901280086278228) (lf 7231925408891845099558) (lf 102814874558611)) (node (lf 11585104751533025091634) (lf 9372026945722454507560) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12617996333166656897094) (lf 1062939680670842916) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204578791611) (lf 9530359822) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 129752707727386) (lf 1543626759)) (node (lf 12215189671) (lf 8043537104443686584344) (lf 1098987168515080262) (lf 12215189671)) (node (lf 1450145) (lf 9298239989218691383372) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 1157562557281550418) (lf 6376087639) (lf 6376087639))) (node (node (lf 918828892453707908) (lf 3227973) (lf 7453223278585886048278) (lf 918828892453707908)) (node (lf 11745419407) (lf 8043744270026546003992) (lf 11745419407) (lf 11745419407)) (node (lf 129207314800843) (lf 1157507577001721868) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603))) (node (node (lf 10256777044239291965446) (lf 3449251) (lf 9002902905366661087258) (lf 10256777044239291965446)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 15839010924) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 693631315811188748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020867438799962124) (lf 7379409277394614468624) (lf 9002902911963730853926) (lf 10478020867438799962124)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 909818394999078950) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 9002704740385986658318) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 108862791794726) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 7822203197156533583896) (lf 1126015363751723090) (lf 101716168335497)) (node (lf 1459212463857246212) (lf 9298140914424935563348) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587343) (lf 7748263089678137262088) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370723245044522893318) (lf 3391821) (lf 801723204426416150) (lf 81605370723245044522893318)) (node (lf 11879702673) (lf 8043492070646436053020) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939109294114897932) (lf 88520082178060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 882780301137838088) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253401) (lf 3473789) (lf 7748380198661611896868) (lf 1253401)) (node (lf 100617327796375) (lf 7600896314765679738910) (lf 100617327796375) (lf 100617327796375)) (node (lf 133604958691475) (lf 1157554856673509398) (lf 133604958691475) (lf 133604958691475)) (node (lf 17114751191) (lf 7231925394598193938444) (lf 17114751191) (lf 17114751191))) (node (node (lf 52228882915343) (lf 8043681215233716191248) (lf 7748515314347014651954) (lf 52228882915343)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 909824992068845618) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 9224119712466432475150) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294652559497) (lf 3424553) (lf 111063828348996) (lf 900812294652559497)) (node (lf 1417261) (lf 7822239225953552613400) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 1319041) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 84671522357256) (lf 1827037) (lf 1827037))) (node (node (lf 82209907356971112272592904) (lf 3539287) (lf 9002956946363166375958) (lf 82209907356971112272592904)) (node (lf 133602945179827) (lf 8043591149838238384156) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117504253868195217548) (lf 1157533965415399438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 9224434961141814099976) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50029859676187) (lf 981891931351760920) (lf 7748524313849688014884) (lf 50029859676187)) (node (lf 8120639513) (lf 8855419026968287068190) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230532) (lf 88521021702170) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16712114361) (lf 909804097925365772) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 9224317890641246437426) (lf 1318945)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 1157554859760517188) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 9224263827654508593166) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 4630814725) (lf 3244303) (lf 115458787917846) (lf 4630814725)) (node (lf 98967590600869) (lf 9297870665461944008728) (lf 7748542346939895201862) (lf 98967590600869)) (node (lf 1564861) (lf 9298140900131284402234) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 111061479833674) (lf 14832853205) (lf 14832853205))) (node (node (lf 95117487743109) (lf 3506487) (lf 15838593132) (lf 95117487743109)) (node (lf 130304812884109) (lf 9298059816646293913624) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270277) (lf 945844441561317384) (lf 14564270277) (lf 14564270277)) (node (lf 909351) (lf 6051225685288554807304) (lf 909351) (lf 909351))) (node (node (lf 30238650343447) (lf 3441009) (lf 8707664928194223816730) (lf 30238650343447)) (node (lf 134702591025331) (lf 8043744272225569259548) (lf 134702591025331) (lf 134702591025331)) (node (lf 999913480378728590) (lf 17248337958) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16309182643) (lf 111060070252556) (lf 16309182643) (lf 16309182643))) (node (node (lf 120407194820755) (lf 1144052856904466556) (lf 8707664934791293583398) (lf 120407194820755)) (node (lf 12685107355) (lf 9371864818334892130348) (lf 12685107355) (lf 12685107355)) (node (lf 119311441649815) (lf 1098968479837356068) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034555501134010) (lf 6051207674188580175886) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 91270471270436) (lf 4764917767)) (node (lf 31338833174565) (lf 9371702677753190219800) (lf 945866979804856394) (lf 31338833174565)) (node (lf 1614019) (lf 9372081008709192351820) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 134149076582510) (lf 6376054863) (lf 6376054863))) (node (node (lf 25839664226315) (lf 3211591) (lf 7231871356900223533078) (lf 25839664226315)) (node (lf 3288719405) (lf 9372062965723380514840) (lf 3288719405) (lf 3288719405)) (node (lf 1053962173398212802) (lf 1157515273583230988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427))) (node (node (lf 100615985504407) (lf 3162491) (lf 8707809043382299934746) (lf 100615985504407)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 16375881844) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 7453223273088327909388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020239958028) (lf 7379454313390888255504) (lf 9002920926362240368678) (lf 10478164998020239958028)) (node (lf 8389107771) (lf 8855364992568851546158) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1062940782329954342) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 7453223274187839537166) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110510650499205) (lf 3440927) (lf 11140972582) (lf 110510650499205)) (node (lf 12416524453) (lf 9297942723055982067736) (lf 12416524453) (lf 12416524453)) (node (lf 954875284611965122) (lf 9298140915524447191126) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778329) (lf 78074452492296) (lf 778329) (lf 778329))) (node (node (lf 95668115996815) (lf 3408207) (lf 8707745990788493377558) (lf 95668115996815)) (node (lf 16174686381) (lf 9371657643955939688476) (lf 16174686381) (lf 16174686381)) (node (lf 121509793849541) (lf 1125988426924900364) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900154029) (lf 8707754990291166740488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 9224119724561060380708) (lf 84628054252200188107210760)) (node (lf 12819292327) (lf 8855274911780210950174) (lf 12819292327) (lf 12819292327)) (node (lf 8043744303020015894674) (lf 1125988427595989014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654621708470) (lf 9224173754562449391628) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 86441664369572614550798358) (lf 8043708236831480463376) (lf 7453376416366379712562) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 7822338320538517733428) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905947) (lf 1062947379399721010) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 801718806379905038) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1812062219) (lf 3440941) (lf 137452107808836) (lf 1812062219)) (node (lf 11068316686594672459788) (lf 9297978751853001097240) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117661570228418) (lf 725156514947497992) (lf 117661570228418) (lf 117661570228418)) (node (lf 1826977) (lf 107761266884616) (lf 1826977) (lf 1826977))) (node (node (lf 79724190736521) (lf 3318163) (lf 7231862351899992031258) (lf 79724190736521)) (node (lf 133603213598867) (lf 9371765730346996776988) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854109071898083468) (lf 1157536164438687758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 32437673615371) (lf 878294296917508126) (lf 9224263839749136498724) (lf 32437673615371)) (node (lf 16711622839) (lf 9372026940224896368670) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 1157516374705487908) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727731871803) (lf 9224317869750525509644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 7895909108658213191704) (lf 8707755023276515573828) (lf 270353)) (node (lf 12819292335) (lf 8043744286519220420662) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 1126007669787672644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 9002920913168100835342) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 141837671120900) (lf 3547567) (lf 9224317870850037137422) (lf 141837671120900)) (node (lf 1351717) (lf 6641539518842936737816) (lf 909834884250943556) (lf 1351717)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1157540566243360838) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559947) (lf 3162419) (lf 134153707094086) (lf 15944059559947)) (node (lf 15906250925) (lf 8043618169236979400728) (lf 15906250925) (lf 15906250925)) (node (lf 12101460473106039078920) (lf 725162012505718792) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777873) (lf 9127706632) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 738675008666370074) (lf 7674638256168252850312)) (node (lf 1089973376620322962) (lf 7896044218846057807900) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 61028197523471) (lf 1098966829294845966) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177905) (lf 7305550241306580729868) (lf 16175177905) (lf 16175177905))) (node (node (lf 10404368998033204142090) (lf 981891933365026870) (lf 8707809048879858073636) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 9371765736944066543656) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 891802896977936420) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1702428837122097210) (lf 91268994875406) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 90170288537626) (lf 13221601413)) (node (lf 3154452519) (lf 6715371531134182948888) (lf 8707809067571555745862) (lf 3154452519)) (node (lf 1548473) (lf 9298086866831360507980) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1157562556744679498) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3440961) (lf 137455329034356) (lf 95118293049477)) (node (lf 61027123585063) (lf 7822347312344609701912) (lf 61027123585063) (lf 61027123585063)) (node (lf 1486237360290627659) (lf 141296371875848) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174882985) (lf 6567779555349635563528) (lf 16174882985) (lf 16174882985))) (node (node (lf 30238650327047) (lf 3178869) (lf 7748515301152875118618) (lf 30238650327047)) (node (lf 134702859460773) (lf 9372026939125384740892) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 13288874054) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 137448349712396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 7895891089861657165840) (lf 7748515307749944885286) (lf 981886983952629915)) (node (lf 12819325083) (lf 9372026947921477763116) (lf 12819325083) (lf 12819325083)) (node (lf 14967038151) (lf 1157522971909570598) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 6051225688587089690638) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271621) (lf 3277083) (lf 115459727441956) (lf 13745036271621)) (node (lf 10920724719606218129416) (lf 7895981166252251250712) (lf 1098989367538335818) (lf 10920724719606218129416)) (node (lf 46734412161093) (lf 8855419053356566134862) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 1126034058066739316) (lf 14967070935) (lf 14967070935))) (node (node (lf 43432789811215) (lf 3162443) (lf 747680008897871894) (lf 43432789811215)) (node (lf 7583703085) (lf 6641539521041959993372) (lf 7583703085) (lf 7583703085)) (node (lf 42336231399437) (lf 1157532865769537548) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 7453286321284087955464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 3277179) (lf 1098962979259269146) (lf 118209782145171)) (node (lf 101717107957911) (lf 8043591150937750011934) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033618231379) (lf 747686058896179222) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 7305658327697637818380) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990895282853224602) (lf 7896026197850478526480) (lf 9224317884044176670758) (lf 990895282853224602)) (node (lf 8389107757) (lf 9150566940944269787182) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 1157559255793827878) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663423) (lf 9224110705267177717774) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 110511187435657) (lf 3309861) (lf 111062620389426) (lf 110511187435657)) (node (lf 15772016813) (lf 7896017195049270280216) (lf 15772016813) (lf 15772016813)) (node (lf 1630279) (lf 9372063002007264231514) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 7305550239107557474312) (lf 761937) (lf 761937))) (node (node (lf 9346855575561) (lf 3277139) (lf 891795196973989910) (lf 9346855575561)) (node (lf 32439284441139) (lf 7895981168451274506268) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871693) (lf 725164211931660302) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 909801898902110216) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 972865490711134344) (lf 878288798956634136) (lf 8707664933691781955620) (lf 972865490711134344)) (node (lf 3825655861) (lf 8043681222930297585694) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 882794047985975322) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070710125068344) (lf 9224254819355742208012) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122608365592731) (lf 9372080975723843518480) (lf 7748542335944778924082) (lf 122608365592731)) (node (lf 4228341791) (lf 9150566944242804670516) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 1157559256599134258) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 882783599672721422) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 13020315780) (lf 3358987) (lf 84672461881366) (lf 13020315780)) (node (lf 1315079681179164676) (lf 7526983234382605828120) (lf 9002956971651933814852) (lf 1315079681179164676)) (node (lf 499769) (lf 7896134307331279798330) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 1098987171535028294) (lf 6241869853) (lf 6241869853))) (node (node (lf 42333143965709) (lf 3309875) (lf 13556891722) (lf 42333143965709)) (node (lf 12684992653) (lf 7527172385566955733016) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 747686057956655112) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 6051207670890045292552) (lf 1712289) (lf 1712289))) (node (node (lf 14161207443) (lf 3178861) (lf 7453232287984164061210) (lf 14161207443)) (node (lf 33538661834789) (lf 9297996768450533867548) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858267791) (lf 10805788698) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 82472767504396) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421711769747) (lf 981897981551394894) (lf 9224434976534976888868) (lf 87421711769747)) (node (lf 67624059232283) (lf 9150485872852442087464) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587159) (lf 945846092506480676) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067229371) (lf 111060204470286) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1543577607) (lf 3227927) (lf 108861986488346) (lf 1543577607)) (node (lf 100617059377319) (lf 7600815246673852039192) (lf 1062958371093446726) (lf 100617059377319)) (node (lf 1515697) (lf 8855419052257054507084) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 141301337931858) (lf 16980353181) (lf 16980353181))) (node (node (lf 918820095555379332) (lf 3547567) (lf 693636813369327638) (lf 918820095555379332)) (node (lf 11879702671) (lf 9298086838244058185752) (lf 11879702671) (lf 11879702671)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 16107765928) (lf 7748371176069194350600) (lf 16107765928) (lf 16107765928))) (node (node (lf 10256632915856673923078) (lf 3375481) (lf 7453376403172240179226) (lf 10256632915856673923078)) (node (lf 1098979476296319140) (lf 6641584558137745408030) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7583965201) (lf 13557047370) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 6125012663782550487052) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 33537051025421) (lf 8043483056850111528976) (lf 7748524314949199642662) (lf 33537051025421)) (node (lf 138001260109979) (lf 8855256906177794457646) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401685) (lf 891803996489564198) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 7453178238191565750286) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 137449960325156) (lf 40133852274697)) (node (lf 11342766245) (lf 7379481339386699038744) (lf 9003074072938827055186) (lf 11342766245)) (node (lf 11953868503918762827780) (lf 9372026966613175435342) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038159) (lf 6124949611188743929864) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3293515) (lf 7453286328980669349910) (lf 43433863667727)) (node (lf 91882494582086001678942224) (lf 7600770212876601507868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 59928551661581) (lf 1157540562351046668) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 7453367386077380771848) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 963870386017198226) (lf 3391869) (lf 7231871364596804927524) (lf 963870386017198226)) (node (lf 105015642841255) (lf 9371765731446508404766) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 1157536164975558678) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114800343) (lf 747674511339733004) (lf 17114800343) (lf 17114800343))) (node (node (lf 17044242358287) (lf 8043618164838932889616) (lf 1125991174495911974) (lf 17044242358287)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1157532868319674418) (lf 16711885001) (lf 16711885001)) (node (lf 17114816735) (lf 7748380186566983991310) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 900803498022609028) (lf 3260711) (lf 134152364916786) (lf 900803498022609028)) (node (lf 15704899756) (lf 7379517368183718068248) (lf 15704899756) (lf 15704899756)) (node (lf 5839118407) (lf 141296371245064) (lf 5839118407) (lf 5839118407)) (node (lf 729121) (lf 9002650693891923230728) (lf 729121) (lf 729121))) (node (node (lf 26939175837705) (lf 3424597) (lf 9224281846451064619030) (lf 26939175837705)) (node (lf 168229171806259) (lf 8043564128240474112028) (lf 168229171806259) (lf 168229171806259)) (node (lf 130305886822541) (lf 882794047180668942) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 9002956938666584981512) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1269787) (lf 900827138058944536) (lf 882795694300626980) (lf 1269787)) (node (lf 8120639541) (lf 8043708244528061857822) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731908) (lf 945844442769276954) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2040025) (lf 9002902897670079692812) (lf 2040025) (lf 2040025))) (node (node (lf 8191210140627843104918) (lf 6420169582758764707864) (lf 9224281861844227407922) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 1157536168062566468) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 8707754993589701623822) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 4630585349) (lf 3326221) (lf 107762206408726) (lf 4630585349)) (node (lf 99517145063557) (lf 8043492068447412797464) (lf 9224434994127162933316) (lf 99517145063557)) (node (lf 1056825) (lf 8043735281518988918842) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 945866983227408458) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 14093762642) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8043681219631762702360) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 909801896485855240) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 7748308125674411048968) (lf 1990851) (lf 1990851))) (node (node (lf 945853788618670227) (lf 3285391) (lf 9224119719063502241818) (lf 945853788618670227)) (node (lf 11363716799950966136882) (lf 9371864809538799108124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999913480378728646) (lf 11006910500) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1990835) (lf 97865930522636) (lf 1990835) (lf 1990835))) (node (node (lf 120407060603027) (lf 1080983770423492698) (lf 7305712385186817523750) (lf 120407060603027)) (node (lf 94905178124558541550665754) (lf 9371765739143089799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12617996333166656798742) (lf 1157554857613033508) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 140204578660539) (lf 134149948997646) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 10335666202) (lf 2617368583)) (node (lf 12215238823) (lf 8855193843688383250456) (lf 1126008766681956422) (lf 12215238823)) (node (lf 2105521) (lf 9372026965513663807564) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 141303082762348) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980976582788) (lf 3260741) (lf 7748371183765775745046) (lf 7527046286980976582788)) (node (lf 12819226767) (lf 9150548914451132366872) (lf 12819226767) (lf 12819226767)) (node (lf 981897982156300482) (lf 725164211797442572) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726091) (lf 7305658325498614562824) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301523) (lf 3473785) (lf 9224263834251578359834) (lf 87421443301523)) (node (lf 31339772796951) (lf 7895963155152276619294) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 17248911468) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 6125057699778824273932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164982626875817996) (lf 7526983229984559317008) (lf 9224263840848648126502) (lf 10478164982626875817996)) (node (lf 4094124085) (lf 9371864819434403758126) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1157536166049300518) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 9224065669270903930894) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 111061815083046) (lf 79791760605864921497911300)) (node (lf 12416524455) (lf 7895990173451506008088) (lf 9224471044914414518380) (lf 12416524455)) (node (lf 117111747322053) (lf 9298239993616737894484) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 630578722004631560) (lf 14966972575) (lf 14966972575))) (node (node (lf 113810124972175) (lf 3457357) (lf 9224173760060007530518) (lf 113810124972175)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082885) (lf 141296640311308) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 9002893888271801679880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301641) (lf 3506557) (lf 8707610890496253411364) (lf 31337759301641)) (node (lf 12282388647) (lf 7822257243650597011486) (lf 12282388647) (lf 12282388647)) (node (lf 133605361377491) (lf 141297311399958) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309215415) (lf 7453286323483111211020) (lf 16309215415) (lf 16309215415))) (node (node (lf 52231030431771) (lf 9298059812248247402512) (lf 8707746006181656166450) (lf 52231030431771)) (node (lf 16980091061) (lf 7822239241346715402292) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 1157536166854606898) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 7305712371992677990414) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1006739467) (lf 3457321) (lf 115461874925636) (lf 1006739467)) (node (lf 59926672416805) (lf 7896026202248525037592) (lf 59926672416805) (lf 59926672416805)) (node (lf 963883583378350274) (lf 111061479989322) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827033) (lf 90169080578056) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3178841) (lf 9224317875248083648534) (lf 82209907429036952849072140)) (node (lf 133602810945683) (lf 6863008536317934354460) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707800064226900869260) (lf 909805195020738574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 1098953083654619144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437539397643) (lf 878288799225069596) (lf 8707755005684329529380) (lf 32437539397643)) (node (lf 12416639157) (lf 9150566932148176764958) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 1098966830100152346) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 8707809035685718540300) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 7379400274593406222360) (lf 1062947375977168946) (lf 270367)) (node (lf 12819325103) (lf 9371864823832450269238) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 141300398407748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 7748542316153569624078) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 9463472261) (lf 3375377) (lf 129752439291926) (lf 9463472261)) (node (lf 94569275629700) (lf 9371657641756916432920) (lf 8707773038774536716358) (lf 94569275629700)) (node (lf 1564857) (lf 9371927876426256826426) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 141300801060938) (lf 14832853197) (lf 14832853197))) (node (node (lf 112709673787525) (lf 3359035) (lf 134156257230956) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 9371846792941266337816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490495625) (lf 1157540562082611208) (lf 13490495625) (lf 13490495625)) (node (lf 581671) (lf 7305604282303086018568) (lf 581671) (lf 581671))) (node (node (lf 47830836387863) (lf 3457393) (lf 801725403449671706) (lf 47830836387863)) (node (lf 103915996995749) (lf 8855419025868775440412) (lf 103915996995749) (lf 103915996995749)) (node (lf 999913480378695822) (lf 11946696754) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 115458116829196) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 5829855753602429288464) (lf 801732000519438374) (lf 120409073901723)) (node (lf 16845873339) (lf 8043735273822407524396) (lf 16845873339) (lf 16845873339)) (node (lf 14967038163) (lf 1157559255659610148) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501002938) (lf 6124994650483552600078) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 97867541135396) (lf 4765048839)) (node (lf 22542605918217) (lf 6420241640352802766872) (lf 9002956974950468698186) (lf 22542605918217)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 141303619682414) (lf 8523604055) (lf 8523604055))) (node (node (lf 43431850270731) (lf 3342663) (lf 7305658333195195957270) (lf 43431850270731)) (node (lf 3288719377) (lf 9372080980121890029592) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 747686058225090572) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 747672312316477448) (lf 1925323) (lf 1925323))) (node (node (lf 118208171548823) (lf 3187075) (lf 945840591525789722) (lf 118208171548823)) (node (lf 34638307581975) (lf 8043555122140730982430) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948553) (lf 17248977012) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863572) (lf 7748371178268217606156) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914386186381) (lf 7379481334988652527632) (lf 9224281855247157641254) (lf 103914386186381)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 103972048106303450790821912) (lf 1157554857747251238) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9445872513899808129212) (lf 7748371179367729233934) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 92919001325701) (lf 3522847) (lf 134151559610406) (lf 92919001325701)) (node (lf 11342749833) (lf 9371729699350954491928) (lf 11342749833) (lf 11342749833)) (node (lf 7822338331541218279556) (lf 9372026971011221946454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778321) (lf 5534662808028219293704) (lf 778321) (lf 778321))) (node (node (lf 113260302041231) (lf 3457359) (lf 882787997719232534) (lf 113260302041231)) (node (lf 11879653521) (lf 6862945485923151052828) (lf 11879653521) (lf 11879653521)) (node (lf 130305886871749) (lf 1157562552583929868) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 891787500392595464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028833030774792) (lf 3441023) (lf 7231925407792333471780) (lf 10330573028833030774792)) (node (lf 12819292311) (lf 9150422816960100646942) (lf 12819292311) (lf 12819292311)) (node (lf 8929188018558074372242) (lf 1157562553255018518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136355683942582) (lf 7305793435686459179020) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 86441664369572614550798350) (lf 9150566924451595370512) (lf 7748524321546269409330) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 9371864822732938641460) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909840411) (lf 1157554858552557618) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105599) (lf 9002812826777043746830) (lf 2105599) (lf 2105599)))) (node (node (node (lf 5033287691) (lf 3457325) (lf 111063962566726) (lf 5033287691)) (node (lf 11068532865974057410572) (lf 9371765728147973521432) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 108860778528776) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015053) (lf 3375457) (lf 7305649328194964455450) (lf 97316511015053)) (node (lf 837769598330101906) (lf 7379535384781250838556) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1695823) (lf 945844441963970574) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 5682236762817187397644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50029859659787) (lf 878304192522305566) (lf 7748542328248197529636) (lf 50029859659787)) (node (lf 12416622761) (lf 9372080983420424912926) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 801730902282879012) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243499579) (lf 1062926485256241164) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 8043483061248158040088) (lf 891820485741428804) (lf 1319071)) (node (lf 12819292319) (lf 9298140897932261146678) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 1157562556342026308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 9224281842053018107918) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p39778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c3f4882b127a04c42c6869d0d3e142c2f285e908f9142e31b850b11b6237446f88090ffe200c47f88fb12c219cc3e6858f0f0617aa252c5950792104c31e8015002607f40758049008e073c43786690cc21294369447d815a0a2c36892d1001a045423e91748da30eb48c94661802a004c0fe80eb0092011c437866901da005c34e89448b2b18f43078015002607f40758049008e073c4378669067e0ce40d692cd045606f4404884f10a6236c47987ff1006229446b92db0fba19b43308047039e039400b80150022000c00086d101aa206440e87e90fe2243c41781310d3e1b342ca85e510811b463ee866d0cc2011c0e780ed01ca005c0098015002225046bf87e9121e1b44056828b052636526bfc001105604c434e869f0b2a17942854941894a134231ec015002607f40758049008e073c4378669035a03b407280170022000c000863d01aa206440d87e90fda243c42188c9031a12b41dd869d1afd210605680af05160a4c8b684e1230118f627f8015002607f40758049008e073c4378669035a039400b80110006000431e83bb0792063442088430fd21fb4487882d0262163434f92c7015a0a2c149917725ae11de21f84768c7b005400981fd01d6012402381cf10de19a419f8339036603b400b800300024b341158809113e236c4ad92c91282063442188470fda1fd441688cd026218f434e869f0a1612ac30c84d5037a235c49088529283004c0fe80eb0092011c437822b1012256c46d889f06720cfc96682e5035a03b407283950d3a21bc19f80110006000496f87811282251c3f687f5105a2334098863d0d3e142c05784bf09554b7e3eb86430f994b26437833f0672000c96f818d10821fa4487869d25921b3296fc86f067e0b941ca869d10de0cfc19c800125921b3448787e9105624f409887810c7a4b763eb87cc84572134451822aa59b1f6430d841b037a2294965c951109d4b263ee8703231b106c48f8921115119a61e2827d10f621fc3ff8803114a214c115c66925b506ce0d681cf008e03ac07681fd01ca005c00980150022000c00092dd03660aa4064822b067a04bc415882d0fd21fb4487888911920bbc1c6817b095a35fe6bf80ad05160a4c8c64d7fa59a1f643ee86cc845706b402381fd01ca08ac1e48011002a005c07292c91afe000c05784bf09524b2c46352d58006063442387f5119a12b26bfc0ad015e0a2c8af84e122c508ae0088015002e06b49648d7f0026000c000822b025e20ac41687e90fda243c46492cd23c3478425452cd928a186c0de884f10a61ffc401891b11ae1c0c26886ce928b1b4c366861909a21c0c46a88d392a2246a465c8e508df24b44a241b3839e4b740d680470092039400a8011000621bc19e8d7f11960eec1e481b308de063446992c9815a0a2c149916691a700440728049008e21bc19e80ed0006000434e869f11a6035440c87e9121e4b1e36991e1897e02ba469c01700260054008800109fe18dc8f0858d026220ac3f4890f0da61294268850b25aa234a8f0c0ad0516457c8b0843d091a11da237c049008e21bc19e80e5002a004400180011082210c3f487ed121e206c41680d5026213fc237858d015a02bc8f084bf0da535fe6bf91e9851602b2465c049008e073c437833d25ba06b407580ed03fa039400b8013002a0044001800125b6228c45288a910121ffc40188f3109e247c0de865b0cca183c30a86190c361a7c96392cd23d212ac46488cb0fda1fc441688e5259204c2963c001258e1b4c098890f127e20aa8f4d1e901594b760d680e5002209d405652db86720cfc20d52d98e2e1a6296bc48d22d94b564ae88daa3c34784969c43f08f947868f0829b22c123a6474872d0ff224a2968c717060d4b3e49f890ea59b02bc27084e723ad47a68f4829b22c54b2e3f4890f0da54b262a68594a58f1a7434f87030b2a1b2c2a6890f127e2382962c893112a1ffc40088a510a2106c334c669037921be000822d025e21bc418c91710614b0e341867b087210940ce85ff021e07ba5eac7e50fc21f7c5ea8bd10d862eda960c6830cf6045408885fea57f1a34341800f00464af600f84fca57710dc2168029004e0a7a95cc68d087210dc0528104a56f4a0425647ef8fde001a439d27f10891fde00387f90fed1ff63fe8872a56b073c0c680d510864ace4a1881aa563008c00752af925a232a93ac7e10fbe1af493a87130f3521a63fe8868a4eb1a0c33d92750bfa4ab622092ab8d7a4aa63898698a52b1f943f09294a54f110401384e108c94a9693888e0a5331f943f09298a4c7001c9318210a5471c8c39092a185da4a7e947854ca53b23f4474529b922e239a94cc28d0dd14a5e24686aaa52b137c37352938d3a38ba948c54f05de4a3e47488fd111d49d638c9274a51b009c007528b910e218649f8860a5131f8c3f08433085a4a1e1948740a50b0c4c1764811927e2042446c91711194a0e2559281800e232c93fc92d0fdd49f600e820ca4f71f8c3f083230e8149e69398450919f23f44675277898a12aa93ac69d0d3e49bc7065273918e49c649f88b0a4df1f8c3ef85a10eb549b607e80e0a4d7115c2795269821a003a933c20f24cb001c931c861127e1f9a930c6ab0d5a127c13148bd928622f292fc75b06b216aa92ec6c70d92318a92dc69f0d3a3832436c94310d9) (ReplayFast.packedGroup 6 0x24d443e4cbd87aa0b6465e821301561194977530380820054009801703fa03b40758049008e012c0b781cf036624f40f58a0d140227a40088a0726064c441da83d907ba280c50e930b141e4c4c509872704464c3c826531388ae088c82053118402071c21d862d0c5e0b645078a1d14060f0c985530f8d521d1a986c5ad0b9e172450d8a1306de1c943098894a617185c36484d58502135444088d992122362984c41b25ba4c1e451930592ba256a981c015000600043ea87df0fc21f8c50f8a1d14360f0c391836f0632224c3ff88a508360fa41f78185025e210c980c94310594bfe3ea87df0fc21f8c50f8a1d14360fc497ec3c306de2cbe3918b2e83d70104023816f036624f408c80b903fe07ac0f68403083a19d432b81c720914be652780c915214bde11b8262965b462c2f29184862b0edc1b382e708362cb418a52f392a2224a970ca5f01922ac2962ca4b019229ca8b6ca4901922992824c9ef019227ea597c31908362cb64498951114922563ed87f58aea23b439ec7ff12621d9a0d9c1cf02de0464023804901d607f405c8013002a1fd43bb81b306ca107c21391810e7a28041bf8379140e28241e092db17220ecc1728315112a4b1440083eb10fa281413e8b2b84ca280a39ec427083e0d941c0838506f64b845998b31165e0ecc1e082e5062a2254962880107d621f4596827d04ca2caa0d9c1b3039e0464023804900260054020916d127a280439e92f29b47153468bc18d11ca211649688448e7b0104023811922da073c0258011002a004c00b81fd00921fd449e8a0d140206cc075904907c2107421092f91b46098c68b833306521aa438f834f143628241b592f7067e284c39e8a1c9b4703940fe81cf023245b449e8a01141a06b410980b71406368c1e28a130c2a06f497dc853100621fc13e52f9802a004c0fe80eb008e0124500804b141a109420e83e10eee281c1e086a914360dbc19f92c50632287438f87250f7a189c50952f78b6a18542ba88ed11de1ffc400893110a21dac20781bca5eb0dbc96650498082011c8b681ad20914bbe6c28d8308754126023804914021ddc0728017002a00448f4904120920a3c05650499a2a346421d82d905c202dc5018a1909da13bc82487bf25dd1fd60d981cf02de04640258047009202e4009801500821fd497a841f23024bdc5008f1304963c5297bc43102324b9a97ac7f50366073c08c80470092004c00a804122da4b1c50092f39e264bc61278f14a5df1b1450e52ed8d4e2862368c6d11059059608c8164a5d71aa450d52e98d6a1baa6d0c2231e2532f616c83d3042625f665e8cbb087524f608c92c68feb06b40e7816f0232012c023804901d607f407280b90026005402080110fea25f405680af1b420d9420f8427086646049748a0106fe0de45038a0907824b6c5c88265052628141f5833f258a287418c871f12794b6e1e092daa5d310c4973c3851afd368607281ad015a45b46d08421084605945008a0d0516098c15986a711ba08dc50c840107ea287c13986f70d7a464a6d1c457049e414a6d0c00d02de0a14147828b1b421af434c8719022d36866d08da308754b96101881b0d1210ea8f0c1bd0632214449a889492fb06b40e7816f0232011c02480e5017200540208011015a0a2c8f0841f230225f44b392ab209d25f61c2897d001d47868b692c712ce003a8b6c16f017207fc0f5816f22da05ec8f052e384260f4c19552e187760d941c0838506f62cbc59892db85ce0f8c9628314a5af0f4c964c2d908754b1e1018164a3c3108c05c81ed080619dc3268657103629640648aaaa30307fc0f551758d6a1a628b6c423017207b41fc84030cee195c40d8d95950603245264d7f966a34762e8816697232ccc1c28a0a928b215420d88051155250668d8d1d087524f631587c0921f28ec4158b9091f707fc1018a0091e712c434c48df887e003a46ecb41105628123fac1ad039e039400b8015002202b4057828b097e413c82084a509c20a84822904b0a0a1fd246dc697001d210638d86989057080c2e8816a9037080c0b54819887a003a3fac0030002035425487cd90361b464a188c88cd3004400746618a9a18f625585eba55e2392285c6bd0d3106ce0d9801308fb1a7479143958d7e1a6219fc3c925990ce6496881c854b0a84252422b88821afc25e41b3808e073c0d680eb03fa03940d9833f05420aa415280c908fa142c1ca80130006000496a84ad0776232446687ed0fea20b44a38131025e0ce411592cd10121e044ad87d70c7e1f321cac2e5008e07f40018395095916562c8858f0ce50e5600980030002232446687ed0fea20b442383948a1717942f480e5002a0044056828b0a1612948c58443001d129635e84a4872b063409783bb072a08ac4ae889e8a170454823447d835a005c00a8011015a02bc145847d230512961d6827288fb13848b7433f8b2a0f242098015002607f40758049008e073c4378669035a03b407280170022000c000833f01aa206440d87e90fda243c464869d23c206b44a28840867f18f40e781b3035a039400b8015002213fc19f88410a0a140c2f285e90092011c437833501ca005400880ad08fa0a2c14991770b42461a19fc63d09fe16541e484130c1e05ec0248047039e21bc19f8335036606b407681fd01ca00540088001094a)) (q (ReplayFast.packedGroup 6 0x1dfc31c845f0f961a442d68d9515360dac96887c912b62024451892f08361d9c1dc871f25c629026cac5cb0b8a2a4c4168a948f9718e43eb853515321bdc3e58abd92b6202448c870288bf18a431681c108be3c624f9c53311be147a0f3c39713e210740ff89f30cea079c0e349f3808e210c4f8840307fe101c02592f9072e07fc08c80b9002207b40c786a911b7236c3ae489f842602c21cbc9f1080e100c1ff83f9084a0f8442181ff0366012c023804901d607f400989f3145627ac51e8a29144e288c3eb83bb019206d4517884d109e195c29988090ffe227c452841b06d60cdc51c83970b9e1dfc3bd8691146a188451d49f393e2101c1ff83f9084a10741f0884303fe06cc08c804b008e03ac0fe80b900262af49818d950cae27cc0f64d95880e100c1ff83f907c23652981c9f7153e2a0453787d7077606d4426884f10121ffc44f88a508360dac19b8a9b072e1ddc3bf877b152e2a7439c86210f7927ce4f985c30b9e1d824f9c53301ca005c00980110d2227cc088832d0d524b16385875c9b2b07f496292f925c2365482487d7077606d442787ff114a106c1b592fb8d522ab40648a5a957b27c4203840307fe0fe4212884303fe0464025804701d607f407280b9002e004c00a8011157a4bd432b8533259207b42e184750b561a4408989f2a5eb4c6c54f52db89161462966c441095e02bc2328f1893e706a430f80af13e52af60fe92c51b2a41248b68a8b86ce4b6a4f8c84303fe04640258047009203ac07681fd01ca02e400b8015002246040f986750cf6193432986570cb227c40c7819115160f5421d8abd145628f451a8a33145e1f5c41680c91462288c16882d7039628dc05886f508ae41ea55ec3d508760b4c55e92f8a5931aa43b04a8b951625a40074a8d8e2e0c12545ca8b03fa2af497c9311151a4c6255ec6a911b61d6a546c8db060927ce40c8f1893e3046405c81ff03e61964329864d0cf619d431988430366011c02480ed03fa005c00989f113e627ac51e8a3514661f5c307882d036e28c4426884f10121ffc47c89010ce616542d885ed14721ddc3bf87790e7628a451d83cb0f792a2e3eb8a690d522a7a4f9c011002a004c0758047023206cc42189f1151602e48c081ff03e619ec32b864d0cf219dc33a801725ae07f44f992d70876039405681a9001a044c78c8f13064e1614232827104561ae427c4a8b817207fc0f986570cf607f41e5843b05b227ce169904913e62a261e292fb036929ae389875a93e728fc0648a4493e3046405c81ff03e61964329864d0c66210c0d9804b008e012407580ed03fa005c009801500224c7453489f1144a27ac51c8a3514660f0499249f1808e210c08c80b903fe07cc32c8011002a004c00b80ed01d6012402581b3263a29a4329864d0cf618cc8c081fd01ca4c0c990811113e627c2534c7d70fb62af24f9c119017207fc0f986590ca64c643ad869304e527c66d092c9076a27c41ed8a69062a29fc53d89f314fa0fa497a4a6993ea2a245368a8d15160dbc1f792cc93e329a44f88a6714d64c9630781b50b6224f2991c80712154c8600880150026039405c8119230207fc0f9867b260619340d4531d823202e40ff81f30cb2194c326867b0cea18cc0fe931d144a27ac51e8a3514660f040da87d70c1e2134427882d10121ffc51888f9120216542f687770efe1de45148a3b07a24c7e39b87bca63b02e40ff81f30cb2195c326867b230207f407293030352044435492f9153e4c6498dc7d726214c661178362a62329bc531831515014c0e0ff8da105b20f3421d4da1815a3682421c1ff023202e40208843083e07cc33b8166a5cf20044994945836e24f6339884f12a22402421c1ff02c920b630492e68fdb25140da427d883609f445281eb92a221ea0d9c1190096011c02480eb01da07f405c8017002a000c000816f039e06cc0f5841f084e10c48c0893d13d228041bf8379070e281c5048a1b0fb60c540c288430fda20b409881c70c0f181c3118629142e284c973c6352631255622b80b0862b0f8c18a493d8862046402092e688271f6c18c873d112507ae0d981cf02de012c023804901d603b400b8013002a0104008893d03d627a44b38a01141a0804981841d0826071c314862d0c5e284c5078a1d25da084c50183c712a94bb6232904092ab13549764573840218b405581c888274c0c20e81cf008e0104009801703fa03b4075816f036624f40f589e90402281c0e386070c4618a4316862f142e284c5078a1d08261f6439393110efa1ebc4a989551002200c47788d70ae6179426853198b5e151c339856f262f240498ac95111d94c461f080030002282c0c283f507f6210c5048a1f0fda0d9c3eb882d083604c445585af0c7e241e40289070ce54b561fb93111415104e308930307c207ac0208013002e07f407680470096073c0d9893d0232000c0008413076e282c0c283fb07ee210c50f88dd0fda032441681310b5e18fc33988ff120220243ff895b11aa1f2426885e925a94c461f083fd080a282450f930f8fae0c52981c1cf008e010400a8013002e03b4075804902de06cc49e81eb13d20804500896700224c0c1ea81c70c5218b43178cbd141e287450192ef878e4c2a26ac6110d8e135243ec7e10fc61f9450e8a1b1432184c1e387210b6a1b142ba828111de) (q (ReplayFast.packedGroup 6 0x12407581fd00260e5c1b283eb0fda28ac59a8ae107020e240ec8b8110562e3a3f6c36506fe0e141c38a63141a27dc4378a9a87d70e5c1b281930366011c02480eb03fa004c02083eb128a28044f580c503b2288c4f787ed07760f145148265144127be3ed87dd14721a8c51b49458862165608c8d1c87d70e5c219843106ca064c0d9804701d607f405c801700260054008837f06f20e141c3859507d627bc78c8f13044609944a249ef870a0de41bf8433086207f407280b9015a47a41329041128b069c98f80c725ea27ea1f5c1fd1086251406283eb13d2281c4158a1a928b28144f78a4914b621be0ec882b87821f6c3f643a38192031c5024397832606cc08c804b008e012407681fd002601041cb83a314562cd4570881b03b616b42e685d317162e3c30a87db12890e8e1cb819303660464023804901d607f407280b9002e004c00a8041002220ac50089eb018a07640ed80c7144628bc1d1886f19663c647898cb10442087c97a83d305a2069c4adc3f7087521be00880150026005c0208119105628044f58a2f074614cc057886f144a256c211842507ee0ff40d38a270c92187c09586910b8628ca4adc011015a0f4c168801525f521be4f58013002a21bc1fb83fd14522a2c513486f802202b416880af260628ba1d1cd0f204e344c8168d110442087c97a82d107a628d421d860f080a0fdc0db8a3d145221343bf880912b61f221cbc19303660464025804701d607f40728013002a0e5c4f8886f141a27dc06281d9149e0e8c6598f13196227cc20e8a4a93e70b4c544843b051229021d1c96f002a0044056800f022227cc1d1904893e727dc00980152642099498c8a6315022a2c537486f93e20e5c0c9804701ca02e400b8013002227cc9788423084a0e8c78c886f25ea069c1fb92f890df27cc00880e5032627c497883a3072e0464025804700824b1c1fb81a3002600547898041008e012c08c8193258e0ff41508049022221bc78b43a3883a02b4109832907464ca608881a2a64b192434852f193e60e5c0c981190096011c0728013002a01040089325264202b46598cb1258e4bc4169843aa5e30104023804b0232064c1cb9325258e0a844f98015002600440729321015a3c4c024831f1e2e4c64437c86f25e14c9e2e48584a58f4b1c529532185b24c82992c9f313e2064c07280b9002e004c00a8011264a0b64056825b1e254c9699080ad19663c64658843b0796069c97ac43d0a66192497a88f90d2212bc2e48464a643084c1e992daa63b191c3484cc5998a331c21d52e18cf619f421d4da188ae189427a49f393e20e5c0c9804701d607f407280b9002e004c00a801113e6003498e8da1084610941fb83fd034e4c7c06389fb0a66192496680af1e32119497a92e0a59b192429993069b434c7400880150026005c072839713e227cc6d082d9022200340c98119008e03ac0fe80b926324c846598f19196210ec1e681a7263e4bd406389fb0a664b32990c011008e03ac0fe80e50172004c00a80af0a7209940d3931f018e4c6c4fdc9fb14ca2a0c5458a72a63f27a45048a0b1516281a98ec01100820054009801701ca0e5c4f889f31b4200340c981190096011c05c92c714a614cc98f8423084a4c7478c92f926414b3632492cca63b02e40728119032627c400883970082011c02592c714a614cc057931d01ca27cc00880b90232064c4f88397001a010400a80131b42011c02592c714a60e9c98fc53305b2005c0098011263e32cc78c8cb108760f34990c1a70c924bd4966d2cd11f14c7e29982d9002202bc981d303263b069c98dc649260f12bc28e5303802a00441e692fba3d24b6a963c0c9018e23724f9c011072e27c40c981b3008e03ac00b8013258e27cc1fb81a2a5f30e8c1fa8f1710860cf411b8f1493e7109421180e5017206940d183fb13e614cc46f86490a3217bc966d2cd25c3172434849f393e61f5c97052c7802227c40c98013002a4b1a97ac61d0c3e1192963c0e5034636841e682d925b64b1c6598cb108754b6e68c8d1508754b1e07291e8a2db14e446f8649095e1462824c40507ee0ff497a4a53942203145294d95914a106a525c40507ee0ff498192f490df0cf443780c714e528ee0958a7293e70f840fe904922da0f040da884f0ffe229420d836f25f527c60d98013002a00442ca48f98a664b6c348484394120314525459581ca409c8f48f10872f046402092c683cf10f42314193836604640258047009203ac07681fd0172005c0098015008200440ff884303260d9420f918103e618cc32686530cb2079c0c8818f072e28f451a8a290fae0fa43bf859506ee28941db87cb8f9217b6983841a8b2b28f43eb8a27062a28941c18760872f07f41bf837925ea003c33c8677087a10fc25041e7823202e40ff841f03e61964329864d0cea18cc219842703fa079c4f58a3d146a28cc3eb860f105a06dc518884d109e20243ff88f9120219cc2ca85b10bda28e43bb8779263e28ea0f3c119017207fc20f81f30cb2194c1bc83870ec1064e42181ff0232011c02480b9002227c42018397032625a451180c9145e195c0f6818f001d064e1cb89f1080e100c1ff83f9084a0f8442181ff0232012c02380eb01da07f405c80170026005400881e70cae07b40c7819313e625bc54f8a81149e29bc97a8a970fae) (ReplayFast.packedGroup 6 0x14cc4f783b514620fac2d686770b86173c5198a39105a0dbc3928a35112a18449838a2c87d728c42998969128a0fac51a882d14650ed651585c907690fae29982010c9e11d434883eb09410ed651585330402046431486910c9e28cc0958a2707fa0ed421d82d10c52080498980b103950ed651583b507b20f74510890f26164c4c51643e1872e08040c981b30096011c07580ed03fa039405c801700260054020801102ca0f844b78a0d018a07640ed80c7149e2a4416985ed07aa135421d845f080a0fdc1fe85ad0cfe2a7c5408a6f02562a542e08a9313e2256c54b44d58fca2a643f08a9d084a32cc6929321148202c436284ef1a6d117e1ea82d312de080421d840507ee0ff454f8a8114de04ac54a864f08be2a6c3198a930b6a27c454b84d5128918ce1ea82010c521a440e585310162084c230904088bf2a04100896f0c662a4c321845f0d22135629a853115322a3c26a8a4104264bb226ac3b909a9190e231902c8c670f5410086290e76071c196811125a117b6169820114c641242f6843b0faa1f843f18a9d25fa2a6a2f6d04905a60f3c1ee8a9d0fb218cc98843e18022010400a8013002e03b407580470096064c1cb8165040204642f683d507c2190c33f86890b86173c2e4882b05a610ec20283fd0ec120ae06281fd12d6295c52d8a550fb620b44ad8a588c87031c0ed81d903fa039405c864311b61f543f087e312aa20ac3038aad155e2a9c43ec5b510f920ae4158a118fc629224f9ca7502562aca4aac42519663494990895491b70b4c1ea8201087610141fb83fd0d5229a44f9860715622a0c5398aad06d6236c55385b513e22aac31186470d2214e4550861113f719cc46e890293e70f5410082d3087610141fb83fd0d5229a44fd8533128a27cc5028ab715722a145598ab50b6a27c2502c12b14ea20b453c49f387aa080431481c7039606ac08889f28c87076c062811903fa039405c92c712d6181c52b812b1086281452a85af0c861f543f087e314ba296c43ec7210c2619cc98b85748c8714cc4a28a59105a1f6c3548a5a87c30f5410081fd01ca02e443e82d310560f8434485c30b9e190a1f0c82b07c2284430386a914920b4c1ea82010c8710ec202876087c320ac50483e10faa1f7c3f28a1f1432190c1f786f5157a4b721f0c82b05a60f54100843b07c210141fb8a1f1416190c51d86a91436236c50985b5143a27c450b8623263927c63eb86090efe23fe33988ff0f91236e1ea82010c52071c0e588db0aa604444f84a3b87aa0804169843b080a20ac9644a1d8c861f5c29c853f141e286430886f50ce64b7447fd30511fd21f64b381fd01ca02e4963887d0cfe170c2e785c9142a286c50987db105a285c4adc00f07aa08040cb81c690fb14cc4b38607142a256c3548a1b0fb62814509882d142e2514212887d197a280a502c3d5040218a40e381cb001e0bcc4f9c11313e30ca42c1821312a9256e30386a91492181c50a86a914361f6c2998201128a285c4168a130c521a4432a8760928b080450e45ed8022010400a801701da03ac023804b03260e5c0b281b303fa02e42f681d903b6031c4a289f10b5a1a242e185cf0b9227cc4fd882b05a608045028a77156e2acc1b387db0e4a0c542098a85076a256a502c12b14f629d43ed836f0e4a20b444a8a790c224b3453849fb955220ac51d49f185a627ec4f885330d52181c4158201140a29dc55b87db062a2a141e783f7149210ea502c12b14f6281451f8a498fbe1d8251fc201087610141fb8a7f14da1fc453c8a1d8c464c92502c36f0fb60ed41ee841b14fa229439187ff11260c624f8c2d3040220ac5398367140a1aa455687db062a2a0c1e7843b0fc227c45574a05880a0fdc558930f150527ee532860713e7299c0958a6110570ff44154945818a080408c81fd01724b1c5248533128a16b433b867f0d12170c2e785c914ae296c52a87db06de1c94416889514b2184452884af11f213d4055916d044627ae0cb90fc928b14cc06281db03b207f405c86a914b61f6c1b7860714ae04ac42189eb128a1f8452e89f187862cba4a2c201128a1a424f5c6230c5229644168a54928b16c41b787db0c92195452c8a5f0fe2293443782d9147e0efc20d88a711bb200449987688fe30dbc3ed89448c0f14cc32784750a3d17b60088041002a005c07680eb008e012c0c9839702ca07f405c8a070c0e0a8416992d51056282497583970402064c02380eb03fa005400180010fb60dbc18a85ed141603541e7881d08761fc43f0882f143a04c41e187230b62104a415c2d30c6708bc15d45ed86de1f6c100831514160f3c21d87df0fc21f9450f8a1d14320fbc1e186f50bda4b7a303ca07040204640fe80b9258e237430385ad0cfe170c2e785c9261a285450d8a13143a1f6c1b78725105a0f7444a8a17038e18440cb916d141d181e50392ff0a66259c10087ed142a181c3548a1b0fb618ca303c9670fda28545038a090d52286c3ed83151416181c40cc3cf0a6608040e3819511be206425045738ae6283a319c6330c0e1a42319c36f0fb618cc3248655142e287c1f8882b10de282c4a2c3b70efe1f2a437c201079e0fd421d482b87e20dbc3ed82d905c2280c50c83bf0dee4c223f6c5330402193c23a8691094218a41f5c62d08c905961008164872f064c0d9804b008e)))) (q (q (ReplayFast.packedGroup 6 0x1d1c39f84650e2200a4194457384260cca025c7df0fca30043f08c0500962fdc36185731a6d17b62d1814e8a4f02a400745238216003a165c01708a1012e2b98d37059601042b987df0fca30043f08c050d1a1a2434186c512b62e5c41689cb0a4613f404280ab15fa1fd45fd85ed0a4e012a2f6c2cb00821f7c3f18c030d1210e421985bd0bd9012e3f087df180a0f2430d87e5180214bc16681fd0fc6300c3ea843900951fd63f087df180a0f2430d87e5180214bc16681fd0fc6300c3ea84390e4216d4025c76b126224cc3ff8801109e208c48181bb01ee19cc0b781d50172012c5a745238fbe1f84602895b0fc6300c3ea844508ae2fec39085b50c261fd2165c5730fbe1f9460087e1180a1a3434185230d8a1b0c5cb8bf712b60b2c49e84fd010a029405589cb15fa07f4166861b0792236c41087ff109e06f24adc7df0fc6300c344843908660dd44b385ed82da29fa165c7df0fc6300c5fd85b50fc2301439087e51802148c3618bf70d8a2e5c2b987d5086e10b43b589331002208c165882d1956272c166874711b617b414f42cb8fbe1f8c6018bfb0b6a1f8460287210faa1dac499880110461f9460085230d862fdc3628b970ae61a3434182cb11b6127c27e48db810a02944e581fd11b5148e2b987df0fc6300c3f28c010fc230143ea8ca30932127c1658523123a2004499896712b62fec39085b50ed5256e3ef87e3180615cc65189670932127c3f28c010596148c48e880110ea38244ad85bd14fe01ac5c3869f0489259e1b98375170e01ac53f495b8ae6328c24c849f0fbe1f9460082cb0a46247440089330fc6300c3ea86890d061dac293c71f0b15148e2b987df0fca30043ea868d0d0619ec38285270a4614bc5fb8bf9139613f407e851e85970b2c1668b8700d2272a4aac689087210cc0b6493d8ae61f7c3f28c010fc2301422b8bf70d86127c651491b859a236e29780fa8ae71ae43ef87e318061f943f086890d061b9c2b988db0b6a16e45fd8bf508ae160a487c5e91c3123e6166852f0e09239e1e187b291b715cc3f287e10d721b9c37487df0d0610e421688db11ce2bf405581ca91cf1b043ef87e318061f9460087e1180a1f5434484390866186c1e487b3112a253c20a837306ea1ffc5c38a7f123605b4382806b0a562fd246dc7df0fc6300c3f08c050d121a0c38f87210b0a2fea44ac3c90c3621f63b587b31262210e4a8894e905b1a3421c8437014a04222b9c57310551fc600e87f108a920ae3f188198fca1ab23f8c8bb10d208423f6c8670c8723f445c45738fca1f8435c86e90fbe1f8c6018c05131210cc31986990e3a4b8c2b946338e1e1a62308c807107d018e031800e8c0f186c1e481ba8bdb084c35645ad8fc616563f286aa8ae72f6426ac7231a7d117e965893088271a0c21c842d03950fae216842524ea0eca1f0c71b075e044418343a380fe12a21cbc71124f50d962a78315800e239c48b87f283b7044c00741b38fca1f8435c86e683270b6410992f682cf0b64109826282cb05941de83b915d5059657283c7161d03b649e81bc8097109433d81f08093012c023804901d603b40fe80b9002e005402080110366064c1cb820102ca0d942198167062a280451581d903b6031c51789ef0a660e8c51883eb0b5a19dc33f85c30b9e28cc51c812b105a289c51a8377144a1c9444a8611145a12bc47c84f50156086c4f5916c874714cc4b48433040218a42e48691128a19543278a35147a28cc0958a2706fa0ddc51c8a250fe2117c514431582ce0d940fe80b906fe0de41c383a309aa07640ed80c7062a25bc5318a9b0fb64c441da8573152616d4392841307862a7431783e08ae718a41f0c427077f08040e34315870e0de41bf836507c215cc18a860713e6299c55b85b50e4a104c1df8a47076e09945424315870e0de41bf836514ca29cc5568aa70fb616d4392831508262a0c1df8265148915ce2c6812b13e629cc5308a7b0b6a1c9444a85330fb61844502931b14e10f861c3837906fe109c2b985950c0e25cc53b8a67156e1f6c18a83e1150916561c3837906fe109c4b88a6514e62ab43ed831507c22a0a2b9c5c90c520e1c1bc837f0866109c100812b14e625b45308a7b0a6625143488a790caa29fc3f883e114d913561c3837906fe0d940fe8a071412286c3ed83151722135450985b50e4a104c1df8b2a89ab259c22fc42707c318a410081c7076b065400743a386f2059c05c83a31086294c1da80c50256293c3038a56876b059c1d18a5306f2210c1c3837f0866109c1b281fd141a281c50d87db062a2e441da8a130b6a1c9420983bf14060f842e18a15105a225450b8611033215ca1f0c53312ce1fb44a28a15105a285a1dac3a314a618a42e4881882cf080408c838506f60f841da8b8302562e342e3816687c30e1410081191afd0ed6100859482cb0e5c0c981190096011c02480eb01da07f407280b9002e004c00a804100220f840b28a01145603140ec81db018e288c51783b508be1f543f087e3121e28e426a887d146113563f28a37196634646928457043e28b414d86c31a6d117e4b489ef08be28c41f5867f0b8628cc416895b1469117e1ea8533040218a42e486910396193c519812b144e0ff421d82d10162115c10f9040876b046451283b50faa1f843f1890f25fa28e21daca251456) (q (ReplayFast.packedGroup 6 0xf1c5be8143028a1d821e3c7df0fca03cc153899b001e289455d83c70e3e1f8c63483750b7a1f5439e87e10fbe1f94635842d01e60a9c4cd800f02161a0c21c81c7164e0f2430d8a2515760f1c38f810f03f602143ea867b109e253c0dd87af02ea1ddc2ff8c64878f1f843ef87e518d61f8c6348433085a043413ec32d04f903ce15387df0fca289455d899b0cf610e4219842d084a03cc0078a3909aa280c1e3832c940710cc212839712df1c2c1b1896e89ab1f943f187e10fbe2fbc50187e10fbe1f9463587e309aa31a251cc7df0fca289455d80f313360a9c00787e118d61f8c6348a3917de1c8c69f8a2501e61f7c3f28abb13360a9c0078a390fc61f845014a398fca1f7c33d8439086610b42128329078f0bcc088804b03de04745be42f7886610b419942a78fca1f8c21b8433004a007c13186ac85470ccc13ec4d517dd03ce21b842501e60aec51d8a2504fa007c07e849900dd09f651d8d490fca1f7c4cd87e314720094145800f04fa09c435592990d32088c24682f7147e0fac28981a1045509f63f287e30d7e1ae494b8a3e81e735243ef87e30fca31a45128abb06ea07ec04287e118d61f545e88d5705520a9c1518ce501e628e4103828b174e0f1c13e4a3f9a9e355434686831a9613cc26280a0947b04541964a3b9a921a7c6a640f381721f7c3f187e518d2289455d83750b7a07ec042804101fa05744f28839057e200441180f2947332246a487e50fbe10dc21982631a8a08fc5ca4a3783f6057c07d8a35907224d44114a318bd23192512ca23144a28be3ef87e3027604e43b04a25944a28b63f287df1457266c0074a2992ba225a512c689087210cc00f816c944710e4219868902d128861ba876702be24e450fc909107928761e481bc91cf1c8c4734a1b8ce6209641c89351205200e40188249433257442c4a1582be25440de49ef8fc61f843ef870b0eb61d743a0858d066a0c242a589dba51e0baa45cc7e30fbe10cc21283630e1616a43ad41c98fca1f843ef81c9117231aa4c6c10913c9234e2d5875a91731b1c5d441c98fca1f7c0e448198fca1f8c35941c98d861b245d341938fca1f8c346868909421aaa050c7e50fc61ab40e480a10fbe1f9461b87e1187a20643628b9d131a003c45c842d086e1fe43f1868d0d121a0c21c843311a61c4408881150e821cfc0e382f30b0602bc230849f020e098c15a819291a722e405087e1085a1f8c2198329140522e605087df0fc230f43f18c3b086610b419984d517bd227e24f846090f71154414c7ed041d20863f287e304b21ab240cc1b31a6d1fe63ef81b30fca30dc3f08c3d085a10dc050829f113d072605081b30fbe1f8461e87e5186e1f8c3418439086e10b40e487f9053e2e743628cd31946072c58b808d13b6016c02e86b28ff3072405081b30fc61f7c61d87e1187a1f9461b87d50d1210e42198085003e27bc6518c6f02da1b145528b9d0b7a0dd404e876b13b624ec166852f01f60c664038828839306cc3ef87e1187a1f9461b81c90632276c04e889e86331f8c3ef8c3b087210cc0208689039205b455283750b7a07ec0138085063200440d987e1187a1f9461b82cd0a5e013c3fc8b9d014e2c5c1e4881917be0b1c26a4819885a02843ef898d0fc630ec3ea843306520ccc38f87110ed61a64499826704d220045db8c0d114e0f9420d47f98faa1b1405b87051bea24742288801117224cc3fc876b10ce1c8c10741c9808210cc21b80a10fbe0c645c9826303661f8461e87e5186e1a343418439085a0a7c0848b9d13b61b14669808d01ce2c5c68181c9056a09b40c880dc86331f8c11c8818814320ac3f187e501421aaa163c7e30fc21a2434187410e8e1c3c2c140b7858e1b141e382810e0a234c43d40a1816e021410387df0fc230f43f28c370142010403489db03fa0b3429780fb10421ffc43d831917be084c5ce86c5078e0a0218cc7df014201ac552806913b61f8c61d87e1187a1c8c18c40a1816e00943ef898d0fc630ec3f08c3d0d121a0c219842d01421c7c391872117be30ac509c585042f0cb408a800e814302dc0128085040e1f8c3ef8c3b0fc230f410b89db01422c5c05a861b0792084c5ef836f141307e48f040a1816e06cc3ef87e1187a1f9461b80a1113f2e743628d36842f02dc01280e5113e1f7c344843908662f7c10b83198fc61f7c61d85bd06de1f8461e83c30fca30dc29782cd03fa02dc04282070faa19ec21c84250632224c3ff8821106e229407b815b083602e408c81d903e62db2500c68d087210dc0348108816f1f7c3f187e50d0610e421681cb162e02dc356421782da2a9205bc7df14022f7c0d987e1187a1f9461b868d087210dc109821704be2e7408480b713b528163f287e3049e1ab2500c7e30fc20c245008a038e161d02500c7df0fc230f43f18c3b0e461f943f186ad049e371c34e8e3e93e711444f8c7ed041927be3f187df18761f8461e8433085a1c7c391833317bd25464278951106d247e401891e93d71c7c19949cb981a1df46194989886e10b4007821912e7007c14f40b7835a09d4362808d016e334a4b8c7e50fc61ab403586aa92df1f8c3ef875c92db1c5c3ae496b804a003a4b4c01f001d259e010800e92b7121c222858a927b097c10f48db8d1210e4219926902d1012e02585ac8feb1f8c3f08433085a) (ReplayFast.packedGroup 6 0x3cc65a8a2f10ee2aea0a1c1430fbe1f94079842d086e019c14f8ba70d061a3409f84f9133610e4046827b13ca351408281090d7e4afc13782710216043415a83eb1af9050e3ef87e500ce01943ff894f0fc231ac1e4861b0fc631a43ea88e70f662fbc38f82f6827f019c07987e50fbe10dc21680a103660a7c5d381c90126334a033c0650ffe253c3f087df0fca31ac1e4861b13361f8c63487d50d121a0c219842d00ce008409f86c111ce1ecc5f7871f0e42284c62c413f827e01943ff88ed0fc21f7c3f28c6b0c3603cc3f18c690d1a1a0c0a184fd088a115c62c87210b6a15d20a1c067004201943ff86890d06050c0e38a2d0b06043c68641c780ce127c09f418f907a201449c876a828702844a787e10fbe1f9463583c90c361f8c63487d518b21c842da87b311da213c30d81f9143a133c2ba413f80ce097c40c406780ca1ffc42787e10fbe1f94635861b03f203cc3f18c690d1a10e421b810913ca04fc3918bef143a02345d3821310321f7c3f280650ffe03ac0338c58827f1f943ef80650ffe03ac62c894f109e1f8463583c90c361f543d986c10fbe1f943468437087203cc08489e50fc231ac30d81f90d06287404787f909fa115c09bcc230fbe1f943468437087203cc08489e50d1210cc0b68c85009e2aea075c7df0fca1a3421b843901e604244f2894f11da213c3f08c6b0792186c0fc87e318d21f5434187210b6a1ecc3608a1d0aea023c22284fd0ff103a63ef87e50d1a10dc21c80f302122794344843318fe013c0b68aba80cf28143ef87e50d1a10dc21c80f30212279403287ff11aa213c3f08c6b0792186c0fc86830cf6019c22284570142023c29481bb198213440b792750946337c3008a3080cf28143ef87e50d1a10dc21c80f30212279403287ff129e1f84635861b0fc631a43ea86890d0612843568067011a023c5d387f9042613f45f786c111cd019e3448683087210cc65a816d0b06162c08785a3072e22e40a740658fbe1f940fc87e318d220dc0328abb0b7a0dd40ad40658d1210e4219816901e61f7c3f187e50d1a10e421b80e913ca042403280670d6503a63ef87e30fca31a40758c5f01d20dcc09b8b9481d31f7c3f280e917de03ac62f87df0fca1f5449887e318d216c43448439086610b40b68143004204fc199414388661f7c3f187e518d216c44cd87d5085a236c196813f8e3e1d9a09bc43908661a240b687df0fc61f9463485b112021f84635861b03f2266c3ea806b00be308c29686730c822df409b800e81d71f7c3f288a50fc231ac1e481f90fc631a43ea813f027605045be804b06d60fb420d87df0fca1f8c3448439086605b4075814313ca019435941438fca1f7c4cd82c9172a017c00740eb8fca1f7c033806b13ca0b245ca40e9914a216c41b87e10fbe1f9463583c903f203cc3f18c690faa1a3421c843706de050c55d818f0cba16c42dc8c5f1846288c09f814116fa012c1f6841b03c202e408289e501d61f943ef86890866103416480e9172a07840358b7d027e206a075c7df0fca1f8c634818f0b72308c2d88c5f0cba20dc0a18abb06de229442d87e118d60f240fc80f30faa32d409f814116fa012c1f6841b03c20b240758b9500d631fa0c7c7df0fca1f8c634836f0fc231ac39189310faa1daa0a1c36f03f216f40ad40f38fc21f7c3f28c6b0fc631a40428a25157607ec2de837501e6063c07982a30fbe1f940a18b7d144a2aec0fd899b0d0610e421681c702de0ed413e800f184225340cb83e71012319442c863b03b909f63f087df0fca31ac3f18c6909aa2fbc39183c30546266c3ea83b5001e30840cb8c650c1a1df43d740f38fc21f7c3f287e309aa050c5be8a251576047c08e8c5f009603cc3ab874104f921de0fd861b143903ce07987478fc61f7c1ab896c89ab03cc219842d140a0ccc26a874705e6117a3a3c7df0fca0a8c5154607924221da2f6c1fb142913560798433085a2814194445f8fc61f7c96243c78fc61f842bd870f0e7d0d0620d815d114e0a9e49a8838854710cc2168025004e0a8c16383290fbe1f8c3f28c69144a2aec012802705461c7c1ba85bd0faa20ac3b589331002229c4978809112e0b1c0a18b7d01e6089417283c7009604741f6834085471f843ef87e518d61f8c6348433085a0a8a0a1c7df0fca266c0a183e5001e00943f08c6b0fc631a4219842d054e0a8a1f2c67b08721094086811103dd0a9e15381430e221c7c3ef87e30fca31a45128abb06ea16f43f087d50d121a0c33d8439084a002400f802710561dac39f8193126224cc2c187ff1002213c45383c7060e0f942f681ee87cb1f7c3f28a25157607ec04287e118d605bc0c88607164d0f1e07987df0fc61f946348a2515760dd40fd87e118d61f54178822f18422f441de83e508360afc15e89e5013a2e9a153c1430e221f8c3f0874082871f7c3f2899b086610b40a1800f251a009400f8329054e1c549378192854f1f8c3f086890d0609f42c1874682871f7c3f284250cf610e415380f306c207bc0b787e318d2289455d83750b7a07ec04287e118d61f540a18b2704fa186c1e4871f0376117c3b342a78fbe1f8c3ae870b04fb1f843ef87e518d61f8c6348433085a09f20c7cb270c3628744a8815a828b229c20d41438d0610e4216818f038d03ce3f287df13361f8c15380f3001e))) (q (ReplayFast.packedGroup 6 0xb1c0e58b2903f2017461286b30a5616e402f805b157e279c1ba82cd0ed624cc49a8823123a03ec47c808d0d8226245d4405d8fc21f7c21686830872007c0e58b2903f20084020871f0fc631b403287d5086e018402e8abf13ce0dd42de82cd0a5e1dac49989351046247407d88f9078f0234360829f1751063e38f87e10fbe1f8c63687d508721a24219816d157e0f1c08c818e878f16b43f087df133a1a3434483c709aa128422c845b0fe913561e385ad086610dc21680d7091a20ac01282c706521d1c13143c78b5a1f843ef87e30d12267434183c7091a20ac26a85950e221cfc2c18553001d16561638433085a1094194824f12dd0f1e2d686890d1a12841e385948b471f8c3ef875a8b2b1a2433d85ab09ab1f8c3ef870b0eb51346387928889670ad407141b38c3628741b787b28287168c0a640d781ae050c0d9870b0fc61f8439f84570b290fae21f8023091e11820d9c68d0d0613d427e86b703650ed638589ef0aca1cfa0c7c1fb06ea16f40c7815a86df255c17bc90910a9035e06b839705ee0dae45c845e85ef281406bc42d087e10dc06b829f0dba0a8e3858698828702843f287e1028503ce0798b251622060456e40f381e62d8c0ba8c1e839310fc34c41438dde050a0e3c45709f906e6403885e83671f943f086e88287072469b413fa31a1c12079c17b02e62dea077c393252103ae10982c681af10dc21681b3053d01963f287df0d0610e421680f300ca072c5934067891e01ba032c0f30fbe1f943468439086e035c08489e500ca02840478cb280cb1f7c3f187e518d210dc212842d0866019408c80d725ca2aec346843901e604244f280670fc231ac07580ef0e421c8c62c8bef1b42308c40c804f18fe02342b98ba681df1a3407980670d0613e436087df0fc61f946348437084a10b421980650232035c9728abb06ea16f43f08c6b0faa2252075c68d01e6019c34184f90d821f7c3f187e518d210dc212842d0866019408c80d725ca2aec1ba85bd0fc231ac1e4861b0faa1c7c43e40d78fbe1f9402081c715761f84635861b0792035c3f18c690b7a03ba074c1f901d5035e033806502321f943ef86890d0619ec21c8433084a05bc0f78b7d02e605d46108c650c021e6409f406780ca04643f087df0fca31ac1e4861b0fc631a434484390866019c0b780e90082035c62c81430b6a03be0fc837501d7057c4a881b881af03a403387e50fbe035c63285f500ca1a2434180eb0b061f943ef899b256103ae2fa85f902321f943ef899b0d121a0c33d84390866002496181690b062df455d811d023e012c62f85ab0eae1a6424784b308c103a603387e50fbe035c63285f900ca04644cd8437086610b421292e5157603a49618b7d023a047c0258c5f0eae0e52074c7e50fbe03ac0748c5881d71f7c3f187e518d210dc212842d0866019408c92e515760dd42de87e118d61f54390873d01d503a63ef87e51336003c2b287df0fca10dc212842d0866019408c92e515761a3421c80f30212279403380d718ca17d400880ef1846013c63f8c9f011e15343fc88e101d21fa464988b108a903be344868308b6160a06bc06700ca04643f087df0fca31ac1e481ad13361f8c63487d50d1219ec21c8437086610b421285d501de197432f86370c7618d46278b7d18be07cc05c80d701b6144c4f28bd10b560afc08987150352003c2b082a305ca0bdc9728abb06ea1da43ae893105e21ffc5f788930e460c5a17bc065023207e43ef87e30fca31a43ea86890d0610e42198041004603e40b4858b10462aec38f880106ea24cc3b342a38fca1f7c077863518be019408c86890cf618dc6278425087218ec5be81f30a2616ac03380db0e2a266c2ea81130ac21a0c35f826f09760a8c14684df2512162a151c0f30fca1f7c4cd868d0d0612ec27e80e9001d03be033816f00ca046407987e50fbe1a2421c843302d203bc659406780ca046407987e50fbe19ec21c842503de2df40338c6502ea18ec65c81c701df03bc55d427d85e20eca077c7df0fc61f9463483750b7a1f8463583c90c3607e407987d50d1a10e421b81b9109e1ffc41b890102be19cc02080f11319019e68987df0fca266c03380ef001d071e0328119144504fe09f814382d22aea09fc7df0fca109433d8065023210e40f78b7d1336047c08e8c5f00961d5c34c40678fbe1f94212867b00ca046421c81ef16fa05cc610842d00ce0ecc2f9811681df1f7c3f284250cf6019408c843903de2df40b98c2103a207e43f08c6b0fc631a43ea8689086604fc0a18c590e4216d40b480ef1576010451041438fbe1f94212867b023210e40f78b7d0fc61f843448683086610b40b48abb023e317c2a885ff0b0a1c4c1d69286827f019408c87e50fbe1a2434184390866008401481691576047c62f80ef18b204de2a8858281df1f7c3f187e518d210e4219806502321a240b48abb06ea1a3421b80f3021227943f08c6b079207e43ea80eb0ffe32cc64288a501de106a074c7e50fbe008c22c813680cf04643f287df0d1210e421982f9009605a408e8aba80cb1f843ef87e518d60f2430d87e318d21f54219842d00ca1ffc4a7806701d21b0447387b313d62fba074c13f00ca1ffc07987e50fbe266c346868309fa050c0e392bf01d603a462c84571845071e3f087df0fca31ac03287ff109e) (q (ReplayFast.packedGroup 6 0x381c4628dd31c2a38343f287e30fc21a34341867b0a2e380c2fd85e3028e227c4a7881b188e3124625838b0dee4a8c5dd8e1104d60a8a0cdc45f0fc61f7c344867b10fa066c1b0869311a5117e03181cb9c1a1a746d941478fca1f7c48e89990dea265a031c7e30fbe1a24341867b08be1a4c35f85fb118a1d6c3ae85ab0292051c1b0806312aa231440e896c80c71f8c3f286ad0d561a5421c868d0d121a0c21684250766018c00781a50942009c0e5445f8fca1f8c34686830cf6251c0cd851f08be110425c84bd0bfe20e41b0810b046a003c47686aa907325bc50288c50fca1f8c3ef86890cf610dc219842d084a16ac3b086ad1042064c98c84e1053e09ba22fc91b128e20e41b08a0508be1a0c33d85fb0d1a066c28f88c50d3610b4219832b1bc638bc70f8d051c7e366c2f1850306262f8241cc6830cf617ec34689470336147c46287e50fc61f7c3448433084a16ac3b086ad2632217c7218e351abe24c42c9883890bf1a2433d85ab0d1a147c34d8e1f1a0a217c439419b940a23143f287e30fbe1a34344867b086e10b421282b510fa1fa4119826f06c20ecc12c85ab0eb61a5c35581930336145c94a829f09c24a340d084ba83370ad411984b301c2066c9468a0092e30cd4177496f8fca1f8c346868909be1aac41084a091db1a34344806311d925b634f8dc292ab1a7c6e5494f9c2a381c3ef86830cf6380c2fd889f0bc631324a3d25b128d23163f187df0d1219ec46249478d36370a499c6b9052609c2498c89f0a0233f2497cb59181e031c4e647f38fe6001a43ec2b5046d15563f087df0aa92076341867b0eee17ec34685171036227c2808dd719fa20f4341867b0eee17ec3ef88971ada21f41c986f5183d206e40d8825103924763f087df131e26443bc899292371a6c721481d8fc21f7c40e490f81ce034a476c4590941237600f852291b717541c5929091ab0c4c10548c58e2e497c3ae484f909e372a45cc5f5097922c63908bc0914b245c4a3489f914a227c70648a58a0a141c70148738a0621ca44fc5031c3d225e44b890f1ae1225e2f385e31ad9224e08985fa90fb1f943f0806518c61dec60c48738fc21f7c6218c450ef230fa42fce2f0b26355a42cc0810bd212b242acdc31bc60cf46ab484f9bd60cf46af48398fca1f7c41c8bb8907f1e24465854e907b042c0f181aa9073311437b8c40904f078c07148258efe1df402e481d903631343bd8c4a90371f843ef8c11182a1de460948198fc2028460587791811033e5cc877b1749032606489bb019e2702064c0c701922d0a404cc31185e1b145cd4807839e00d406a800724fe2072402c1f906e2057a2dac15f090a16d441f4801809e0b140468a368e671ccc34c47ff87b216b23fcc2db02091dae2a182e3020d0f761ee87be8e4b14e430f86908e071f7438142c185821c022d6c2010395168e1e487b082d7008c44f414182820dec0b545538b86193c2998690882707f4047861903790f960fc83c5011a06f21e3c31320c9061600388730309063e1ba85bd0ce620940ad416b8b8e05a202ec16b07ca01743f087df133a154c69f800f00420f1a0b5c7e10fbe1f8c63684390d1a10dc2d1810913ce07f40b5811912aa2afc1ba85bd031e24d441c815a82d71f7c3f0843908661a240b58abf0fc631b43ea85bd06ea23740c7c7df0fc21a3421b84390b4604244f383e500ca07f40c780b90faa208c48e805f082623e22d1c7e10fbe168c1f280250ed5168e4ce8553001d1556389879c8aa71f843ef805d0d120f94341858b18b61f8c6368433085a34fc69287250ad62fc451e8d3287cb0f9402e87e10fbe1f8c63684390d1a1a2421b8433085a008c013802902120ccc0b689e717e22afc69f8c850e4a013c62d845b18490f963f087df133a003c02e87e10fbe1f8c63684390d1210cc21685ad1a7e127c0b68abf0aa6316c3928bf1065a0bcc08683e5180a343408e8b7e8aa7017434486830b0a15542a985a28feb00a400747e9856a09ca3ccc7e50fc64a5a10bc9f108a5063e10b818f0b5a12343b5c05d078e34fa39ec7150b451bbe35c9298882702143f087df0d1a1a0c360841309fa2ca40478c3c8c830dcc1234217831e1f843ef87e30fca10e43468437042e279c083859589321aaa10bc18f042e126410b802101ca097c0384217831e01743f087df0fc631b44ce86890d0610cc2168641004a16546128d3f091a162c6928c5b0ad61c94699821717e1197e38a926e8b2b1f7c3f0843908661a240b68595157d19066598c8501ce338a2dcc4e1015d16d645788c48b2b013c642418f99c634a40c78d3a89ab18542f6418f8fc21f7c346867b0a0e063a1e3c05d0fc21f7c3f18c6d0d121a0c219842d0666162c5f8872518b5063e28f8c5080c32424413405f859a14bc07b405d8e3e1f843ef87e318da1f943ea84390d0610b40c7805d0b5a017c0e58b2900c22afc1ba85bd0ed624cc49a8823123a0f1c50086ac878f07e402080650fc21f7c3ea8437085a279c03682cd0a5e23e412f83c701f501864b8818e80bf063c3f087df00be25c455f405f810a063c020871f0fc21f7c3f18c6d00ca1f540fd83750b7a1dac49989351046017c48d89e680bf1f8c0c785ad0fca01a4356405d831e010438f87e10fbe1f8c636899d00ca1f943ea84390d0610b40048023003e) (ReplayFast.packedGroup 6 0x17542b04ab9866a08d255bc24f046929e612f849914f2087c23c82dd14492ace2b2855a868b092c1a28234956300d452d41db8886076a0c3c7f3108e061a557c3d305a210ea556c4c5155700b452d4aa9999e333421d4aa79ae235bc21d4aa58ad61cb2550c4c9098a3d5254dc02d13112a662b5905e951f13242628f4494f715ac518ca7b116a4abc25484ff14624b4a2e6c5cd02d12a2e16e870895134b9c3b34a858f5618342904a838a6a11e253fd2af095529f61918302864b0974192822094f7113423f847b146316345184a7984be12643574a778a9629d623f8a738b1a11ea537c24f046529b6298851c94d304541834a67a5ee08c24f8c49f13e1299616b8a2494c3005c01787ee94bf131422a4a5d805e296e3f78a2f255e243252cc2ef14af22343f94a559cee005c8204a538c121152526c49108f1292e08a83049493123c23d4997932e1152523c57b08c92916228890d921a12a251fc861126928f62bd855f0012119251dc7190ac528e612b82329463152c47288e1255e49c4254890d089928be4cb84508697095c1a58234945b0c241754a2b8a761c22512c5350e11288e2568a218bd6153250ec54b005a0c5250ac2530465284e0168fa09413069410081c10d21246e2f2891a94074b4c23d84ff08fe49e42544a01891211e23d0c48d08f11e7e3d086930f3d24d611f893493e3008c0f349ef802a24424f5c58d1381279e980813493cb4a6c2a749cd8e3626724e0c48d08f5267621e8698933749cc2544999803a005475a4997a4e2001a4c9c0fd00e1264619a82390469263601687f693131fdc44782ea92df1e9c369496d83c603724aec53d020d25563c5869884930924119494f90e6221a4a3c3ff03e50b2e26282ca9287039c04b493f8472083249ac015041924c619a8236925b12b4493c58d124313fc969491d8bca11e423d84ff0b1a246e25685eb1181245e27f92af0959244601787f6921b11fc27f8478921700b407380130fde204c04b4909862624161758903a5160842480c355046d23f638d810d06aa0c1a47cc8b510ea1b4a47bc019041923be21e88d28d971e9c37e86ca875f0c8c38d83af11db044418248e78052088a46bc54b254a1152469c70d0d31231626484a891870bbc44888d0918317942a745b5923e217a0fcc5bb0b6903b60fc80ec900314b4400418f83f6063a0d9c1f9036522be1e08a08912b1f6444a44d58b6e135205bc7d9016d0cfe0fc833e900b16dc40242c18fba0b022d1c7d90b4522b63ed88e6915707e450e48a986fe4b5a453c37926311da63ed8768837707e40dd41b583f206d20dbc1f9036d06f60fc81bc8f931f5c3e440f583fa03d23b3c7db0ecd03ee0fe80fa81ef07f407b47058fba1c120afc1fb02bd056e0fd815a82b307ec0ac415d83f605723d7c7d90f5d1ece3ec87b28f5b1f643d647b18fb21ec2380c7dd0e01215e45788569143242446147fb91421fea448c8a11121212e450884a9067228441948179142205a406c8a11019212647e8848902b23f440a48a39242235a441c921110521fe490887e8d4324d4350489f926a23ba44cc9351181221649a8898810725740414847922e211a43ac92d1221204e4968812859f250c167480b9286202a2dfc93f0b7d21ce49f89268d4324343504673921619ca42fc9050ce520e64818672901f240433945bf91ee16fa20dc8ab08351f9e454841a859f22141674083901e020a003c7e7000d1fee3fd80068fd71fac00347ff887a4a320eec1f703b9077e0fb81de81f307f407c41e183ee0782053c0a70ffd0f763f083dc8ff308143fc45b9804e16e2231c02908c5017e0fe805e903b1f7447c416786fe059a40dc02523d11f4e1bf92e2821308140844107840a041a230c43d08c104161028104838b08040e244b9888212e20f9c1ff03e507be0ff81ee8e131f943844465887a11922afc4430abd1576221855c8ab7110c2ad445d887a117223dc43f08f511e621f84788ac3110c2b045638886158a25ec441097905b6101816c82d3080c0b444b7888212da25dc44109751f0635b92948f7f1f843e041ed83fe07b20f8c1ff03e11ef63ef87d28f771f843df479b8fc21ef23b5c7e10f751cf6102876a82d710f40b5414184060502366c2450836229c2aac93510e9148620d8673264622b228dc8a30835134620d88af115910e607e80b08327148433c851a80c7018c22187150a16018c38a8443072a064a0e5c2750d99064e3cd8e1500c61cf42d287e30fbe1c543ae87e50fc21a3433d8433085a145c0e58a050e8e36246e985550d721ab4410819309a238241178e11065610e418987a919ea227c5f141cb83961e6e031871508860e543cd480780fa201a3cdc7e30fbe018c38a875d0e7a16943f2868d0cf6145c4a38a050e8e155435c86ad1042064c268822f08721a6c216843306561a3433d85170fc2390c6f18d051b3638dc71f8313113e1ea45f14439888610e4346867b086e109425980e103de0424089928c8aab018c38a84430d31117e0e78b6e832720840c940638fc21f7c341867b00c61af438985550f360ec42fe819b88821a620a3c4e1053d018e3f287e10d1a19ec219842d00c6383470a88c51ba6117c5028d890336051c28f84410d7e12e4151896f1c220cac70483130f5201745f686f517c5051e031819b19ea))))) (q (q (q (ReplayFast.packedGroup 6 0x289a3efc33d05d503ae5c58bc90096386c3f086890d0610cc2168a050f3236346f780eb0cbe1d1c389870b1c3216046eb8e271c460cac3d483130ad62f92075c68d0d06012c3cc84f30fca1f8c35586ad1c3e2f2470d87df01d61d743ad822f08ea2f5437c8854909f1af44274bc9979236da5e5cc1d02e62c8a5e4c69d1c3d2f1e08881aa90331f840508c310ef62062404c7e50fc220225e2c437086610b42128bc5099233142628bc5809637d42638cd28873007c21c4b8b9716387a5e1c861041d2f062f2854c977f4abc5dec08109592ee600e8450976f22341754bb18ad6315a5d7c04b1c6d2eb6430821097571ea469f40ef8bce03ba032c0650d8601725d4c69d1b7d2e9e03e803525692e762fa84ba972f2d645a4812514152d8e3bc8b62972b01f45174b9389c212e25c8c65f1c5d2476040891c971f0a2c012821e964b0cd443e48978042225a4f9c43f0a1506e60dc867293b7007422a4897849a087a025c897009520ae00e89f28097012c3f287e10d1a1a0c35c86e90dce208614984f48b2b4a942a5444d8b2a37ec2268d248f831f8c3f087df17ce2fa45c88bea8ddf007493c419b876224ca025c0630f821adc0cd8df700961f943f0868d0d121a0c33d869d1b5620ac41086e70dd208bc64984bf09ce09d443e8cc712162c922a4d2d30aae08aa0cdc7e50fc6066c23f86aa87e3152c18989da83371adc3f287e10dd209d435b87e10fca1b9c025819b0f821bbc2a4851307e211e23f6c23924f90fc621b8433105612641f882628a931f943f18437084a0aec35583f1897e1f8c3ef882b104208e4117865f0ec2163423a822b0baa15241f884508a9322ec45b8869253649f42a48d9083371f0435b87e50fc61f840cd8dfb0dde20ac37386e90d5608e425f84e704ea11fc3f64b8d84ea49f2163c69d1b8d066e0cd87110f821bbc163419b8d6e066a4f2c9e5116d292603e87f694234a743218a108a9315ac2a44a118ad6114c53a85488097012c031843f13c71ae434c49df8d720a4c13748b1822a158a42ac6f11779086600482190609148e421880e88b3068c04d80dc81af178c2a7404b8096035c075c6fb0de6019206bc0630f32018c22c823701d61f943f086930dce035c3858dfb0fc21a24341865f0e261c5c3ab8df30b0237fc6e792d30a4612bc5c987791786151c5df40d780c61164119823701d61f943f086930dd21f8c3ef805d17a621546fd829301ad215638f872317560bd43e9445981d6018c3f187df0d121a0c22c805d17a6197c3858855112f1e6403148559bf6160445844598e261162427c3b104e5116638b80eb0096018c2198425109e1d5c1b1865f08f6215422c869d1b55148e6f986830cf637bc2fd85e3172511663f087e50d261b9c031843f0d0619ec216842509be11642fd85230766225c5d8877b1791215634e8dca909f018c42785a91421213e075804b0fc21f9434986e700c61f8c3ef86830cf6197c385876110aa278c42786f1179e2f343bc89df178a373c26f85fa93c7379c6ad833d1b8d277e3bc8b911aa20cf46dd48558fca1f8c5d786f5171e2eb22cacd3f089b15ac69940eb93be1f843f286930dce215427380eb0dd209d425f8063086e10cc2168425105608e414682730b2a0e2c19a875708f611fc3f6844d0cbe376c55489e31b21250e03b89428fdb336c6cf801b0fda23da226c56b089a22ec434889124fa0bbc6c049e380362422485c0771215277e3f087e50d261ba4031828d04e60bec41585958fca1f8c21b84330b2a4bda4b0c3ab04e5215622287e10fca1a4c373868d0d0613d414986e8905b11141f8c01d14a903ae388844501d60b1e219842d06520b1a075c7e10fca1a4c374844501d620aa025c0630fc21f9434986e70096387c3e08df709ce335c00d83f10e2e378c25f865f0e261c2c7178e431c7e15ac412c455117622dc448929b05de20942a643f187e2018a025c06300960fc619a82370e2e0b0619a87e30fbe21542d487608097128c03186c10fca1f8c341867b0cbe1c4c38b870b1c5e390c2fd8de31c7e178c5c9804b105a0fc4160877b17224a44630863f0a5e258496e42c187e21f943f08bff18c61d5c2978c5d058218fc48c930525b920b63f187df00ba319c3918721014b4a7c175404b80c6197c71787131c86178c34184a30cf617ec3f287e10d261ba437387df0d1a20b44f180a5009520b603187e10fca1a4c37386e90946197c71787131c86178c41687171bc61c2c71f86830cf617ec25f87e30ef62e4417789df111e4ae44678b8d13c313fc253482d8d06197c33d87130bf61f8434689e117fe029641680a50eae292427a4b938fc61f843ef8bcb178e2f245c8c77b25452e3e23a86aa971b018c3f287e10d261ba43738479171a08cc070806910592e3603184790fca1f8434986e90dce1a343418437086620ac3cc849909ea0a6c1314b8b8d36380a4b0c2c1123e25825c3c24d04652e0e35a88d28fdb1fb42284b818d6e139c25c4b7f8d6e12e25b6c2cd0a5e2d3e4918704968718743004b2f80521182595c49508f617143554b2985ae1c22593c40303e101ae035838502d92c966778cf10d212c5e38c85f702261582588c47f0d5d2bf616a810895d700ec3fd4931854224c256ec47f08f52afe3d788431b292af619a8a2c9577131422a84ab0aca) (ReplayFast.packedGroup 6 0x1096212864f08c617041604b2f8052119425d8b2f0b92192430e853305812fe635f8bf7897208ac5d4c47925a6191c5d44bf5898e11425f8c28d0dd92fbe3298b2697a700941458b8f179a2f4c1114bed87960a1a5f4c5e314452f9e29187ae97c70a841374bd584e209bc10f8223179e0f2c5ea4be1804229e25e9c3cb17a52f7e1d881a897b31afc59d826f17ab0fdc5e9c2d3050d2f4631685ac979f088c1bf821e979b0a2c0128b8f06fe088a0f8c65303e12f26010824d09f520364068056978b189416044fb843e0f4c11044f789f61a0427b4bb58caa1ef2406c80d11752ece2d08762828f137c0a34bb1890611425d1c5e317452dfe5bf87e8975f09cc1e6826e975709641194ba98b8610b25d2c50509592e8e2568ba18bd6153a5cfc29117370e7c1384199852624cc05983cf03320efa5c8c4dd09160b025c5c6bf170b09cc5bfc23304de0fd45b5c37916612cfe1398b3104dd1f3625687cd01a92cee35f827096630b641e68286957f093c3584a3f840a080c0108a3e955f07fc10083ab034528fe126806c941308140ff89fc940b254422a49fd856a03724a8d2a50a9921ae51f886a928b08140ff80dc924f374434f8da49153170432782c090df17cc25d48258e360c1210bc01d042d206607e801f087202bc1ec83be901304243f2c2d504dd1f8e3a691748cdf1994336866f0ef60fa455f47e1821e169438a855e83d707ac13f47d5827a05a23ccc4df16fd174e2e9838902d91c9617181088d8f174c0b446918dae1c22346c5a925a51a260f9836105751a0e4a8815a8cf709bc1fb82708aa7187c31285608a9302d405782db020d10ee01a92b3260203544938134886f095c1a682348097012c557443380962822216c04b0e49109602585528663012c97a432f8096251217ec04b11510b1e025886e8583012c3484287809610ea050c331084e0cba032c3d5065a04441df4063850e09ba02ec04b04de08cc11b828706f210ea025c065255a019440c8693086e1094050806300ba0aec137868300961c7433d89610bfe12ec346827305fa237a02ec81900961c7403280630d261104341867b0a2608ac25c92c10bfe003c1d5868d04e1012e050804b101210b42a485450142018c40c8d430fca1f8c3448683086e10cc385805d1c7e0b043d486ad0d5612643cc8263194e16046fb856b002e209426786c70516335a02ec8190e1610b40508d430faa151405080630fca1f84344868300ba1e642c082c70d3a1bc45d88daa858f028416347478baa08aa2a4cde301421a746d3442d80c601942168513103215243a3442d8142019440c8693088210dc2168425057609bc13983b313fa1d1c5ce868d001d1d1e050874693fb044c3a3d2931b751b1e3f287e117421b1c62b444d97962de2050c0a110321c2c2268bab1a85113640c870b1a7e2064385874713fa10cc216832d1a42018c21b8433085a10942268313140a4b6a226c6890d0615142c287e1089927f640c87151a6511365f28799089924de0ba8b0e90531dec950468d80964aec3468683015213f240cc065072b11041ca4809975238da3eac7a9058d1f1600e87c19052114a37fc23904411bde21f92aa8cbf19141f988fe8bb315ac46b45b195a604744fe43b58e32142a032c063087e4aac0324397962a2da40b98c0886d70cb4111432b822617dc0d242cb95862cfc0bd8b3a837303f403740eb8d7a0ec4138406580ca350a05bc80310a502860258d3680cb018c3bb86830cf624dc07580630096019405085e30cbe38aa050c04b00c60194219842d014228146cb865f0e8e38ac6ef83b5065638e2050c0630fca1f8c35584990d5a10dc219826300ca018c025865f1c5602dc1cb83b51bbd019634686830096018c3cc84f30fca1f8c3558499086e10cc356877701d619ec050826300ca2f1432f85fb1662178c145836a80cb0b2c34686830096018c3cc84f30eee19ec03289371011019605082cb0d1a1a0c02580630f3213cc03287c70f8a1f943f186ab01d61f843ea8437084a17642f48779186a30e437b86ff0dea2ed461382bb01b611d405c8b6b185a07dc0ef85b103710286165868d0d06012c031879909e601943f2877701d619ec50287c11b0a197c26285fb1b22178c3788c2e80cb0194050436b8fca1f841b58b9b174a1b0c5d147c197162814165868d0d06012c031879909e603ac219842d170a2024262865f0e8e2cc46e783b51bf60cae19583130f8120263f280a11012206461782650dee2eca5c5c2cb0d1a1a0c02580630f3213cc3f280eb0fc2178c32f8b3101421de43788c34970b1a0c03187770cf624de32f85fa86d709d43f287e124ba2022165c68d0d06012c031879909e61f943f186ab08fe1ab411c877701d619ec5d782cb06d613146cd8b91105615142f182750bf620221b5c0630f3237da165c0eb00c61e643f287e30d561264356823908fe1a34341804b09e62ebc502836b0fca1f8c3f08e3f1bee329c6e187a9098a005c01882cb186a30e4459880b00b2015c1ba85bd0a5e0b343b48703123e24da1b5ca0500c60e5c1b540b7840e03ac0258e2b0bc61a0c3bb867b0bf6018c3cc8df50d1a13cc3f287e10d1238e42c0856b1852315462984c709822f1405b828b173d0ed63f187e107692cc60258e2b098a37ca513c01f03b521565988b85023e)) (q (ReplayFast.packedGroup 6 0x274468586150b6e052c065815703be0774322875913b1077e10281ff136a080c4d18201135a07d40b8875913b219140f0802d0cd631ac1b88241078206de0ad81b5854e05120abc85b10ba4b2c15381bd081e056a065c40908161a0c0de40bd840a07fc4da8201135a06944ea81751a1d02ee2188cb10856108c21a802525b6007c641801100b2317469180bb047e2504120820503fe26d410189a30236055c00480b718ea08044d681f5026e274430a80bd18d60f040de82f70836076443f40bd8402081402c89ad18ba002405b813713a218540ff89b50406268c08e89c502e206dc4268a19017a1d644ec864507e6077a05ec009040207fc658820500b226d44d681711a1e068c00f8c83085610c4012843508464b6c0088c5d1a4602ec12082031346055c342807f03b234b419f83b114c61eec4eb40bb840a07fc4da8203134604744e2811b085610c421a842325b626f43358263045e03744df80cb19c102de10281ff136a080c4d1814d13a6047c68540599962007c0128c5d00120044218842b086a108c6418d2325b60164021804d0f2e09fc333860f0c2a1f0410b83c1058a02f433580bb02e203dc05b81b4817b320c0268043085610c421a842325b6348c0ff8b35017a2d9a13fc0091962009400f80590f2e320c0268043085610c421a842325b63174691801103fe080444f827f034a2d9c68781790cd5227e0048cb1004a007c02c8797190601340218c5d1a4610ac218843508464b6c00881ff040209fc0d2866b02e2343a3cbcc83009a10c40ff8201086a080c5658ae104c61e5c117814b15f204746854797840207fc565820501ba2a44576427f9962007c6418059009a010c2158431004a10d421192db18ba348c004801103fe09fc59a80bd84c619ac10281ff017a1e5c43fc9fd19c11e5e10281ff040201f403f80bf1a1e34b45b28c7f034502f610281ff01ba2d0405e8ce084ff348c2158431086a108c96d820503fe080434786850cd602ec0b88ce11a1e06dc06f80dd0346214c43f8797105609d41e282c5016612bc27986c104fd1e5e1028201097e0994059466b840a08040038a2f10c212fc634820c80b332c462e801f1906002400881ff0402080c4fb8a0d00b205c40ba8a970f2e185433547979a4607fc1018a9308a604dc45d814d0ff600bc685466b99623174691805902de080c0ff8a0d040227dc0ba817315021e5c54b8025116619ac3c88c6f153a255c17b88aa8cd732c40128c5d1a46080c10089f703fe283402c8175152e05bc0b8817315021e5c4598a4f0856004433e82050d0a17fc2a28a630f762a74455885110a6227c40185710cd609940598a41097e0b1451780c101ed293e10181ff141a081406e8a4f152303146704a63840a1a142738198916710c4215868504061c7c2b583331a62298c2f987270f362a723cbc203152e07fc506820113ee19f434286010eee1e5c3c88a9f153a19141f988ab109a103698287c880b3080c10089f7085632c42188025086a108c96d801f19063174004801103fe343c0d280590c2a103202cc20303fe28346918431085610d42118a9308a604dc4599271029a2a544058d0b0252001c02c80bb047e33845048940881b07fc10080091962343c0d28a910bee0094218842b0d0a080c206871f06661e6c531872715391036101820113ee06dc429880310a2227c4268a191522151468781ff141a002400885710cba19ac62f81df081a03da62fc1ff040206942fa8d2d0baa080c50680c10176031c95b4a91801208040ff8cb11a1e068c0d28203141a27dc62e8d230d1619f410286851a62160c54986150ad606dc17b895718de17ec62f80c5018e293c5488c7f84ca12bc0594c6f8eee1e4454e8c6d87921eba62fc1ff0402002468781a50bf2068c1018a0d0cfa08142118ce101be31b43de8c5e98db080c0ff8a0d0846213450c81df0c8a2a7c3cb8bb498d7001c4308205040228bc10884bf18d309d40594c678eda1ac2632c7110605318e65f869d19a9318610282030472013403a8c7c98bf0fcc54f41378d161a1409b47958f2a1ef262ec0271961316e178832898b30dfc1bb823498af009414d822298ab179c2a74c538346188c2d64c51893211e2398c6ad07061cc438b832c937326e408e89a6989f0b342978702946b1a5c39f874307ae0dfc143483986ea16f40ae8a3501f1130e26084c3107131361ba8766989319640f94c478bce1532622c693046e08d4181830707ee0b4c1bf8321050d17262e485c108f50a6633a86810a390a5614a8299050d310e2a58c41a54a114a61fc3d5015930ee15c80dd07fe08da61cc51309710d6e1ad8236986f164c2a54c35849a00845378221112e30ce11a83fd06ee012a617c37b0469099e133821c984b309461785050a0e4772617d1eb0a06478a616c6210f7530ae29b8108985310043de4bed855a09945f64c2784e209cc144828305660a1a612cfdd1fae14047ec4c23849e0df411a4c2184ca29ba5f6c24f04de09c455b821d05660ddc5f64c158516305260fc02104be087c1468a78982b09bc138867b17a5304e2b58a04981f0a2c14684fc981b1afc20283fb04e5302e1fe83f504e530163cf87a50e1a1efa601c0290d7e2f3c111821f04e20f2c5ec4c0187a209c25ffc6bf165f2cbc25c4bfb8c8e0b042e185c108c5) (q (ReplayFast.packedGroup 6 0xfa40da417783fe1da40b982051376285c06781f5040210ac34288b302ee102c1b4837506da2d345bb8b470d4a2dd4297875101e61d4c5b9863f0f92258c4838c9319671ce43df41778ed205cc0ff8983040205dc1f48cab81e632ac2b7c67d084615ba655c42b0d0a1eec590cb210f7d15be3de8713195505de3b48173040a07fc4dd868f086a05dc166856e82ef07d43b4817311660eec0a282a7142e05dc0af457582be104c2ba8043008e28ba591c04f02bd22ce0ff87dd0fb62dd43528b7682ef07fc3b481730d1e10d40bb87dd0adf1c245ba41778ed207fc0b98a17040a26ec0218177008e1fec45d88eb009e2d9c4c183bb019e1a2c0fa82010d1e1a142688145083623c415382f702b6104c1cb856f16e2113c22b8dfd09e61aec34c88d30e3216022b7c413040a07fc34786850c2a0f940de8085121613f427c8ce1088a22cc2b78d270b26153a0dac04d059206d40af476984021da459182010d0a10ac3dd87bf0e1a25ec59086bd0f492c863c682a28ed307fc1008ad507ce285c1de8cb316420dd42de8768996b1a3c21a87088ed31f641008205135e07d434787691276134416282cd15d22a2c58f4cb38f4e285c659879f019e38ec1008205135e07fc65a8b1f0d861b141cb8ae912e632b4027804d16261aa45714973840a1a3c342820312e61aa424f92bd00d925ce102842b086a080c03a806f04be25ca65ac201040a26bc10186a50d462b8c03a804d195932ce3d381ff04022b5450b80cf04061d243a8874f15f6054408e8d5d19571af43d140cf8cfa108c3bb87bd019d329e10281ff13660b345ae4ca383fe08045af8175161924de0ff8201126d27d60ff8201040627d40ba8a0a993f2c840b98b76992705cc30d8b78942f07fc1008203142e05cc4ff49fb8fb60dd42de89fa819f1a1421587770f7608140ff82010d1e03cc6448c85139e324c64f82c5059a033c5458c18993f0804584868508561ddc3dd8c1d0c360f240ff8b5b0c8a0fcc3eb81f5261207fc5ad864504062a1c10289cf0fae07d41b883751712306c3528c190a5e1aa43818c07124616ec4834c9383fe0804079868508561ddc3dd8c89190a1a3c21a87090de23062644c1ff04021dfc3bd844c990b07fc1008779126f24dc5b04c7f840a08042158435053e009c0574c759ad632dc2648d7298df13840138b93097630e4198846098d7043c0048c6984b208d403986b106f61b1a631c5c90581317e168829e98bb11e4969847f0b1a310a5d9cbb320992efe5df88e4976715ac8204bb1856a08ca0a4c1490ca607ba5b5c6bf09710b6e16d81088aff01f43fd457d8afa15fc160491b89be12ea464c0811235012603f8505095a2a7c46480492566034a3e6c50505521f325b2c47b0a664b4a5a0c3d306512cd638986b50f492be662a85e71a2d2bb625d853109792b8635a870d0f6a1e8a557c01717612a7e0168505256d2a7646884ac952f0eac59d4a9586461c443a24a938882044c45c85f50d26158a548c2b7055e0a1a540c111060a0ddc18341958012065405a4a4f89c212da51dc21114330bb413a89f7871609c2454c3f504462dac11045538a621c642a98719147622a42b04463887a118a465c54d11961e1a46ac7990c9212ea0abc68503fe081433e81570a8a23542fe85fb13ee28644fe8c6300f604da50cc20103fe19f421882050d1e10d41018a19004e02bc27789fd10361c2406f851700ce098c520c48d0d5d2866342868f040207fc10280eb07620a4c0d184f3141b002405749f791aa07860f08d2c9347268c03b807f1995268e67c807b195d23de13d88f691ab268c46a89d9840a07fc4e2c69f0d3627f46e049a38d1e19f44d188d508ce147a46ac14311aa28244dc48d591aa26f64818d2691ab33840a1807d02ae151446a89bd138a216c68f49c5938a35924dec67d134612bc1008205015e002405981570a8a07fc34282651a3e068c2ff871b06ae0c1a46ac9a300fa12bc1008205015e009400480b304ea16e425a815703fe175446a82650346343a46ac441046e08cc11c88d5071609ca46ac33505de223c443929d10c2153415189bd11a9275e0ff82030b5205324eac9d500ee01f465b49d5995e01e467349d3864608824d1c6bf134527469488d1e938b19f434284a50bfd268e22082a3134523566fc88d51b05268e2ea8157097212fc4d18205040216e46918d3d137f000c60949bd8ad634f24d1c9a3120626e24d1c1ff134612cc4dcc9b900ee33822d8c20503fe080410185b0937332bc03b8cb0936b332403b8cf29347268c34149ad8d3a382a4d1c20503fe1a7c65f807701be33aa2d8c5b1010e26e2481c20503fe22ce28980de913f33fc2fa8ce690bb11fc037485b82222aba0abcd3102ae1f0635f87c0909b168496947c188821c5434c47978d3e1a6c6e046839c161a746d7466b9c0a120c204c23f105509fe218842b086a108c55485f5196d09066b484831915055e0ab8d2c842f000c48182ec82af055c0f0c07f19c1077e241805883bb1c741ab8bb282af28240a1c431085610d42118d390d3a250209bcdb50d3a3872065c1ff0406043c0a140bd8eda1d0205dcdb5193224d46c540b78d3638b202cc20503fe01644da8203134608044d68cb1003e009462e8009002210c421584350846320c63a8d2325b602dc05e81370176) (ReplayFast.packedGroup 6 0x81410084bf18ea1314059881b18fe359a054c0a902f307fc10081a71a1d05de3de80cf819e1df43bd8b7a819f2d8c5ad40a982f208040bb80a9030208140ff817b135232d456b852f0fba25dc10189e9019e10ac3478685038e1efc56d860d07c603cc3cf83e91c76390436186f5159a2b3c2ee85b70b6616ec2de8ad115a62b2c56c84570e9623cc27945dd83ea23fa1f1c68508561efc2b74247840207fc10189e90b6616f4569874f15b1071e0bc820102ee02a40c0820503fe05ec4d48cb515ae14bc16687dd040627a406781f50e3e071c56d860d077a1ebc4ab89070b6e16cc2de8ad115a62b6439d874f158e03cc1b6866e838f1a1421587bb02ee02a40c0817b038e1af460241c7840207fc342842b0f761c344bb878d0d3105e60bb80a9030208040ff817b12ee19f421186350c72177c2ee863715a603cc0bc8ace815308140ff868f086a0f8c4d980a90a5e1c245ae40a98d1e10d4384817713ea02a465185bd03ea07fc10083e31592183c0e3824701e618e44838923040a26cc5ae86f1189d091e0bb89f50152328c0ff820107c62b2430781f5048e27ea2aac61102bd091e0bb81ff07c618d42ef85dd0c6e2d645aa81ff12fe19f421181798f7a1d540bc86bb0d3105e633e868f0a2e168470b40a9838e07fc1f181770402197c05481790c6a18e45ac874f01e5071e0ff83e312fe033c100842b0d0a1f5c3ec8c7b01e62c845b040a983fe0f8c100817713ea033c2db85b30b762d5c5ac8b510e9e03cc0e386a3194e07fc5ae874f0cbe08144d9867d08561a3c342843504061aa4599804d06e203ec41180610aaa248c1238703040e1bd45aa84750a2e1afc59d8c0509760a7c65680a900d9071e0ff820513660804564868f0d0a021404781c716a5197e0ff8205136615d6297852d16ba1a8c5a8417982ee07fc10083e31592183c10289b313ea07d4483880f0ce6255c43c92cb262a0c64308817916ba1a943518b3316a20dc4591417982ee07fc10083e3159205e43078205136627d4067842b0d1e1a1437e82cd0aea1c7c3df89370b461b0c3628b530596197c5ab8727168a0db443b8b23010a071c5a8472783fe08144d9843108561c9c04280fb009a0ccc1098b328e4f10ac3478685086a0a7c27e821308ae1aba32fc1ff040a26cc1008ac9085610d439388ab168a021414f820704262ccc0268371048d15d60ff820513660804564842b0d0a31b45b087bf0e6e1ce45ab8b4506da0f04591857487c705dc4fa820503fe07d4100842b0d0a05d431d89ab0cbe03cc3eb8cb5161614bc1f187bb0f7e301438f86bb0e66328c39b8b050c1216dc4078d2d262a17942b84733840205dc0ba8cb50c7607fc32f80f30fae1a1421583e30f7e1c7c3dd8c050d7627d41ba85bd0eca081410089ab161614bc0fa868f0d0a1aac3b38939120e182c3048b0124d62c121f1c205040205dc0ba89ab196a2c2c29782cd03fe197c07987d707c618ec4fa80cf03ea24dc3cf860d1c761b143618ae516021ccc65183750b7a148448387ab12721d9a399c205040226ac4b98cad009e013457f86a915bd197e100817702ea1a3c21a865f0e122c2a32fc3e302ee05d433e820108461ef43998ca30ed21834587878d0cbd1da60bb89f5040a08040ba89ab0a5e18ec0fa89fa8e6708141008175135614bc16687dd0c7627d40ff81f508561a1410187510e9e2bdc0a88b07023a0da46a985b30eda1efc6ac8a85126d197e100897908561a143068609161e2c1439987be87c708040bb817512f207fc1f98caa82ef05dc347843507c61c2460c43e3840605dc54383e318361da44c58201161208144e781ff16b607d42158685031e2f2c3dd87bf03af1c3428541b7836e14bc1668521083606c40308a1f00be073c0ad41b7859a06da0c7c2cd0b7a0dd41e4818f036f075c0e981b6831f0f2430d852f059a16f41ba852103a2063a1f1c76902ee080c5438201161208144e781ff16b6033c0fa842b0d0a28dc1f1837106d20db45c48bf317b61a943a88c1901e614bc32289650f7e1aa45e58c070c3616ec32f496584062a1c1008b0903fe2d6c0fa871f0e761ce460b8bcb0c2a16dc5f3476982ee262c0ff8b5b019e080421586850fae1f6463d80f316422f2a1f1c17716ee28dc1f18203150e08045848205139e07fc5ad80cf03ea10ac3428435083636540a28061143e258c4218555180e25945c4804d100a305c3b487bf17961a8c30d85a3048e3064103852f0d8a03ec5cc8085053d25960bb8b77146e0f8c4b24b7783fe2d6c10083f307da03cc3a88bf2946f08040bb8b0903fe2d6c215868507820f245ed8cb3179525961018a87040a273c0fa841b12c61aa46034963943e16ec59147698e3e1cdc5e5861b0f5d0f8e10289cf05920b345c486a5183105de067820503fe07d41008a170ed205cc1dd89bb02ee197433685b30b7616f45b98b6716ee0f8c3a780f30c8222cc26882c9059a2ce43538b74916707fc1b886a9167119064b287c887c707fc10083e307d22d34205c75101e505de0ff876902e608144dd83bb142e07d41008177167201341648371081603cc65a8b750fba14bc0da83e3169a1d445bb8a3706e20b2402681ff040210ac21a8085011a0b2c0af829f1076081c3038640836b0dc40da440b942e0dc410281ff02e626ec1dd81f50fae)))) (q (q (ReplayFast.packedGroup 6 0x7fc0bc805f02e60eec50b81f5040210ac34280f70cba16cc2db85bd0b762dcc5b889c716ce1d3c45980f309a219043bb8c890e6e1e6a07bc1ff02f2017c0b98a1701521b0410080f706d20dd41b68b4d138e2d1c3a880f302ee11346498c890b46253498287c90c7e1d4c5b94177815210ac342873902e32cd43cd40f7840a07fc0bc805f02e626ec1dd8a1701521b040fa82010fce365420d891f12c605c40da80f702ee14846498619072e1b7c09f89fa82ef05e402f817303fe2ce45b380a90d8205dc38086a713f505de05c81ff02f2017c0b98983015219f4100868f084614245b7851d0a3e1adc23a8b730c7e03cc3de871312ca1e8a07bc1f500be0eec6ca817109a225643f38803040a07fc0bc8173137602a4360867d0402108c20980f70cb6023404782cb072e1b9422687b10eee05da0b8c20503fe05e402f817313760eec05486c1040214a4297839713f61b8c165808d03d5017e0bc80a9040a07fc0fa820104062d6c54389cf02e2017c0d7820b138e1f6c2de818f15c219bc07983f3036e0a0460c44138fce148440181b101ed063e1018a870416271c2de87db035e05c410289cf03fe2d6c4c58179015207d4100842b0d0a104c60c818f036e30741f9879b0ccb2594079441383fe2d6c4c58179015219f4100842308260fcc07985818f7a105e38991748827080c543820b138e16f40d7805f02e208144e780a903ea0a021f2c61b0f650a063ed86c1112a1d9c60e893b0dc213441628b98841706bc02f8171040a273c1018a8702f202a436081f516ee1db463c813f18321a943518b8900ea013465441af80be05c410289cf04062a1c0ff8b5b02f202a436081f50402105c1b4837506da25cc4e38bdb0ea203cc32281af0e721cec2268c170c3616dc3d981b312ae0234047890717320e5c29786e3183106be1018a8706ea271c1b4897306e22e2420a898b015210ac34286a50fc630643cd820b0899017e1018a87131602a421586850e3e06bc60e879b00be0da41ba89730fc6271a02fc205139e017c5cc82c502e2080c543817903ea0a0433686650b7a0f944e382f716ee106a140c0a908561a1438f81af183a1e6c35a8205139e017c5cc8203150e262c0bc868b03fe08044008c070502186430a8397182e115c2c083c18e321a62140c205139e080c543805f17322004603808d058a05c40ff8b5b02f207d41f285ed10a20bdc02682a71712056c35481d1138e1f6c20d41af8782271c3908c170e462f6c1018a8706ea06bc10289cf00be2e6404682c50e3e05c405486c10d1610c421586850666162c10384570502301c4b18880878308144e7805f17320b141058c190fb205c41018a8702f207d45bb86a50d462e24603837112c6106a0d7c205139e017c5cc82c5041630640468203150e080460480b3035e271c35286a318c22e220d7c205139e14a402f8b99011a0b1438f868b086210ac34287230e422f6c60b83330b16081c22292ee80bf1c7c10289cf086210ac02f844d035e0b241668b8918321a944e387230ae62f6a0d7c05f089a186c10289cf03fe2d6c05486c10cfa1a3c1058c190dc63024294808f0782200c45180f709a602e406381ae878308144e780a900be11341058c190dc630240b888530825082e30d87d902e208144e78203150e07fc5ad817901521b040fa8201031e14bc4e38b77103a248c492891f00c213444ee8369171225cc3548751180e03cc2dd864510bd017e0b88205139e02a437086e518323024047861900be214c0de405f840a273c29782cd01521b0433e868f1006228c48f805f09a61c0405c8505035f128c28e8c1082e305e40ff8b5b02e208144e78203150e262c054842b0d0a10441e281af07820f245cc8bdb183a1b8436d8c1911e201341058b890e3e1f4c420879a91e308144e7852f01521b0407d8061169d082e5cc80a90db62f6c10289cf04062a1c4c5804d008e010c5c487f70426219c10586990e6a3672291c7b30a52148a09fc2cd0a5e04fa407c201040a26bc584817901520b141668ae90dc227ea3d6c7111a3d1cce36f8c848b6b14bc2da881c81e307fc100817901522b8451b861102ea19bc07986390fae08144d9860f13ea1c7c0fa87370e722d5c0788b448c2305e451b89f501522b8438f86c1040a07fc0fa820113562b24337863b01e61f5c3d687370e722c14578860901e316dc1b68d410bd2179c69685710d6e1ccc47893151962184440780f102bd1eb60ff820115920fcc31d8937190a18343d6840d129928de0548ae102f207fc100866f01e61dfc6a0431783fe08040bc80a915c219bc0798ad507ce285c38f81f5071e32241c9873915ea0db46ca92f3062d27ee0ff8201163e05cc5ba49dd809a0dc407d81af09a1271e0bc89c7183511360bc81ff040211324e5c3e90f91271e0ff8201193d25ce0bc81ff04022fcc5a4817515ed23a618988e90a95259635a895491ff1c4c3d1478b8f162672479c69d1ac51efe10281ff16de27740628bba8f5f00d495b47ab8e2a16842b147698d6e1cce27384ba8e4f047c08e89c68e07037467346f5840a080c12f806c84830814101849f00dd01666b3868b0d1e090425080588d8b1b14618877f18791b164e587790ef63022337c67d08461ef232fc76d0d5518de3b686ac8bbf2e8425543e384ea09c20e3cd6b1ae6) (q (ReplayFast.packedGroup 6 0x80459980c715c219bc07880f3190a3502063c17900be03040bd820303fe05d45058205136601341648b5f12fe02a436082010aea031c07d808d011e0b2c5a986e50dba1a6449b87490e9a1d2c38980cf172e05446ae40c783fe08144d9868b0aea080c505804d05921a144118061054e226449188050e0a2d5c5ae86a316a216ec4ad40c180be05e405486c1040a08040b386110182032c4fa89ab018e0564297852d16161a8c57f4159840a08044d58adf009a0b240c780f8818f081410089ab15be01341b881ff15921b0405c81cf018e2c0c0db8b0b103a248c50f8158836f19f4102868f04061a8c03a851f190e06be2d4847a831f081410089ab15be013416481ff159218ec34581f50d0a080c411806106322264491870516161a8c03a8aff18e216ec2438673088a18242c58b048197017c0bc820503fe08041018181135227a40c78ac106e20b2402680cb15ae1a8c03a8acb194a16ec29681af10f209140db80f910460a9c0af41b7844a07fc1008435084602e415482bb158906be100820503fe26a4296820313d216ec33e868f00c2228407c84850172119c283851f159d032e0ff8203040205e402f818113d208144d4804d01521b0440e891912464c14065824701e61dfc4e540cb943e0dc40af40c182f2017c0b380a90d82032c35481af040a07fc0fa820113ea26ac5648b0b15fe05fc31d87dd059a14bc40e85bb009e248c03088a1120e03e407d84870c16182406081b58036265a0d7c05f02f202a4360820503fe07d41008203030606044d489e915ae2b2c3ee82cd0a5e20742dd804f1246247c03088a101f203ec24284870072006c3fd88bb031e217c3058a52831f017c0bc81ff040218e431a80f30e9e2b4a0b3c1ff0402328c0c08ad88197080406586a51619032e02f817903fe08040c086a515b1017e0bc82050402017c58489af01960b241668ae313f606d4054805f019605e41008b09040a26bc16689fb02ce203c22682c515d21b8c58a86170a521b5c1648ae3057e2bbc20a841903fe2b5410189ff12f61b040fa84230b7a063c0ae8119023a074c57d8907114e255c4568af505ea1a620c7c05f0196203c2268201040a26bc1628ae9015205e458482cd13f61b8c58a861708221b0441b8843031e1ec20bbc1cf03aa286c0ae4167840208144d782c915c6080c4ff804f0d4e2c4a065c1ff0402017c56a820313fe08144d78b0912f605e405484310856032c0b381cf062e06dc20783b9071a0edc5748af50db605dc4e385bd035e05740268ae304260ccc3d68698835f02a4100805f01962c240db817907722ba437089fb035e1b0441d891f0e0906de0ff820102f202a402f897b0196059c56a831701e61f5c10581d5039e2c241f3820313fe07d41408341138e06dc3e543418b7a0dd41a043178cfa108c4b287bc8503082c100805f03fe2b5410289af02ce05e40ea80cb16120f9c10189ff12f602a40fa804d009e2b8c58986a9138e1f6c1ba851b028a4c1497382810d6a1f244aa80f28417080402f81ff15aa05e40658b0907ce080c4ff81f508561a1410541678196080402f8b0902f207fc56a83e7040627fc0fa842b0d0a059c105c777071e1e6c38f866f01e61f5c18b89c70b7a0dd4544814482cf032c100805f161205e40ff8ad502fa080c4ff8205135e02a41058041009a011c0218ae30fee219c1cb83b9076e2ba41068af50db6059c10987e919d10e5e101820100be27fc0658205135e082c0268ae3009e2c4c35489c706ea1f6c58481ff15aa0f9c4bd80a903ea051497382810d6a255459a80a88503080c100805f13fe2b8c58986a9138e0dd42de842b0d0a1e6c38f876684170804102805f135e06bc07c881f260a018458481ff15aa0f9c10189ff02f2082c4e38839023a047c0e98afb163a1f243ac80f28417032c100805f161207fc56a83e712f602a40fa81b70416106c1dc83b715d22bd436d81770e921a62105c20100be25ec0bc80a903fe1f5c3328c7a836f080c100805f13fe0da41b68afb15ea1d440bb40cb835e080402f8b0902f207fc56a817d07ce08144d7844d036e196c30b8613072e2c6c0c7856f01e61e7c065820b01f2103440f420b840608044ff8205135e013c0238043162628bc0f5c4571bf9032e2b7879f03fe08040bc81b7031e017c22686131636185c1cb8ad5040a26bc054868b0cfa1a3c34280b9039e031c6ae8b190a3e147406584df0b0506de22681b7031f1ddc33e842303fe08040bc844d00be063c58441b78402017c58483bd0fb207fc56a83e7040627fc0bc80a90d8207d43d8894d12b24c14268836906ea2bec4e3875101e619143e441af8402017c58481ff15aa0f9c10189ff040a26bc0bc80a90d8207d433886670a5214bc1cb89fb0dc61b7c2268165035e1ec44ac84d106e20dd457181b58d4a271a0d7c1790cfa07fc10084230eee063e3bd80f78f7a03ca02fc17900be05cc0c781af01ee07fc10083e901e607fc4c1867d08464aac3de41af840a07fc0bc805f02e626ec05482010fba1f644fd8b790dbe1b845b480b3011e31ca0c7c20503fe05e402f8173137602a433e820108460b1416682cb13f61b5c370818f11fe1ef20c7c20503fe05e402f817313760b344fd80a904020b1416586e316d2023c3708c93089a285c36080cf0b46255c17b887681ef) (ReplayFast.packedGroup 6 0x11fc51743c5862a153202ec6b900b901260168048877b0ff434441f983f607e21ddc0210de90ee61c586c4876f09ac5f64397887a2fea1c7c3f717a50e2621e842486eb12245c84371970a08da0d9c3c903650576298815c82b31c3c0ac434189be235218cc01312850c5e159823285b70b6c40442f5971608da124c2ad049106e600f81b8859b1adc48d42cb8e3a22c2164c37b0fa90b161688690857f1af45cf42a98d7621ba140c3ab178d091e22188b8848b186c45542138d7e12ea079c10d01e505261ff81488417101c62441f5947e30d20f5c5430e4907461c486c6836f1afc139406b8ba201aa0c7c71d14d105ee38e8a4a814f18a405341798c5e0f720bbc399063e0c020bac00f00de042c0b4c38502d105c61ed81678c4e1eea0b2c6bd17350576299846082b315ec2af800903cd04fe210842f06c503ee1cc8a9081f3181433a860281ef0d8411b40f38e2e0d6418140cf8e221d0a063c6210f3503061e8878f0f3502a6012829b043d017e217842918b5011e32587bc808719f40ff8201084602a40bc804701e6010c3de86b511fd010e0ff820102f2011c079805f008606040bd80a912ee0c5a023c0c102f2017c021817b03fe080c100818113d20dd42de820513521f6c05486c103ea1dfc31c83e9008e2b6c30683bd0f62255c4ac890709a214a429782c5159a2b5c37182ca808f010c1f4805f018205e40bd81ff040608040c089e906ea08144d487db01521b040fa80470c162b3436f86e515ae0b2c1dc813e808f02a40bc805f008605ec0c0804707d218e43bf80c103fe080c10089e90b7a1f6c2ee4047840208140ff89a90a5214bc56686df15ad010e06087db00be05e4054820503fe07d410089f50b7a0dd40638ae1008605d430789b30cde03cc31c80f100be07fc10081790152031c570804302ea19bc0798639040a26cc307871f018227d42de87db03ea011c294890712723132023c05f02f2010c0ba81ff040202a40638ae10cde03cc31c82051366183c06089f506ea16f43ed86c116a6011c06786e305960f1404685ec819f07fc10289b303ea2d7429780ce81974c5441b404783fe2d4410289b30b7a1f6c02680cb1665010e05480c715c205e402f89f5040a07fc10089ab159205fc07b804f008e010c57f80f90c1618242ed8b01145e07ac58240f980be05e40ff8201159208144d589f50152031c570866f01e60fcc31d871f01820dd42de87db03ea03e407d89391276241c26885290a5e2c0458586e30dbe059207dc5bd189903e61008205135605e402f89f501ee013c57f804d15be0b343538b0a81ef07fc10081790152031c570866f01e6017c564863b040a26ac38f80c113ea0dd42de87db0d8207d407b80f9161603ec20882c515ca1b8c3708b010a4624da07dc20103ea27d410289ab03fe2b2431d80f916160fcc0b3852902b21ccc58040f9859a14bc0b340f782f202a40638ae100be176c6a040c78402017c0bc80c702ea05fc4fa80a908561a1407d860d0c1618242eb893716022c143cd86d902e202a40bc805f01f6183449b80c702ea080410289ab01ee2c2c29782cd12f203044fa83750b7a1b040ff80f9039e057441d8317123e03cc378870082e308045808979040a26ac027804700862bfc517869908ae1c646f840f9840a08044d5852f059a03e40308b6c81f70814100805f02f2031c0ba89ab01ee2c2c31d80c113ea16f43ed80a90d8207d42da40f78402017c0bc80c702ea18ec06089f50b7a1f6c054867d03fe07d4211817702e22b7c0db8673120e0c644ab818f15ca03ec58086df03a203dc49b418f82ee0804360843108561b8449b88ad0ae62bc207dc205040226ac162809101f6013c0c741d182ee1b0410086e30dbe05943d88936836f017c0bc80c702ea08040b88adf040a26ac296818f8d4e2bfa0b8c0a902f2017c0ba8177040a08044d5863b018227d41ba85bd0fb619f40ff81f5084605c42948b010dbe24dc0c780f78eee1de407b418f82ea080410289ab03ea27d431d817702e214a458086df126e1b8c0b2804d05921b040ac87b103a2254c153815c82ef0804306860b126e1b7c5804171809a0b240b3c1770ce60c6407c4159840a08044d586c103ea199c2948b010dc61b7c0b2893709a225643d840c7818205e402f89f506ea02a4345820503fe080434289b31592031c599804d02e203cc0b381590a5214bc5a98b5d0dc61b7c165879f078a023466e84d509de162c5ab417183fe031c59982051366030402f8179015219f421181710a5214bc5a98b5d0f7a1b5436f88fe82e327d40ff8205136601341008ac90c1e25fc1ba85bd0fb61b040fa842b0d0a15544ac86730bc2168c49b89650f35031e02f81ff04022b243078205136603040bc89f506ea16f43ed80a90d8207d406380f30c7203c40658b5082cf05e402f81ff040203cc0ac86391592183c06089f50b7a1f6c05486c103ea10ac342890712ae168c0b8893682b310ac34287770f363212065c1ff040a26cc0fa86a7019503c6027852d019f155433940c783fe25fc06380a8819716d45ae40c78cfa108c2c040c180be05e405486c1040a07fc0fa8201040603040ba860f02f626cc5058b5f018e1aa43528b510aea2d742dd87dd103a248c4b1890706d218e42058972818f017c0bc80c102ea07fc0bd8b5f0152))) (q (ReplayFast.packedGroup 6 0x2b8e7e18d9915c3144c5fc4adf8ebe2b762008bb495b7133c5694ad99a7a12f425d84bf0eee2b4c7924ad7892a2b562cd847a95a709ec48544978b36125a207cc390a26103a568d067022a422a563c0810bca49da31ac0810c6926ae4d58115158d2b3e28391829597131431e4a9d8102140c4568a9c9593043480d4ac79356043c80a45d98b261762562d067022240c2560cac10226043c8544ac1a206042c85b4a89a166042c87e4a87a026043c82c4a858a0612b24a1c943202522ce45982ee94ff164c4604a77a0b2044c8144a698d36481a531c503100d22be28188c886cf0d9c4574a53a116043c80d4a4ba062044c8454a49a022043c8234a37a12a043c80f4a1b8226411a50bd095022640d24d7c9af0226043c8564a0ba53a18ba4c5ca071316043c8074a0782de044c4c549ffa062042c80d463d8102179431e89fb8ad62f024fac0390afe140c46883a293d31a6c7ba49e78d36423a4eec69b2305273e40a886693971a6c92346e1945e1fec37049c780f6265a4ddc69b220d26ce2b5846c935f43c4085913c93574074086906893174074085903292ff3c7c0878f0e92f7195c0f7497984f6498a4bbc939022a40aa4b9c69b2041259634d91d892c715ac455495d8ad630da4adc4cf00f2265a238c0790ff511b6238846d188525661ec827092af3c8400d907892ab133c03c8a2e92a715ac84f494f8ad63c924a6c0770ff5250e0859028927701e43fb4939a0d204448194937a0ee04548314925831a21244474923854213fc40349218d3644aa48fc69b206d246e34d914692331a7c82f4917803a40fa486c01d2079241e00e904c91e31a6c89f48ed8d3647ca399c7a70e65235601c8a4891730cf417748b393ce2222458c39315f122b601c857e9157408c086906e914f03f405648a38f522a92450d015021640aa44cc2591085225680888818216409a0aac155026521ee811810b207116562ca89da90f340d4085901e90ef042c81b4875856a2dfc43e486f856a03da415c69f0d3646a2307c56b0c1d18ee2b5863a80df01bc1dfc06d08fe08e4415419791c64a44980817d82fa04d2051c009097612e41df8537020e152421481970145210e1b08234877f002442180b1015e0f641df486384b22ae242fd1790d3a4542429c69b21452146257819d01bd210e00484bb032e02ba41dc891129520e63d48be4906f00f42c985869047120c2b586118c22114a0b4c0fd001205a240fc3ad04e10f162f280810789207604085e50b022a72407c593119105a60dc816900e1202633a86810a2d201634d909690071a6c92a480186ae21f23f3c0151cf91f8e2b590868fbf1a6c83d47dd8d3648623edc44d050d1f5e3e990428fab12f425c85d5097e28123e9c69b20950c5601e8315186d188e53f88b4877f0efc055862281470efc05186238c4612ea3e5c5c10b051f2633a867f0b5518b605680b10c5a0efa3e1c28725c21a2c2d544f189e20b023d9c91725a51ec632188cf121a2ee214ecc5104b208cc11a875305391eb6321929d0f3f29dc2294791884a0b0428684b88eff16342b7477b898a296a171cffd0ad63fda081c1030a390b7616e82e301611de67e9856b1f9d1dde28884248ecf02b44ae80b48ecb002424c80728ccf139c3338b808eb3080410280ac8ea3223c942474f8796063a3a4c03d0fed1d1e12982868e770d5c11846678c92199c340851e8e730f4c1e58b3a8e6f1ea43c3473384221b4c43a886284532244114472d87fa012a392c92117791c8652b82ec8e0b1a6c7d94701890628ba370c8d108d212a236fc4050eb91b76159823689b70fd4143442589b6109236dc25904691b5e1fa86d6892f125c23d46d98f220f443cd46d787ee08da363c6c7050d1b5633a86770b151b1e1a6825504691b1645d84528d4b3ebc7d985011f591a8e0958125140d19ce20181f2853b11d414e86728d230024056468985aa041a320c6411f2d19ce23a8a250d6519c61e680b28cdf083c5db88648cdb10143de429d85ae1aca14bc29d052e0a1a333c649033214dc28f46658f861d72304c1150c111976189860c8cb709d41c58b3a8c8b21a444886128c1b007452f84c51176183443d464186263e2231fc3130c2518ee4a884528c1b22443064639929e1cb231ac5e5095517762ee862f90ce186644786138c1a083a308c8b7253630da307c313003a152c47488e110c249c410886c913b51776321929d0bb9183611c8ab905d5182e34d8f948c130d5c18146058ade126462882590a1a08cc11a8b290ea61aca301c25900e517ce3d488ca8bdb23ac45d85dd8a9611ac22945d7807616022e8c75b18521d7a2dec3ad1265167624a859d08f516d634e8f948b671a747f845a39f0e1a747e145898c3a189425d45878b0223ac460458181021fea2bac5e5177915ce13a8be28aa713fc62842a98be60aa42a984bc8a5322ec29444d589aa0baa2b7c49908f515562f28081250514be46884aa8a532b74229422984520baa291c3130fbd14261d588ec89cb162433f858689ab0cd43af44d18b1a0cd43b2875e890f12fc4ed448585de1e2419a87c30ec5115e27f8746889b0a3c0b2442589ca0b0220cc5ff0085105618984138726179c95044118ad63e5a205c5d50815103e5d484bc881b298c3b4440b897e12ea1f9c1ad04ea02d21f4c4bf07bb) (q (ReplayFast.packedGroup 6 0x2e145e48a548a2b0e4c17742f392b6150c28a9045207a13140408acb123a2ec443e8a31209a0bcc2b28cac8a2b150c57a86bd12b6145400b8c5b176221f419a8ccf0bce331466984c5158e233494d88c10b1a31cc1c989e099a712647564ccf84b23aca62dd15316123a9228ac16f18b60ad443e851525a6052407145158a862bd435e8cc50d26145423a8cc790fa2ec41ae87bd0d521d6a662c91d2089316e4ad854322a630a448e8c111d4a11d46284b3988ea12ca57ac95b0a86003434c887522a62b2c385915a92b7150c57a8b3918b6256a660d025021a41c24adc69d12b621de43b902092b71a7457f86bf001a3e5469c807d006e3054791801b12b625543fd856b08fe23ac851847b11a6163462a90a4997b17541094c5b95ea2ce434e803b0d7e2bfc7ca85430d82003469c8c5b182a0a8c00b8f23214615ac5a84cb9822240da653c54516cd31fe3b68742838307042a44c4f84720a841164b39989e2ce434e887696732ce434e9020989f1b0465584c50102313c34e8c5a95932b248334b3998fe329c0888b38994f329c5a24c938e2e045a63fc543023232ac34e8cb51972131457a85430d82002469c90a518b6178c00b8c4f192601ec4df8f951e4631fc8514cb98a8a248a65ac00d255532ce838811120751bfe18486ff0459124e5bd8009092e124a54ac50b23dd25be1918a9512de088a656c6a9019d32ae34e908e994f1a74360908f1852316a4adc01b12b5328e145822294f701fc53d910893c30bbc948888f0b1a233c4f092d298e715bc7534b478e161db43ad4a79968e40fa357c6bd04e5150e53c800919461abc6398543194e29da639c0091955150e3578543194629e4004811903a231cc00b905900121114537824f18660a8410f86850d1e240c67f8807181e13fc5b54c7182de0464491c2e5022d1abe2a18ca314f21b040048a4922aa13c40388eaf002e363c57f82f517f2248c7df4543994629e4360800918e2150c49c84f114ee0b9444b4543994629e400485430d5e32ae5438ca79a6230ca357c009023230a40e88c728a87328c53c86c1001229248aa8c291d5e01c624c825904661abc03885431651328e53c8b9a83a3097c24c81d10ec9327e2f484aa98e331c48bf4c9380fe00dc52d4c898012093c11a82f30441321e3b6822302e31d0c0b88740990b12443844c7f971e0a2c5e6825b044631ee1938c79850e2a4463ac3a704d931ce64e8c331d7531c670b8c33237131b601d8b8498d71a748aa4c69873a3186147826c96ef15bc24c8b7690831aec4204c498e36142a5e4c49918d107460e886b0970f1a7453b4a798f8229e244bc24f1866088410f84fb0d1e10c41968a8b0c6d09365e48b87049a225c11a822105a20ff462c828694f3044c0048a79204e343c6198a7702262d1253cc10f0d8200246248a492036342c262808118662a1c6278a791ce5313e00b803114b531263608c49189e005c62dc009209629e47434c4f98921b04004904b211e29e4262808114ba3a1a624cc49002e1b040048c4f14f2320c619869d1cf1313e73b849918d62c82624cc49189b16846084c49801241146968c33187b1a7482b4a45898a02045224c3394de093c1108c33043d30d60c6812705dd30c6200836295bb1d7c3ad8add25a530a600b802f1709307660a828b0eb121d6504887497c714141d14b7796ee06e25dfcbe3177d306e016857e977f2efc346415182a203dc5f1868d0cae2c9a60cc6bd237d304626280811405302661c8fd4980f142c92a4c0589fe12fc5b54bfb806e2d425f9c69d24512fb62f28081098a188a5f3c69d21cd2286450810d0222403a5f2c27501d52f8e346815101b603da5edd011021a40fa5e9c4bf04252f2e2028bb486cf062c1b382ec977f2efc07b4bc7805a3a3a5e1c10f204105461b085a902a206ba5e0c38b05dd2efe1b085a9035e14445938151846a01ac0a84bbb806e15fa5dbc33d13112ea600d8f3e97430cf452c4b9f805e1dea50dc7671ee513c650d910289d313a42784b9b8d3a425a5b3c119022d124e07e8169015e124c5b34b9990d2224431f4b9784722f0a5c8c4bf03292e3684b8113206d266e4cd8bb8971713143d847398e7231641944b0d846a08cc19a8b0c97131a748f94b8581021dea5bfc5150a1e0b025bdc5a70a2a4b4a5bcc50524512dde2e3816896eb13145584b6f88fe24725b6c12d05d5249649282ee96cf0704160417582ea01c2311c62308a92d8e5df89fa96bf17945af4b618bca02043fd8b5f91d62344392c8c10b1a1c925aec5f909751b1e15686c696b70cf48d84b5780f23c225aac69d22a51b1e15986c696a700bc730493f927e08d25a8c4cf00ee265a5a7c03b132d2d367c78acb1f2d2c7658e902e96932e341374b478222409a5a2c69d206d2ce634e906c853b0a742b74b358d3a4142599c69d22992c8e8cc869d23d52c8634e903c963f00d45ca4b1d822241924b7c27512dd2c560c68b1382560bba587c84703192c36150843a96171a748514b0989322472558c07f15612c1e25e877709752c160e78da28817102c22a4b038a8a04645744b019206103a57fc51312062fe257dc8eb11761e7a57ccad70eee028a570cae30d3a2b8257bd03d15eb1a748254af18c864a74577c9db0817102c2a64ae982de045a572c0350afd2b866bd8ae11f71) (ReplayFast.packedGroup 6 0xa1a19fc2170ab208a413b82799f2221d45c38b8c84ef1314179801d1561085e19f86bf140627942ac86bd2126423c34e9057072634ac69782f3003a1b0400485a100e211ec9698e8108fe333c84883130f524a14322888f110e22ec495894b13de21845dc84530e521cdc3c18217041e132c266856d0bc21f1c13c827706e61482501c33f13ca0bcc00e8c4c867f27942ac8229067e1afc35e9241247a1a748dc839302de0464179801d0d8200240388ee5005e280c7fb807d039e1fac0038b0d030a218411c8253035a49f413a827b1435280e35e86bf16f62ec443e8239066a0d7417781ef110e12cc4308ccf041e0c4c91f433f93ca1af42ac822905e60074360800d001213146368081170a30a45c58035111e244c4a48a03067e471c0388ef094071a4c60391c320060e4c4b8c97110f9279635e86bf0d2608a4179801d14962e3426289e50226168423d8a0300fe3e0c5bd8cc7170d27961148b8d170e08a435f8a4b0ab2046417281171a621314179801d0d82002403884371d0600bc52d807f00f63e4478f860f856a2ec443e8c6904a60d74143460d8a264b4a2f9cbc3212d15661148559150e183400686990e2a2e6a2acc2290ab2294c3068a07001a1a6438a85f28ab3183400686990452262c179801d098a02046088b8b0ab2223c48989491316003484b833f2556183a306c22913160bcc00e86bf0d7a294c262808118222e2c447891312921834307833f810217a41c984ab05da0bbc3c38789119a0c2c1f786f1108e1b3c0c5827b04ee0cfa307c5a10b5243da306c0810d26007485285e90726188c1768787250a159418487a70e8a428a2a1c07d006a073c2a187f28a531afc84742298c1a08a222bc80708ae0632114c2f3003a003434c870b0452183c00686990e260bcc4f2856b062614a4209906093cb183c669800d0d321c2c2a290910e16417c0b785f28c1f003434c870b05e600744f28229961615ac189860f0b1a11ec23f84530f8a08a445d49e5801a1a64385871305e627942538cdd15b215ac18987a915e224a45524ad9801a1a6438582f3003a417c57f8cdf18ba1444286800d0d321c2c360800920723e5c69e8ad899bf003434c870b05e62bfc20886c1001240e469e8bf90a22143456ccad700e20b0474485ef15b1337682b90910ad614a24f2d0a70ad614a483044a78bc6129a306c60d0d260e5465584a70bc61a744f2452985e60074189860f0c8a16342944cdb8612191266bc5e707262c3e03e8035039e2c3c3f94cd38bca129a306c6930c1a334c1ca905699a71a4c179801d0d82003435f850b2126335c62e8ccf19a6424266bc6bf0d260b9417982070aca15ac8488743886e1d0a669c3130f5219144958aa48c1b1a4c00684a70bc6183428590608c1b129c2f1869305e60074360800d19a63174306831319ad334e25385e30d261b04006856b19a6335e2858ccf214d334e2b58565094e178c262869305e60074006847908fe2ee445d850b0c8a0c2463f90a693cb1a4c006850b2149129e26282f3003a279427f84a7118e2334938929b08a229d42a749e588f24b4c23f858d13ca2ee2667c69318b61db423a8adf95be1d6a662c5131f291cce184873298b71db432f86b105c228923a1c76d0e861cfc1eb8328977f042c5df48b5916a41425edd021021a41b24adcdb5182a3d2249dc01b12752206088902886cf32e483642f392b60bcc1b3903c8be71c5c62d42f385e617ca2a1c83102690bce440816f0a86151408c82f319260e522f9c54305e60d9c440839517b60034955870b209e41342f383930ad617ca656c393174d31ee21280a297a717545e9488185e60d9c813888115fe345417a8bf9055a0acc286851103e610dc56b82870582070e1ce81c30bde069a4b7cceb182a3c0a2a4c6290a910d9e2a182f312b60e5438b8c1f15fe1afc4b7836702de151408b8d1b1f0e39e460a802d002e3c544aa847f035d31ce3b683350cc9316e5df811694f3323c60a8e4e92df0d9c35f8aff1286003468d8f87182a00d478a801b16a215ac151905e8e63074473c43678d820024619824f086a1a3c21582210e121cc41ca42f385e60d9c3608009186629bc127868f0cfa282459482350d5a14743a992d2877339cc0858e7486cf150c4ad82f307720d9c45ac10d20250d9e2a1895b05e60ee44a1800d0a86256c17988b5098a02045658ac7123a28c446388cd08fe15a49388847111a4144228801b06ce0e4c82f81d720c122d682b80091a5a30ca1dcca790772131400488b5022240a40408acb158e28c482f88c70aca4b3c4b748b5898a046458181d1116a15942b5905f2052346c73c8017005e296c03f807b1f0e3c54385876d05162e3c5e6874304b631ea45ac00d1462000c22a8c5d116a13fc95784a70bc64aac8304a798772415a4f0c3b30085093651f824c89ef01fc03d8f0287731b040048c89112d0d9e04085e506ce2782179c2f3208a22542628543088a2b1c48e88c708fe49c4228849914a90bce179895b0a861b040048445208a40f426283b900e23e1403f803514aa296a1dcca79208a15140048875056a2ec443e8a090d7a0cd41bc904f0bc627841c5826d00e2094c5bd835d0f7a0a1c14783db09ee0ee407c819d0bf627f4340810895eb1c2c63f42f38232256c004844505e6411481e8f85006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4641728117211a34d42f186c500f601fc7908f93086e183a362c02f06ca29842c687b28be715ac3cf43b98d3a41821afc94920b50a6e1728071001a00242f9801b003a005c1af8a4912fe28dc14d80a918ae2f3c36282a3077206bc741832d00d230fa362c07106be1ae451b43b983a23a5a1afc77d0be60d7c00686990e261c2c001801b003a005c1dc81af002e1b123bec5f30006006c00e8017001a0d7c34c87130e160ee400b801d0d3a196e82581d11d0d0ee61dc877d0ad6091432d88a120c109161c985e70826311c6d1830d11ca23ac422889103160bbc1f68343113a0bdc12288ca8efb002482f904d049a3a221dcc009112a0ee4126894286bf17cc00b8a1b06be248c0d786c58d3a1264743465b8012413c865824d1d3517ce32d88a10d8a2a1c34e85f28de7493434e91c08cb71b1432d8071001a43c44d590f70d721a6415190f506261bcc1c99285111e221c445888d10c211bc108820f04ea08e43be90eb16023e9403e87f3006e00b48618e97046a1d5c2b7477d8bd202043d88787097e1e9c37646f393161b1632d800d11561a64389870b0efa21ec0d788a108fe1b1420a8b0b0de51b1623f8939148a2c04362493988fe1bca43dc9230ef910562b584148efb003445586990e161c4c32d877d0216228449c90288efb24e44ff9025202621ec2b5831315e21914447892911d60bb4552877d0a9927fe812901313fe21ec2f1856b0626282c2a648ab80e21a4c5038a1b14a61a340d785a908fe288c35b8adf0eda22aa511ca1b140e288a54ac69d21490d7e529868d114216a450d8a070d7e0d7a529ca1b124705bc4914a3b8eda2b72508c5e30a9e20fc47292af0df212b24a4c69d2139196e038865b129242546988a0314912526038865b0d72425243cc69d2499196e4a481af08fe1a3427f865b00e2003451d86990e261c2c43c8b01127222ac362863b14a51b168538f990ad62eec36248ab92a642846208c4690f301c443c8a11115634b45019044915722ac529d04d1a7a280a522d0931156429a508c07110f2042c44a8d0f140521e64a98879148a311c47292af1421291692288ab24ad28ee34983951292281c0d7847f0d1a286c511c6b900e2003484681c31156427a50dc6b900e221e2508d0a110b24232503c693001a142a501c009051a2f524f2c69d21e526ae006841692930b94574894892ef2dbc45549498cb624e634e88768f03163418484d48cb7196c3c0893912922a1c0d7847f0b521a34006835f0d7e1a6438586f3a0c2417c31dc5e70c750d7e27f800d06be1a6438586f286bf13fc34986f30eda1d7c3ad835f176925263c0894292731e041728ae9128522ae2b58c4113f51e0617288a115d21e0220cc4230d0a10ac1d9841886e31adc160837109c60ab41598213050e188414886ec9143042c0a8488189c617bc10947c78bc61e0e03f8a9e8f03342c0048c3311291ca62f291be8de7418482b905f0bce2d8a378c5e309fe288a32dc2e500e2003438986990d6a196c0b7905b00e2054400490b91aa630ca32dc0710cb6042c0a891128cb7002485c8897218915b6861810d233515662b9820c8997467c5dd8fdc88af19443de440f86c20d5c08b42f391762344522427790d2224451d42278d3a48f210bc869112208440f6c65b05d9072e3b68c7f0e82189c2c141c3999e0a8a038c2f3038601c42a28113022a26ac4bb81cb20da2cd435f8d1f081e115c7c441cb838601c42a2811312ee0bcc00e8c4d15a101c603881cb173641620e5c4cb0396003496c41cb899609dc00686990386085c03881cb05e6007436082270d3a2c0408c816f1b4a3f245fc81cf09fe1434288880703da0a8437986fb036e2ebc137871307662a2c6068b7c844f132c13b8b010386085c03881cb05e6007482e8de11fba00ec5fc807d09fe001c40388610542089c5a44277842e334c03882768997085c66980710d7e09de61e908e839701c40e188b50d3a2f6a038c21703860bcc0388875039626ac7c8827708ae2b420e5c07103921c5c0e54457803a01f401a81cf0fde1fac0038b0d108a218411c927d04ea09bc13882a10716115a0e5c1cb02322ba410b41cb80e2072438b81c3042e01c45ed81c319a62b240e482f3003a2efc389870b21ae22ac4b185e70f522844465891312920e2c3c082710de2072a038c21703861b0400486bf099626ac5688c2900e1132e35f869303860bcc00e8cd31592132c1ab8235046e21f411c826b1f1e0c0403e8035099b0c2493344cb83861afc6698ac902321af434982f3003a1b040068a9509963f6457288eb18aa311c2c6856b25a6333c83744cb801a1a4c66986bf152a179c35e816f056a2ec443e8b7b04720d740f784b309964a7462a858d198e11ea265c6bd0d7e0bcc3608867129249f413a826d199e0e2c39b91ec80e301c474141298252063210bc1c3042e129c0e1869d06cd129e4409050842f070c17988a1042e21d419f8035003a09dc562822512721b0456c856b18ba2d4400686990e2e002468f8f1700e22be210bc1c312721afc35e8216867f3e240888f82842f2b142538cb28387003410b86990e2a070a114c69d2371070e2ac8c71001a085c34c871504522e345c38229067e292c2ac82170232003434c8ad7086e2bfc6988c9317f20dc42868511055a0acc16081f30386) (ReplayFast.packedGroup 6 0x1a742b2894b20a929162b28bec92971db463f873f06121e9c322894b0f0d28de15a8baf146d199e333876894471b0409d8a0302e604ec511800d02761ae451dc2a3210d28de3f4887d07ea0eca511c41520c9286635b87089407349c82189392105258e1519234920f1a6c1b3417784be02a20b9c2e5027605cc58e869b197105ce3928a030d3e1a6c82e908f0e2e003434c86b9140604442a2872501f204341728357100205cc11b856b054209ac15682b300860c0462c828702ee0c844b1909f169a241c5314a03801a1c5c392810d0276406483f90850d3a1a6482a86b9100232248418f8d2086131401a801d0aa905ce2a280f90e2e11141ab8801046e09ac15682b300860c048c08c59050e0c841ea84e502e6179c45ac5e50d364922450d2210d3a46b20b9cb71182e05cc58d47258e2e0e52378c2591761132e2f39224894f17fc109413b8a8a04ea206c01b00f2074219fc07f00ee3d5a0e8c7fb132e23ac25f8cbd0a9904ee0518071001a0cfc001813b02221c5c1ca86990d72280c392908c82770cfc00e801b014604ec81f893903a21034661433f867e05bc0068a230d721a6438b82a30146129c3788b67001a4aac66088b512c62b246238aff11d61a7426546f182de003435c86990e2e228408b44a7867e003451186b90d321c5c15192ab0146020437884a716be25dc2c0803b23411bc60518a23001a1ae415186990e2e0cfc04092ab10ea129c5af897715ca3f7a253ccc112c61bc219fca2301460cfa1b8c6b905220e74138433f801a1ae434c871705464aac659906f0ad6317419f8ac50a1a14441b3869d094e2b5c21b8d1f06e10cfe378807f067e21d450c4a238146281c38b8395144601c4501908d01022d7c51b8aeb20b528de1ab887d15ca3e4a511c11100e240d2503c0a3140d1c960389035123a1c9424c8e84944315ac378413b803a005c09d49238d6e248a50dc70b147528661b3869d094d282e5cb88e0940f01c483547258bca005c0178a610b024abc4758724827701c48b3813b1d95280e835810d203d27fe03f87f69103139c376476583ae494239ac3930c1d1cc600e856b17322bea2bfc017005a15fc57d443b839e10ea162c4c71e990746222800d00121ae449c828d058a1a64342868f04461d6427a87350dd904ee0e8856f04be04ec3b244f1806a1fea0e5c70b03950dae35c82a2858b002449c828d085610c41b5429b801230cc537824f0d1e087c162863684f31a747794195810201f47fb40a3853604641728ae904f227fc0ca8d31171a028c7418b87092e2fe4288850d0e61028e13c819513fe1adc5808f91008213c403b86b701463c7a278c19513fe34c449c84f1003a2202488c017122127fe0ca80712129262e34e8eec9287073c0c649398d72280a32dc4c714b509e632d81950536046413c801d002e13c40e88e8284f30654525819500e2285c35c888100fe09e2440c19500e2285c00686b9054642646988a0309e20c4c14d8119001222047418b8d0d3a2f2453b4881805e27bc43dd263111e28623abc5e5144218d2398c2f506e2109c363465b98e20a6a307c03b17411486377863489d300bc53087f306ca21144468b148927179436241958536196c0ca435fa27601fc7da419595ae003429086990e161114272829b02320b9408b80710c1e0654580835f140e220450d869d14150d7e5808ad7023200ec01a8a0b19c227fa0cac4e9001a1a64385811905ca01c449c81950e62250c4c58e8110f642442b781d1067a15ac3ab80a1208a0c4c5eb4195801a1a6438584e912722b5c08c835f0926065434e887a832b124c03d81950d3a07fc10289fd1a3524e608c8009127200ec43d86f10ad63a245e4905e8de31bc462e4a0b80e200247428bc920b5183e56b829b02320b9408b800d0a421a643858041005e183c5808a071416286e4ff89b902ae1da2505cb0100e234d44a98f9318ba01dc2888c7b1e41281e03887fb15f615ac4a98d3d13ff248c5fb460f853600bc290811905ca045c274800d0d321c2c03889390c1e1cc44a1898b1a5a42442b58afb112224cc60a838b250a41124c5c5e300fe3e5c4df8293172224ca4a1c9431f1e01dc78e494380f601fc77e460f8a42183c84788751879183e00685210d321c2c14d811905ca045c274802f12722dec56b800900f6250c3078195040208146588293015906565bd800d0d321c2c0ca8afb0d3a280c43a903d20be25fe1898276832b06544a7494380e2427469c8f23032b0a4c0ca8932927322543fd9091125b15ac57d44e995ae003434c870b0e26046403890a11a82429c2b58c5d1246424c57d84e914621fec2638035005e3c9c7cc8b771d1513a66a0807b00fe3c9c7cc829312662dec0cac4e90329248e28685110582138c2f784ba91032c04743909d1a723e5424b807711022fe479185110f21124e7438d39211e124c03d8f229157131c51848958bc61b163fd86c48147139c05147318e624232290c29b0a42196e00e80170cb521ee74087b3a0ae1e7e24c877d8ade0964358875304691b161b288d112591486362829b0d720d7e08c807100123a145e4835e89831304290449396f6125c27484928e6301fc7c9465b8232196c34e877d0e6240f23bec009179239dc6418c328d8b1ae43498071140e42841ca909d0c1f01c414d869d20b6)) (q (ReplayFast.packedGroup 6 0x30606085650ad606241dc81c3244a3894925843f0e161db41518c7f14a610dc12283d706ba0a1c129823305ae18da0e1c4412112429c38582a318fe294c35b83d703861eec616862b096d0626060856b0aca179c1c98189212219063858c7f14a60c243d382ed10761e1a0c4c3c303111046220800e878711041c985e702de0b9403083950d7e28dc385800f00222c3c208418987261a742f3856502320b940c4858d07861c2c3b68c7f0ebe1d6c1bb8c30878715ac2a291b50ade18347608779002e01f427441898726179c2b585450a9e03bc41f88e511d60cf423788910f0e0bb437c86fb0f4e0c245d380bd0ef22bfc8da40c1818206241e180ed21250f0e07683c28b1f45f40fa8ee287871104030866905ca1afc0b78a371f3204b603e803503a103b62c8858f0bce0e4c62384131196239447088eb0fb20f0c422927111220bbc096812b08e203b20c4c0c1031230f2302c69d22b9062634e84410b1a1afc1518189236e37248e8856f1d8600bc2068f530c0a30548ae4605803a0c4c10b8afa831316442c785e70726311c20988cb11ca238447587d907862114938889105de04b4095840d01db368c0c480030c361154229852501d904ee8db917d0a4648e2060c54b11ca11bc34e80c10882002c21f8697235a48947008c330c09030609d80c10c82093c2bf90928c831904349854b11ca11bc84986058bce0e4c077878918e61812320c54b11d6239423782a3112218148c2924b003a4a14572838b0fd23ffa302c5e7072603bc3c483350df21bec43e8ba71ffa10547de40c18182093c2bf86bf086e29bc6a083b7184d15fe55c80ee81831afc2a588e508de05bc17282a30d32030451b86410e8645f418886050afe3aca3a1c5e707261e2437c86fb174e3f1439b8fc08c83152c47582e5003a085c57286408183152c0b782e5018228dc3a1887700fa00d40e7840d11623d0a43bc8eb11222394422816f05ca0c4478085e7072601e461a840c8e87152c475889111ca211400e8595042e2b9425f83131e1a084c8068079081a1754442413b8e861a7482b869d0d7e21dc10388830036005c09d8be114f1220e2a588eb1122239442288d715ca12fc10985d5110601e4267840d239622161c98c349107081c4b78c39027521de0b786b70a9623ac44882e5051a09c4137838b07ee0bb41d9830907a2088c3768011097e235a3a1c69d0e8646fc8a985e70726104c20a88cb061246f43d380bd8e1602f23a1c69d0a962394237816f0a8a21dc303859508fe12fc44187430eda197c62d82a30d620b8450c86810cf217fc25b47438d3a1afc3a148838d6e0a8c3a148778d3a457442f85e707261e2437c86fb174e2b823a1c54b11d600742ca8ae5097e1d0c20a8c09236d1d0e8da8c391fa51b2635e87b505261bb2361c10d203119b660e8f688cc71a7c4ad465d8d7a307231dcfbd0de23ab230bca09056a1fa45d8826f0752095c5984607803a310a294c6bb16b90ae634d91ba849b20c40c0c1810269065e01e8593032e153a09dd1511b5e30547a34061996a0184186813b211201860308017003a04ec15c8009208639fc126846b20a90ae6004869f0d3641748258c33049a32920fdc35d057208da097c1f703f604ba28dc5e309a5120635c869d245d11b67a8915b18ae472214dca49236905ce29d8172848b1a4c07ac2370eba1d7c328866c80c303d4030848101ea0184483824501ea1a7c552869b0d7e1ae42c98693213a423c2f184c509a6153c2ec856511d6428c63f829b06121914825424580c2091424080f4848b146c122800d08da0a8c07a869b0012412c851824d1866208c652451b80c2241c07a424581ea018412284818d3621da122c0f5001a0a8c34d8245214511b607a8aa50d3e03d21f7c6b102e70b8438440f58276018458e80f520860fbc09d846d20aa05cc004889687df1b0450140f5827611b482a83ef0276420c0b980f50d261afc83f85e30902421c2698565040e1d0a269c95114bd12062b5865c87df1ae407ac13b001a0a8c843856b173203d41f7446d827611ae34e908487df23ac2a685e320fd0c4651b8fc681eb15ac5cc827680c303d4030830d8d364292167cfc70a0e464a155c03d0b2622d41b24277917623ac577424592ba0c4c13b88ea848705bc5728a371fe903d6030813b211101860b98a2300c22c0c34d8bda80c3018407a8a9f1446003434d904b05360a8a030c243153e0894030800300360aac2b5824480c3090c07a8a9f044a0e4c51185e7055615ac31d8c47082611b423588e311c223ac186831101de20fc9388471115a0182155c8531445090e0b78173194d03d607a8a23153e105442985e707260074006869b05461c2c4a58a450a5103d6511841510a61a6c006836b213901861f783930bce232c3ec845308aa0d0c34d846d0906120430b889d113628a444283c500c22364303888312be03d4269824305564b7436486c30cc60b3c28d4a9f953e288c552c69b20b92a7e34f8a22950f1a6c8dd8a778e160e52238c01b08e1030644089330ed2188406048818d7e0a4c4404a538e161db439f4a4b96b64392511ca23027600246939043210a30cc34e9054949345ec7078c32947704ac62a4a2382e6288c09d9064944704ec5119083082a04ec84390850e160e4c00e85e7001a28ec35f907f17da) (q (ReplayFast.packedGroup 6 0xd412c8bb11fe504a69188edd0ad609641e28bb10cc902a63899175086e1ad415f80a91dc232542b587790fb60f12054c00b04b208cc3638203040a01b2000c0ed0e260304094801700021db409d80a902ee13145638757119a1594446929b18fe1e04460417782ee19b475e4177887e2e0a054c713067a02a42f2833d014a1ed43368278827704ec19e905482771c4c2f280a50f6a420c054c4c5158e1d5c4668565111a28b463f40a594a602f42b283090149000607686f70252005c00e801b018200048da8f4722a23adc565825f015246c2000c33d002e007400d8011000203b406085d1159627ec47188eb10da224417582ef06120e2c24086af04e20a84116823904423cec1499176825303b437b8119018203b4094813b0eda1c4c1728587078a16342b28a6b0ebe31fc3e8837706c504ee01d9054825303b437b80ed01820204094813b0ad62b2c4fd83c511c200ec017927122a246c475b845504be131c0548f46827746d48bd92ab00760cf4307878900161fdc1c583090d5e21c462782208253179404081290ad627ec18983c511c24a843c4802f10c221cc1c8838d1b5a36c410782110e560dcc16186cc825346d401d87e3078903b60608061025210fc076866902ee04ec48e8b5f09321604572802f1d6639c40e1c24f176105de21f801d027605dc151891d16be11fc24c85810a4200bc26286b91de905de00e813b0e62429a09dc5e501020e4c5af884b112230d42c040ed8252030409d81f7002e05dc07681c30486074c8304243838623042c6856f1d15074e19e88e511d64abc44882ef071617945638242838717940e14177818204a40fb8017003604ec2f28acb13f6239447592af1122074c15e915d1ea6472c0bb8ec2857b0cf4177838b0487005c00d8081095a13fc6288e5b12663bd20e9c9fb11d622441c988b903a503b6853801b0bca02041c980ed089618d44668847111a4a6c0c68a3b05dd03b607684130eae03bc18484c5067a11b20fbc5e5010225dc0fb870b057a159463f864106121e2483041f783ee429a09dc5e501020074121813b0e161db415e856518fe1904184878907723b0c017891109aa161a1dcc56f093216343588a0b11810af61e183c5007600bc5848ec2848700744bb413b803a020409d85690ace07dc7248e4523a200ec19e860f0f12161c3fb8391071a0c2c2c6859110ce21c42b78efb047e24d411682bd098215520fbc5e501020e4c30784e916123b0209dc5e5010215341e288e511d600ec4228891110a4742094c0c10bca090c09d82250252005c2c7839303a60ee439a41d38bca0e4c040856b13f618f446580ed0826368c47084490fb21c8c0778a1103ee074c08e85bf0d42130a094c13b0bca020426881290f0a159432090888f0b0f0c1e2802f0b1d13462f280810ad627ec1e288e511d600bc4228891110a163a09dc5e509a204ec84481c387861594320413b80361cd42b58acb13f623ac44881c305de0bac1c98309027648cc62b8f708387046419e8a4b236e070c8a84735802e006c2e8d17b1ede3b8412f8b8e89a31794040873509a215ac4fd83c511ca23ac01d8845112222148db4243818202042f2801d0f0a1f3c094876d0e1605bc08c82e50ba21a5451b82430aca31fc529830907ae1f6c2c387f709ab163444784d48fb700d40178cf31cce1b1c5d5424385ca0f0c2a6824311d51f3e00e85e50ad610545658313078a48cc950803507163fd435c87e8825348e41c984e91dc2096411a833501de0bbc447884902521fda3c2c01d01021e1426887358e16179404087350aca31fc1848789236e19061c986408f1300ec5db473587861cd22e8c76d0e16151415186b90f12159463f8a5307ae1eec33a87c90ba11e265f683c324651e1600e856b082a1cd61e2803b236d134691c87352369030606086f709a11d0e12f8021044119b6628849918b5134606092ad1c0213448b9866d235a4aac37fc00b186519b619e803b0d7a4aac005866d048a24ec1c58871111e1abc17582a10dfd1bee35a86fa89a3007406092ad1c021c4c08c86bd0e8610dc3bc8feb00fa00d457280070fe623ac45d892b10c2223426892230f0a159463f83090c251e163b68e010d7a10dc3bc8feb003a1c4c2a286fb08a6152c90f847f0b1a2d4432f86b10ebe3da4170835d0fb513462b583130e56152c26882ea8ef32ec415a81fb167d1d6e34e92208e87030495688a0881723ac45d840a8df71db438987b514a602f418486fb066a1d743af87cf0b8216aa37dc01d05d6241444782750df3190c24386ec8ccb00d47f74471803a0c4c10b827687730ee41e1c76d0e160e4c2f38c4708262394475830908de224405e82ef0f4e0cd43328784877315943204245803601e430741c38726179c623841311ca23ac18488451122315c177833d1e8e01e461a8470831315ac84840c18182429406085e70726070c12281890aca15ac320924683130e4c623818911d60ee47fd4245848a0f0c1c98c47031223ac44882ef066a08d4127839515fe2b8c3858415201509161c985e70df215942b582448df30e4c623818911d63fc41dcc89112e1070e84783930bce070c2b2856b048a0e5457f870b2016473403e81cf067a2492122c6412469070e1c98c4711d62244177833d2366062457f8fd083130e4c2f3807d1609) (ReplayFast.packedGroup 6 0x3c8c1518077214615ac0e840838d3e1afc34e8083000200ec8bc91071b322b5c5718279048a01dc7a040838d7e02a419e803b08821a740608963010616342b78a771ded020e22080a90d3a0cdc112896315fe0cf401d80c10002018425182430aca15a42b3821711d622ec2a785d5097612fc2288083071609cc13882d104ea0aec4828403061206ac57a914681070cf401d82ef0c1e22244478887260221b440a8861026604d409780830ab208b2041c33d05ca0464112823d047607e4295852d0106241413a826f04e20fdc15d82d505ae04fc4e4408382be0a9c41a830f041203a40a2809903b2020a10bc33d0076030441987fd1122085c0998135025e0bbc187830b07ce0e2c0af8273143e0a8420d823b04590cde1518e3c862b01fc3e643118012116217bc44110810aa635d82a883671f640d942e388860ed2167c7150c110b0e35e881e857b1adc1a040678046019a155c70f147907f600f899281e307f4078429b89ce06643b44279888207442b5869d05464642122c2450be22c1a060c23f0d7e0304177838b036e09c4150827510d608b213bc69d1cd9093624a842c848b2c1c2f78790848709dc303859510662244292813305d60db40fc4211801e1a5443a4197803a20da0c1c2f7037905f624c86b0825b14fc54540a58a06203a000c12d002e007400d80a5000205f40c18593032e093c5c78bb11ca622bc72541978d363ac20c1c17d025a007400d8003014a00040fa82590db60cd42c980ef04660a8401e8bb10306065c0e78135105e4c0419c88e301aa29fc567419799d23c0422686c68307461416788c882fb060409641558d363a1a096c12d000220dc052818302aa1c2c0cb84830c2215945298c7f07ae074c0be8d2d1f1e1bfc66b92ab042105f60528155000204b40c18197090618442b28a530e1631fc1eb81d3106e05f410889dd02aa029435e8001025a060c0cb84830c221594529870b18fe0f5c0e98309106e090c34d807d1ff5090e01e874910f505f60528155000204b40c18197090618442b28a530e1631fc1eb81d3106e335c0be8fbc842320dc7ff807d055505f60aa870b000202940968183032e120c308856518fe0c2401e859308ce11142f38c5506ca05f447541d3976228240fd82570e8d065e3b6870b106e164c64c81971dd24aac09d8e6900fa150c18a83350aca1d7411a87d104a628d20cbccd701de2c947344155830604b40008837014a05541278bb1032e15ac411831500fa39a20cbc24f176238847fe86ff19ae4aac9254155830604b400088370d3e00f42c981970ad62574411831511d6325c64d8ead062605520cbc12d000220dc4e54183825a000441b80a50b2601040fa825904661b6c5d883350a8603bc31d8cf91ffe1b1c0c1876d0c6e1ac429f82bf151605920c1c83719f633dc34f803d0b2615141718ffd186e0c54189815511d504b622080a5000200f42c986bf0546060c0fa824f25562ec40cb856b104604b42bf8e708307110435f82a325561afc0528001007a164c0b782e5146e060c19a86db032e15ac41181f7025a39820cbc19700fa39bc8068483048a31520cbc36503a6179c2418efa83071afc0b782e50a8603bc18881f72019029600080a50d3e005c00e801b0306065c12f8e78832f2e3c78a41838d3645620c0c01100c210420bec76d0e1620cc4348891041e05f411c83350c6e1ac43af853f0b8612820aac83310d22244107821102fa0bb4161833706760e3436640a5800205540528837150d05fe1c583e324c5055601e8593067a05540cb818302fe22ca0aac33d007a164c3f98365049a183a052c00102aa029441b803d0b26090c2b5895d10460c5447188eb03023ae2052c155000200f435f869f04f215ac411840d014a29e4752427992320002122c8e311c222f49388473180a11420e9c36517a628ba0c0d30111220cf40bec17d05dd0556000883703a606040aa801f1e39055600081d3030220dc01e859300c2090c2b5895d062a238c47088eb00fa4c04938824508a611fc13c800f0d2a198c8a98f3d067a05540dc42798d3e3f32122c891082a25fc2918c18848720dc34f91bc830320dc01e859300f21fcc18a8365106215ac8de833d030209120e9c00100c211040e9800e83ef15ac05241d3807a008400f81d3129e3c4c052869f1ea1074e206856b123105de22086bb11a504ee35e861681db499449a40c1847e2224443886d10c208b42b98934815315ac291889104ed029635f84708003046406080ed000202a409d80170dee179405281291cfd04ee054800101da1c4c06085e5023204ec0e986f702ed074e3b68081005e24442c383c5111e16342b2875f157a31fa0bbc0a502523b7209dc5e5098a2b1c2698555119a1594446929b18fe23041848b6c82531db412c82330c6e1ac429f8b28814b1c4c2a291750f6a002c52980a50aca0cd437d823504b204a2054c00101da030403080a90022006c00e801711be04ec11286b5086e0a6c4fd88eb112204a40fa82591b0e3cec11a833506ba0bbc14b89f6825332546198eaa815303b437b800101da030409480a8827704ec565917b03ea3b8209dd17703ea3b72094c5e5010200bc53084e9078a204c957838b0ad62b1c91886bd12661fa47b78ff3098e0f8c18c40a9800203b406080a90252131456585551dc2)))) (q (q (ReplayFast.packedGroup 6 0xecc33e86850086180420c80d30b231c3c1ca40d3884610ac1d9867d0d0a010c3008b6b01a635040db82a116d613fc02185d50b1e16443e687cf105a343c3c8880719c116463c88cb7195a32ba069c791084610ac1d9867d0d0a010c30081b7054213fc0ab820503fe006c0698d771c8e201c1c98d070c1e27f46e240d380361e44211842b076619f434280430c0206dc15084ff02ae20542c78ce7006a1fdc3f78867111e0ce406980e7191616446b18a3f0c7e35822c8c4350846089415d458f9206163c2c8481580361e4415084ff100e20522c8c20503fe27f44818590902b1e4410281ff1a8233841c989fd0c1e346a409c5650c451d1e3a38dcc901f00d494147fd822206923dfc1130f7d1fb601c87f68fa3081410087d08f9f007c3e787348fb7002c3ac47d98e22278a1dac20504021a3c342881b09ea0ed23dfc1ff04021efa3e8c0af0f9f014c3ac47cd840a080440d47cb83fe08040d147bf8bea06923cbc7130ebd15e62bc8b0f0fee358c6458d6110ce24d23c8c14d1a151e261d885f900851e16189866e8d071bdc3414781887e4aa23bcc07b11891a0e4ec86828eaf1c6c1d683068e9f110400684430a4e1d3a341c20503fe27f4341474f8cfa1a1422084430bf9185e2f28d30829b053408686168e9308141008cb1103634523a3c0611bb11cd61028201003e02ba396ccc3003e009c64881df1b9915d628285748483008c120472b8baa0d92394c01d041d077e345868f08ce077a0a6c14d1a3d077e25081de8e4707fc10081a48cc71c8c641414d8cc6043c0ff82030b4a0532391c01319611c0600a823f24cd1bfe942801514ad198e1728663001a042c37dd2ab0831198e33181ff0406052c1b087968dc70d943fb85d5111e2f0402146cd8baa010a350c9fd0a3d198e331810b0d420b9400686e28cc7198c0ff820302960d8434146638d42198c0ff8203029605342c68335087e0b9436686e383ae1062366c1ff0402068c46d81a48d7714743d046a18cc61a2c34285851a4e275c00480611a4619ae24681e68ccb123423146638cc6381220cc67d0831198e4eb80a31be2191e24681ae8c83002433e81ff04021a1402181a30bf9185e0ff82030c2d18f633e81ff04021a1400684430bf6069231dc357156d18d612782308c2f0d640a545eb8c2e38042f58e0a8c2f140c2838e1c8aff15fc6d446118e3245d2304c20504022832064c20503fe03243df45eb8a021414679459580161a622bfc69f1bd9149e33e81ff04021a140d281a3076217ea25ec431086a299a204c431085610d4211857e828f10ac21a8146828734b40408d0e80a709d425f820503fe1a3c3428445181e16540a1806100de014c087810d021620b464e8d8f1ade376405185271c0a27f42418033172a33fa029c27500de12f468a8d0b00c210c421584350846320c4a08d310812044c02984831379149e0308db91bb2028c33544bd9a2a342c10281ff13fa09d4030805305f7044c698405399c2343c028c035003a08140ff820300fa073c58f87f710ce49f4641805300a2267a037c00900de345214fc01d040a080c517800708fe21843f680748287050c222868f0d0a303c68a84450d1e1a14607842b086a149c2ca8441001e007c14f801104ea12f42578043071609944f18233046e08e419a82fb041a219444682ef1a3d12f621584350882003c00f829f097a07fc1008d0f034609945d544bd8d7e12f4220867d0d0a05bc2f592ab0bfd17ae22085d18e2a278a076c03101d9149e29385948b7f005c10281ff040628bc0038861126a49f46758d4700a2014c0e7899e8b6b164c1b24595888a161e3478685104213ca293c4410a4e161a2c8c9d91b5d163e34f89ac8b0f11143478685181e11142c1c02b082115fe67f890b155109fe0b78113113e09fc4858c9c8af300b401b8c8e8ae7006c6584567802e320a2acc67d040a07fc347851701bd1546019870080df0814101806e8a5b1c5c181452b8e2229f2292c6250b09033e19180ce8a470d5c3a782ce8a4308d4169823689231dac61684910f7513a616f810889b7170431382c089ab11842c144cb89a644bc265921c89a7134491685e9226113462f285e3226d0f661ec826c89870a2c136423b8e220c8c11d44c18c521612252c3d50b5912462bc822c89030ddc26d447196260d92161c37705861cb4252446d86ae311222cc7110609112e03e894288933ec47fb85e9200d106e20d84490bca179c9054449a42217a4901441ba25a449c2f19124881b0f9c88591030bc644021f3cb2d0bd2179c8bf43e398c6147a1e1c3c3238e44442f491b887870f0c2f385e3221d0f0e394911687731c7408a8560876b1ae45f843918d7e09ba1c6c32304390df63718a8a86e71c5c1ab8762868325640d1433ba0a60cde54c9058863f0e040a542a785120c7c138869304460024182427981ba25ec0704243853e1ae4139423d875609b211dc8a9060908b63878560842f18742a887ca83f318742e086470581076603d84c7095507461bb837d0e81060646085eb0c69057e327851c828b079c23085c1178904fe2488a830d5504ce2708460825f179c58740e98672243a041c181010503062b5840a81071a7c35f808281533e3403b8f1a8133402403b8f7e81071a748428b0100c21104007869d010600ec01285b50882) (q (ReplayFast.packedGroup 6 0x3352024c6830716010c2ea82050402012440d8a3f199632bc63e878319a901261c5804302ae1fac00388610ff623442ea804919962ef434184f1195d0126341804302ae17541028201016609d439a86af0542012493e823919c21e4440385eb157210ea024c79119d2362c64680491b31047e037868301e31e4401a8ce080df1e4433e820503fe0804342806f02f6348c078811f02de048c3008043196202cc14987d10f9e099400880dd026e06060178035190104de33e868502de180409b818100fa0da41dc8565132e34b426285e91c75060667c85e91a1104de3c88b0f19f2340404084c52505048e0788cb100de348c078811f02de1e4410985d5094e1c7408a817b040a0804059881b0fa21f3c0088b0f0e5a048c01e802f192a240c6404123802209d40ab9263000e0c244308305041a099411c8945190224d41198cea823f01bc42d80f1023e348c0bd806f0f2219f410282010846129c65b85450166206c3e887cf042609d400880590baa055c481889f0f7a07742bc411f81e2348c0378791040a080408f885b196e35ac05982930fa21f3c0e380111916297402c411f83fe08040ab87fd02ae010c10281ff040232dc6b580b300fe099438140f188322054078807b00f235aa078c67d0d0a106440a86011a46006c0bd806f0f2208140ff80f113fa047c6b58d791ac6131c01d92830bc635bc1dc8565169d047e20c881500de05ec69180f1040a07fc4fe867d0d0a180400d87910406113c09b81b50246060471985e5023d06062f49282824719f434286010f22080c01d8db9078606040918aa2836b08140ff89fd022a1c742b183b90aca06d42d083b4826f01bc0bd8d2308322054078820503fe27f409b411f86ca2da408f8aa2889f131c09b40f181e2046e2638d2c81e319f4342860100361e44218842b086a108c078811b1ad635e46738aa70bc6203a08dc20306d233e4684811b0bd22a8a1b4c79106d2385c40f8e3286d31e44587812f0bca389208dc79119f233fc0c081230aa903c633e86850c02006c3c8820503fe080c08a871d0ac60ee42c68565023631dc7128d6b19f2073c5878ae50a86283c4db85e10bb622ec1b4844f0b7603c208dc67d0d0a18041dc856500361e440ff82030b1e17fc67385e916d22a8c08d92828bff006c2ff481f8bd22c3a2c7c01b0f22163c684481590b601ba2ffc7910b1f00d44cb441980de216c20c44a78cfa1a1425344198b1e01bc33e86850846205410985ff08321ef46ba81dd11e5106633e841916d520563c88d23003605ec10985d5161e33823a7cce9126a32023a4c20503fe080459e8ac3011e26c2396cce9191a240c0ef8d868c7b2eb446344f18a0a33521dac791007600f46d7417b8cfa1a141c5804303fe080403780d3022a068c300817b0e3a110c218842b0d7e2cec007821905460cca0c3c035039e061a069c0430cfa07fc1008685265217fa037c67d03fe080434780d31a4601bc1c581a30e5a044c1da406f81a601bc27887bf1a5913c627880d31a4601bc090874f02ae34c468f85270f22020c35f8431040a07fc2158435084625044fe8ce1006a18f43a482a3003634f43a8c7fb018118f635f81f7054634f2278c0d31a4601bc090867d0d1e1a1408985fb076b1d1c0518b6b0b1e147a090c1ff0402084c0d2811300c2385a037cd2301a610c40ff8201085610d4211806f02ae01ec0d28609022603160308aa880df348c062806f00221f44658406f81a603142518d230f2208140ff806f098a04841da8cc30c1e0bbc65f888f13fa1fdc01a8cae876b081410080b3052634d2090c0d30e5a18f46918791040a080419a812101660a4c25e8ddd067a36f2090c791086208140ff842b0d0a10d42118cc319a20cf465f89fd06d632bc3cd8cd9006a0ed43fb875112f901be251872d024201bc19a8cb1097b081410080b30f9a1f3c13284bc80df08140ff812113fa1e4440f820503fe04844fe8201195e02cc13a806e818b034c251872d1a4608140ff82010406006c2638121102a0cd427889f9141e26940468a4304ca01bc0628a5089e308140ff801b098e04844fe87911042046c2784821840a07fc00d84c7024227f43c88201136e2b34046806f103f00d4278ca5909e101be10281ff13fa1e441008ced05de223c4678911095632042ea8a3f00de069240ac20503fe034c691801b098e0484251872d0f22080440a8821023a26dc566808d103e2cf2410c2050402080c4fc89a5011a290c40fc265046d13c63c8812719da13c44684121829a10c4211836302421e446d2812700764a0240ac79103fe080c5a58a7102361fbc9578815024f37a425581ff040217542f181a502263762090c79103fe080c3078dc9102a207c25588d10ff604840938a0e903f07fc10085d50bc606940898db8902b1e440ff820305de2d2c538888f02361fda396c67d03fe080434280431126068a2bfc4ff256d032633e86850a8a178c2fd80c881d303a43f744198d1e147a069c7910cfa08140ff842b0d0a108c1d980430baa18045b581b709fe0a840698dcd1ace37f41c98ba719de27f4481857e81a7108c21583b30cfa1a140218601036e0a845b584ff0f2208140ff80d31aca106400d880719da27f4481892688331e44102820119861f343e780af105a1cb44038dd1120633b2069c4230856) (ReplayFast.packedGroup 6 0x12410282030236019c08f409380921e441028203024a1a0c0d080350126019c67941a1812207fc092820106560ec402181570dee060602983651c0903160248791040a080c693818100ce03120c0c05306ca34c20bdc05306c904960298791024a05ec7008cf3006a01fc3fd88d10bd612b20bdc0490cfa1a3c35d4143891a1172092c559024601244e08091040a07fc02481130e46155c06e87cb04d62672091c12304060124102814d0cfa1a2c0a185ab00ce1a142fd80430716046c69680530f2208140ff8d311a3e04941b2833d00fe21fc68d41438cfa1a142fd804307161e440ff8203156a2dcc08e8123024b2744698412390b6024208fc0490482047a069c5030745032606980c90f21034e3c881ff04062152064c0c90256049447d40c98f2207fc1018a33023a2cda048c0910d7a0322048c09100921c5c4ce40c981221c5c0298049087a1e4433e82050d1e080c0a180d307164b641ca826b128a048c28e80c906d233fc67c883719e6019c08d8492819335e46b78d6b0192339a0a1c1430122010c02483b90af605ec21e82cb022a1c5c347843525b2278c134870903020bc43a988e7009210c421a926083031c5c024843d086210ac18187f5066505ee024843d086210ac1ab82cf25b20ccc13586348287024433e86850e4a180209bc4df0d6e1b9a098c5e30955048e029812306d2020467c41239ad601fc673412193820122048c049087a19f4215868508461bec38a83952556024208fc791007a00bc64a40bb8da204d2048c60113c1014e02982410091014e6418053086210ac21a8423002a4b6a029c7cd00a501be2d089c080a70124029806f0032004c1208c8c80df014c0248cbb002a090463e40538776198a028c68b0d0a1c543858584809f159461b4049809e216c02486bf00dd0126028806f009e1efc698879100a601bc22080491a4612fc1518d270bb234f2029cd2300221f4405d405180de013c02481ff040201440d284af08f211fc0378903009207fc100804f034a12bc628809302ae110469184bf001e0044517405180de013c3df8d2301461d1a027c06f08820124215842300a6013c35b80910d32014438c871d0766010c257855708ed0146691804f00de1adc22092d900a102460378049009e139c05d80531206024469184bf08fe12640498a2e811b201c4988542809f343c691806f0d0a1a3c02484fd0f9e159c02989030126024425f8a2f08fe1fac98087ef06721e440468ce1039e11e408f84ff009e034208fc47f0f2229cc098408d8092348c347868509fa1f3c64140538092348c029868f0d0a047c27e80850f9e02343ac411f80de1adc220869925b21c5437d40bb8092348c0298011003a006c00b8cbb127a31f2048cd0f00fa01e403780491a46014c6588ce10f9e1d64481808d9906077c693406f80de055c046814280df02ec345868500de1c7c2c58d230122159c347804909ea02142798053097e19f410282011266206c08d838b0eb2265c6418d150ad6077c37f8d311a4e347c1dc86f70c0102ee0488d230ace012425f808d0baa046c3fd852f1a5901be342868f009213d405d84f3011a01bc69180530fb6149c4f1870f1a7902ee34280bb0d1e012427a8d2300a61f6c4f184f282371e44062c20503fe00ec017809313fa323a05dc68f0d0a012427984f5126602446918567097e1e44215842301760ecc388871d1c4235dc6548e31005e155205dc791075a1c643868de51c6200046bb409383021e42048c68f0d0a012427a87cf1a450236024868b0cfa08140ff82010d1e1a1427a85870d2210ca037c1a11265016622186108093348c02480110ae6081410080ae80a3343c3c880511a3d012603780490cfa1a3c5b586830dee147a028c0011a6101260378791040a08040248051011a32dc6b580b30d060a4c67387d10e6a071c01a807f14b60162046c05100de10c40ff8201085610d4211808d06561824062408d83fe0804195852680a30124046811b00a102360ab807b024235aa028c06f0d0601240378ce11a1e1e4401a808503fe080407583b1065609d40d186411216018464e86f500a10126037811f00921a0c69684c7012233842638791040a080c0e7808d0e92242c1468d3519062554010885c8123338403c8791039e02344858c83053e3452046c20503fe08040488acd011a26da048c20503fe08040498091135101466c78409053e3272024c0490f2201bc10282010d7a1a0c028881b199632bc58785e5199a110c1e0405180de1a0c35e8049023e1e440b78431085610d42118051199632bc4be89d5161e1fdc2ea85e5111e010c66683ad0886330c94282a319b1014603786830092047c0288ce10c121e440378b0f0baa010c25e83350e26150c2c68d2d0ac6185a028c205040202cc149873504ea1a0c218842b086a108c05d807d000e21840bd92db00fa1e440918c99098a0142091c14d126a16fc2628db48177053467c8ce91a02320404084c50b7d012608f806f040a08041c5804302ae001c4308683009202ec6578ceb0166206c13a87350e9d02ee0218157000e21843fd88bb11a219f4342816f0bfa1c641028201026e048c30480b3052609d439a817b157602ea0bdcca11b2624d46de41238f22073c02185d5024504de3c881cf0086175410282011036048e6658cbf062a))) (q (ReplayFast.packedGroup 6 0xcc68358313213d0cae18990a6837b165c0de885711e90c5624c81ae85fb1c1c37442fba27645042f1914a85eb10a4217832c85830d842d482c085e3196420382e78d7a1ef2165c3ab060d0b0e1ce834085834b4c23d8237046a1aa43cb8bcb0ec1095614282ad04d909461288255012108ee32784610a620512021c0430475051602181448553010c26d429f80860b0a0fcc04303f10a5e0218480852b010c236428780860f8a126c04304990916021824484ff010c619426b8086248a120c043127108160218c788407010c60a420180862fda0ffc0430d8d07860218b7e83bf010c58341dd80860aa20e3c043084906d60218776834f010c14b41a1808615f20c0c04318dd03ee02180fa82f7010c14a41578086309a0a6c0431521051e02183b68273010c59f412b80862f62093c043072d0496021838e8247010c1c441218086300a08fc04317fd046e0218374820b010c5fc40f180860bd2064c043165d0176021805c8097010c02540c5808610b205bc043066102b602182fc8127010c160409180860a1a045c9bf0ad6188a044c9bf0ad61982043c0171045019e26f814280a7178c2ef404f8db6180c09c837b0b9901361ac92d0809304143fc87e480871a3c10081ff040a19f4345804900a60244026804f004e02bc25f80670086044c21985d50ff62344255804f040a080402485b91a59010e033809100920804102804f0b72009c42d80af097e013402987fb11a2021c04583b1008617542558dd4810f34c43c8808701260cf40448d1a8127013402980670fee223c69887910dc60bbc2c9838b0d9a024a044c09100920804102804f0b72009c05681ff066a0b9c05b80930baa08dc13281a6810f02440248201040a013c01380ad10b6013402980670fee223c698843105162d043c881ff0406262417686a3011101464e78318809f01340298791010e00f4028804f0b2602dc044c38b011102de233867d0d1e02442a285590a32216c0a6868b0b561e442c98053007a01343fb888f018a0ec409180b71a59022e026808b0121031602680530f2208140ff804316b224bc2ea847119d902263958042809f013c0288087097e014c3c8803d009a1fec4688d311a5a024408987230baa013425540518f22021c01e804f097e0244024820503fe08043df80890716010c0d185d510a2014459d8275028e09fc34f8a3f1b710226024804f09be021c25f86bf011202443c4885b0f7e014c3c8803d009a1fec45f87f71226223c024868b03fe080434280c50b2601442ea81a50456002427f858508e611fc0f340c5809237647148e331c621ea494282ed0da6363c184827511cd022621e82a2810f019c04881ff0402024c2ea81a50226013c024843d0d1e1a1404384f90112380470285e3082e384a044c09103fe08042ea80890349022e0938dd4811302440898049001210f434586850301021e04881ff0402024c2ea81a5023602440ff8201012617540d28111009a014c3fd88eb0456021c0048049024216342a585650cd5021e0ff82010122024c2ea81a70716013402987910cfa08143478dd10c1e1a846d7404f8122013c04480930baa1c8c0928086811308140ff89c5009d021e109855880a31e442c9804d02f5013e028804d00a61e44078804f19fe021c04881ff040217540d38213076233e42f18d08809f03c4048805103fe08040278089012617540d383b1011602de2f18d4081170144698408980a6024402687fb117e128c293800900921e44281846108fe11cc2c980b6809f03c4048804d00a61e4402783b10a52010c70b85d5010f0d942c98092809f013c04985d5042634b2027c0f10122013402980490f2207fc10087fb11d6021c2ea81a50426002470b804f08c9021e233867d0d1e021c28f8b6a810f1e4470b85930245014604887bf00a2338469687910122044c39185d5012600f402680530ff6234454240518122044c39185d501261efc2338558809b07fc100809102ae06940268609023e084c2ac89a2809b08040248205009a01442dc81e080a326e4026c04903fe081406f81a109c212c40ff82010122055c0d3820501ba099433e8423076203143de804903fe08040488157034a09040a6867d02261a2c08f85ab00121e444ce876100a2079c35480c9196204ac08d808b009a02240438c950b262b9a045c12b029a19f404881ff0402055c0d281130d16047c2d58791040a1c9c10281ff040226a404589b08257053433e809103fe08040ab81a502261a2c08f85ab0f22081410181b5134e2684095899e836b08041018089010e27b20d0c559023f02440ff820102ae06940898009034e012421e868b040a1a3c342811f01be03742898265015a049427c81818cd60dac2c241258122044c00480490d161a1424684d50cd5047e0ff82010122055c0d2811f0c12084c4d1411f8d1e04941be8157012207fc10081a7009210f4134811e824b055c04881ff040206940048049087a08143478435015a268c35f82cd0e12047e24689c10d321d2c355411b85f60242049c0931a4e27ac02440c581220534218820503fe108c42d89fd06c5024e049811b023e02443df80c4823f240c0248201040a16e44dc411b8126019c048885b0f7e012410082050b721e440a68431085610d421187c3199206042d88157136a28241b18bfc80cf) (q (ReplayFast.packedGroup 6 0x1966894810b21b9194e34e914e8c33001c3fb88610c31194634e91a68c931a7490646438d3a437a320c69d2349173e2c688c88b7f1a7483d43f987f203720b9c6b102e61aaa2dbc061135d10062628a5f08a2159423f8126808f1db45a3875f0802011a16ac55f060d0b4616882d50c5912863b686370d6214fc250444f8046113a0c3c07d030d120e24185be819716dc06544098b9e1022257c07b095d154600b8550825710bc0954359821a0d62313c081193d0f2638d83c885ff044417f42cb82220b2a2e2c00d0d31163e00e84528267009c09942a787320a9a2c5c0250cb913ce38a84f28a77188436c404d821a0132002c005186911ce3b6870b0e7e0f5c57a44258ebe19443ae43ef8f7202f2031c2ad00c50db6010841086cf002411d419d88c214ec32f876d0cf20fba0aec69b223d037e34d8f3481b7018449040cd8e0a01fc34d9138817f1d8c3ae87c90b16194c2e2809280af00cc475858f0ff6238c2c993012536015c0e6813501b602fc06680df02321514212807b02ba0464172833d022e415c0ce822a82bb2b14392822b033a045a06fc69f1e29033606d80bf11c64c04019859300ae073409a833511d6163c3fd869b0c82033206dc0330b26238c9808057039a04d419a81190cae189c06d8236817f01844718593006623ac2c787fb2602015c0e68135017e20ac06f869b20ba423c19e808106cd037e35f8b92817f01843ef88e3260200cc2c98057039a04d419a88eb0b1e1fec05f869b019b21f47ca40bf823202e403f869b046e100c8c081f306da423a02bc03311d6163c3fd859311c64c0440588bd0c4e057406f847f08e6190c06680bf026a264402b46438d3612cc7ca464180ee3c8a06fc0090c56057401988eb0b1e1fec06f81330c82182c03f89e68c83189c0ae84b281bf002423080410c82038c06f853d15f9190630580770c6b1a6c791415d8c56189c01988eb0b1e1fec47188bd0b26010427f847308fe1a6c2a2800902ba18d443e82b5176227f420784e90c7331a40e9463588ce00247ca819300ee04cc791462b80c21f7a313c69b0c4d163e34d858f0c4f1a7c82e458f802a189c2c7904a8c4f0184004916f04fe1a7c8d4462584f624d2311c4c900f6186e2f192828c2f0b5433d82ba8c230fbc35546098a6a14722cdc59b01250f1e2ff91e5078e45822edc5db1e2d180e88a869b221917fe8218313210d136e26d8fce8bfb1e8c325879c8bf30fdc02545798f6a294a26dcfa91f923e7c0008fca824f294c365865e8247047c26b84dd024e048c11542cf859e0d5c2bc442387562584211827086b310fc1ac8717009a136c34c44f58ff622fc46884f50bd90d762f28782869b0d741a680908bef0c7419080908bd7007c46f45e1862618e494245db9e4a0c4c78945d98f1a1e2a0a2c009028a11ea2e9c643253a17ca143c7150ac5019e57f8457059a0af43cc80670c3a0a1a092c933024a277a2e6c4c50111170e21f90bf0d36431a045c4c701150ea61d480908b83243482945bf80662abc00b880c85ff0eac17f45bb81fa09e22b8c43f0146003a213c427051e0e9a1b6c5f1149d08ee246823a82b700544c640a78886029c00740cb86da15c4065815a8b730ffc04845b185ea08722d5d06920de15ac8314597a08e426418990688a73170c29c859f14a618ac049458f805209fa2c5c6790d0e16aa2c3c4d7012515f6324864d01c5098e3b6865f0d620b8413145798abe063a2b9c57b0459115e2868a0087f71d7c3ae83fb08ad157e1e586d70a42157a2b3c4c50dde12aa2afcc590121017e02f829687c30d5c1f0453b83ce197c29d81a0847711ec11d84788ab3195c06dc0db0ce512b62418017006611cc256858d0baa114c2b2855c8aaf053c2e9875e8a8f1894049452f8ff624b2236c53708d9149e293801104fe20b2293c0171cf2146634e8e8689fb13f400d80171c9913f673e80131e310c6e18d804a87134b4c500838889f301fc5d244f588e6151c25644f3801213c62d085630abe4b4c5b286490c3a172404944db8d264b4c3b1865507f61e52031c6b900c50a5e1e5829689ab1ac464286ac828b193c0a244bd804615bc4f883eb18a21704312864f02ba024a23ac76d0e162b7c23a8c5a89631db43858af50c4e1d02027c43d093e008c4f8804f001d12be263899a894f13bc0b5448180e2237a238c6530cae2a4a0d2c1ab034a0f3c5e8446d81b21a22231c505098e0e8a227c0730b9a118a137c69504e209bc1118bcf05a6086a0a9cb2702a510ee06e837d01c510d64338728876f06941db81a88857157c2ea8812814f2c5c2fb80eb0762029c0d443a784e209bc1d3839d085510c62fc8bde885b494c189918888570ab4048442580f2004c3f9442382220c14540804a88331c6c1f0829f0a1109f61e583f504f90f261d287a508020c1a0ddc61b079206ea204c6870b8a11ec28f44078c9214721f2c50500fe1eba1f1c76b07b63002021c0430a550f0600d89c6870f0e1c04843b387660fdc4ef43bb87920f921dcc77301250ede1fc81f2876b0f3c33843978e2a167c2b1421b87960fdc048412b850604ac10d438f8d7e17e41d888fe87134a9c0fc8a4e86fb14dc27443758852107415d826c86d3173c299809286c741cc840901920ca000481743419766411a19cc01d14bd0cce83c89532129) (ReplayFast.packedGroup 6 0xb54170807f00f63eac7db86710bc624cc1d9838b07a20f3c0c986a50d22312c0dd8b1885c31a6c16bcfb32292140c01c85e3256d08be0f0809b0dea1af443a822f057f40c400e86e50d36450c7d984c50dc107ae262842a83c326ec04dc09b205d075e0f5865e813740c4325835f0dea0334030854501f2075c00e82c105aa026c15f87310dfe0bec385843708ea286c3b682d708f21634129847f086a181c04fc56508e5026e16081fb16f62ec4108887d056a07bc17083eb069a09e40718b2b00b6027c1be809d03c211d404d826d09ca0f44318435f8dea033403085450c9603e40eb903100ba0d7c26882d522321b8c89a871d06d51b8e0448691098e1b8a38ecfad206244cc0c98505131d0d7e00e80610a8a40c421f82c106d60b541af871d0e620bee85882fb1f6a00d4362471da2462884890470791a20762325c1d7019a018437a822f05aa40bc16090310d7a21d415f843f003a1cc414e88d30c950afe00e90ab223a2dd47d5422f857e1bd20ebc0cd0a8a1bd481890ff087e075c2068707220a1314044822e8e0f018416a90fb221610fc2a2805d06d63e9c884807f144200442b841d7819a1bd48188243220a13140eb422fa21208bc1514243887e105a02ec6b9056a21f44ef8baf04860172370c0390dc11c0e1588a148e0300b403f86c48c330c4c00a86188dff01fc7c146dd8bc60f921afd03100fe0d7c3988faa8c9740c48a28fb506be2ab475141d7887e04ec0eb8a7b1f4d154638d9174819b033481942bf857e148e031843701220d3436e418f822a063a066d02d019a1744291869b1719148e325902e819b1bd414a90310ba2056438a8701205e148c81a84c50aa20332372c07f0e0915460fd82b517622eac13c823901ca120e2418e748a4740bc00e8523007a15243734523a15a13142a485510dfe1bc4746418f86ae148c0c786e507421dc404884f504a61cea380c2950df51bfe01e80391f3505662d281588c97192c50b46fb937643fa1ddc10d0e360d541dd88fc8bdb0c4c2f6862e82fb09640be46f5968a40a2377c5a11435180638a867f0cee18042cc46eb84f603b2374c0310e011b9e34d914280e7127c0394263897a123413146e58e2e0fec18346898eda1c2c34446e3871624cc7994691862615ac95046898d1a16a456f464b80e20a521acc5a906b117b603f87ec8ba3110c2e845d98ad617b219cc4c5003a1a442b283390fe21e9c18480bc853f0a7c3ab4563887a278a29ac4c501a50a7e14f84b7801a312214fc71b075a0a7c18243b98aca15e207bc14b17de053a079c84301ee03cc0268253096d06863b6870b13820ee409f84370b4e094c21a81a108e50ee63d089c10c9e12341198a410d62299429a83b9034213ae275845c886b0d3404886df046d0b5e11986370eda0b5c26a42d58e2e0d5c16a44258ad6007418987ad086901ce011807302c61492131c70b0eda098c358841f06f20dfc212875d017a17643de455f90ce23da2a3c56515e90aae56b81ca82b31c54221810f0fc20d8414387630d32192c3c98b42818b158c0ac82ab168e192c06244f188e60ca457a4405805208ea175c015047e0cf433742958e2a13c2117c66d1d3a1db43499105027e12e430890fd08fe005c03884f1052a440c87d853104a608bc11b8335069a11cc2b287ad08a6223c45b82eb25360c242a586890b1a286a117c6930eda08bc3ae8425080a0b9a298c233165218da105c4c504150eee2af830286df14c42a341bb83760dbc1dd46d998a606aa36bc69b1d7d1b4e2f185e92235082e38a820a8837106c25e84ca8a5b0d5c38b82cf1da214b465a83068a5b0d5c369855f0a591b4e0308e7c8d4f27043d0858d09fe2e8a0b3c3d102cd14f629a8798859b009c05a413787260bb2063c6b7026e0b3437583db018d027e16f853d013e016c084459ba11240bc1c990648ac715ec387855a8abb158c2ae870f0da906962708113034906060c08587804e1042170c2e10d4e289423c44898d021a1c2c2848908ba14c450044dd8b4e166a25cc48d0c2111a626e858688a3117429984b88857234445d84a908d21142105c5a108561eaa05fc20b017d03b600a80ec8da300640098e768d9b0c1c1e5830289c700745d444d989c6136404946cba07a1b1e00c8f148d7701dc03e8f108d57007400b8eae84870ff41fa8421083a090c1364327864e0242351c6b910e91a8611c8bb08d232bd43998a528d1f1314369468ba1d215ac87145ed93661fec2f646898e1a1edc3a0452583ce1494230438785b20e1a342d163220245fc00090b4855f0abc15b804b043609c2341c07d1e0519c6040807f1dfd04f609e80dc89eb0ab41cc809086730ce426288f8826b073c2c98134888f13d422385ec8b93007c20845498fde1fec95788bb15750b5616a8302896f0dfc10d44b587b61b9462f44878e8a1bb42b2848687d7108433843d7a16e440c5878fbe87131c6c18387a3060a0f5c1bb80908303002427092a70266060425b83eb0b92122428985110a92024a0c0c181096a0e222ccc5770b32156a33ec5ef012519c616f82788cc3005400c8e508cbb198401d865c8cc319847cf80311cbd198601b80350cc1122e2458ad48cd71a748cd4385870a30ba331c66323ea17a48f346638bca179c8f74619805a1862330c02d1d21197601a802f1cc5))))) (q (q (q (ReplayFast.packedGroup 6 0x101c0eb851c8aff044c14a44238596108c1fe89608aa317a41f2454f806a2d4a287ca131d2512ae21f84e312d21aaa253c50f1401029e08980a689273bb42f58f7888032f9404d42fd85fa0efe84080a320ed0bf61b3908085f71a7c23542d782fe3b5a0dcc0fd077e06e20cec49f004606720dec1bd1d0503b613a80ec857f1a7434f86f72109089e2ea92b680a30b8c34f8050832b15fc628405180a24ab40ca8227048711ac1b385be844f003403082271fda028c0388fdb0aa24002113c061001a12dc11389ab140d089e01b801d0102477c35e817f11a648aa0cac22700121a740ca823b2441089e0068061243a028c03891e70aa248ea0eac71913e501461718050837b42042f58f1e80a31a7c02886bd002a006400e869d05f63d9476a85eb23fd065634e920680a31a7c02841278bca2a72028c1bd024e4ab40288fed087e065435e88d3053e17ac8028fdb057e39aa0ded2ad024e075401b8195053e089c0de86bd087e234c01b869d0d7a47cc0bf9252837b1af401b922723be2eec0bf88bb122a48ac38684010379089e35e921d23ce10fc469817f247d075602881270d6a08945f982fd039106f64ce91fa824f07540de8051255a090c093864b05ae089c018891d0d3a126473642278aaa1a742629008824f3fbc35e81271fe62b2c11341278e1a049c4ce8fe0824f17940408ac7098a2fb42b388c70aca11fc967812684873fac21f86bd053e234c2f58fd91ffa39a4189823f041e219c389899d0ba63f8a113c7ff1fc107569568051037a1ad4112829305fa07247f585e503aa3f8401384ef094e02c439e92e883ab16f47eb893307161a447f986c90af212fc2b28a04837b01440de92ad0486089c0ea8431804e08ea0eac43f00fa00dc3f9929b000e49c495686bd11a60a7c0ea817f2121090e1af824287730f142b28465097e1552121c07d006e1fec468875b0aea48bc56391fe837b4ab4028824303790bf635a82931266277c33d878f05fa0aea113c07d092507568e985f323d906f603e80370ff623443f988470fee223c04285bd0eb617942ba893307162c3c0c5818d03aa478c1b282ed078a16bc18786150379014695686070772153c25580511fda400411384bd1cd5089e3758f0a80a312ac2a783b9255a2fcc25e88790862089c2648051131512ae2a783b90c4a3e3495684bd091a12ac018891d1cd112ae30387f32536197c2558f088cbf1fcc94d865f0d4a1a747fd465f89563fe2312c54f07724ab4303865f006e1fcc94d87f710ce1a7431284ab1ee9189625e84ab24861894773465f8a9e4ab401b869d1eda4884352922e8c97123448e454f87820ee2255c9eb11810f0635a82fa87734ab41dc864b20ee181c1e08f611ebe3c14249c03709250f067c580370fe61fec94d88d109560f042f286a50d82475c32f854f06264852360c7f325361c6c1d683050612153e2a7858d0ade1ba476946a5899215521e0c43f006e481413d926306121af4469920906260f048e944aba3f247f42f284c90955192e1dc86b50c961e048fd464b8772192c1218fe08c970ee49568607006e192c24990748c9700dc3fd88d123f215d48ff45cb887e234a1dcc3b90b9600dc7c88037255a181c77e80370c96131c2f28c131f2e28142b285791f262dbc2b3464b806e3e3a2e5c5cb0862172c32592ad0c0e1fec4688f9108c6425a325d2ad2115172e95686070772172c325863108f9192e30387f32536192c32fc70d13e5192e0c4854c8c631fec38345cb8bca4ab465543c1875a20921dcc5cb255a181c3fd88d10fe64a6c83f90811e3627ec56384c7210e420c1dc83c08c0f020403e8b568b9700dc7c64133893a04ca218c69d1ef1014613d80510c4902ae2948431015603aa2dac0611511167e00c8f1a896b004411d438f8a52213c07584b5071d16162e5858489a71b4478944d18546483a25dc2a31ddd0fce25f83f288c300743f3445b8546428a0bfc7f7111e0c4c0bf9284885700c401b8e6485c301842c14277806200dc13b42d78d3a3f9a15fc3130dd109ce0188e66816f009c2708b93097602dc23041e18aca15e43f141d78b3e1b542ad418f809609ca04dc42b031e078437a809b05320b5c027903103ae1bec26882bf0dca116a0ebc2e5009e2ec443e8239066a1bec0eb82e1057e116c001866f0626246a22dc8f10bc61a6c75090af002a00cc2da42e19d3e44d400a878483af0ad40fd827903a6013c239811704221ffc22d81d68533013c0d089c104761e84244802709ba120c14c41e1813601bc48f902e831f026c37a842b2062063c26981e101eb1c5c1ab80f505c21dbc1ab82d5046a0024354852489a7270411d87a1045e163401384ff2246446c5d1807b1e61063e04d86f5085601bc0c781e085af026c37a804f085640c41b0815902a221f481384d1009e1c1403f869b1d4244fc00a82d689a33a7c89984d31f5a00543c14483976221f428784e9029227f2215c35f01350ece35e89cc86bf1c4c35e899c84a30acc12842fb8e262672170c70b0eda03d215fd1370d364522117c36705a907860ae9118837727bc44740cd805e1b1204dd02d019a1bd404d81e1037640c403082bf03f621d45d8887d056a1a5411c836104f2003c37380e500b6131424141bb819a151411780f903c2007404d846700c21bd481886c100ba) (q (ReplayFast.packedGroup 6 0x25a411492ab1e2a01ec0c59060845301bc82c40759e2a01ec5d19060800b001403a42218f3e414a0cac07b0317178c26386fb14ea014a09bc06f1ef101d660f809a800b12f400281371646001409b8075000a04dc8e9818b00c210fc4b48f57003605bc0a890cf15ca23ac45d85f3056247b203ac0751fb104de002818b026e088421f92ab0ade16a40ca81b384de19b20cac00121de10548764137826e062c002843f2556482c0ca833d0efe03ba09bc18b000a05bc09b8001036608a40a89056836704dc002818b087e06cc2b5831308261cc495591be8367062c09b8001000a05bc82b8151056243b209bc00502de01bc23391a503660b1490483130dee106c9058393026e223c4458151109211bc86d8737089648143518fe2858b4694158c26f053908a686081f52169088660f800502de01bc18a8684836746940fa916a832b0c5486d418b89320014037923d0efa08a20c1c09105660d6a020d155238a47047a5831304f61de400c863c800b12f45848041000a01bc8f980750cd5036600d8bf480832c2460f80d9000a060c03a808118a213fc03780a30bd6138c020818b098e12a4463927108aa2e6c037826f066d062e03784930d3a3d2a03ac56f0932314403a86da83070364002806f241a1a8c32840d9983e0a7406c856f18a219b42d484ff00de028c2f584e301021bcc26282f30952231c93884550306175c4f2418380de0cea06cc06f0c92469a028c5cf0909001660f806f00a20884002866301b22c24037916523363f6c00e80370102065206cc051000a0884584806f0cc605bc8b28fdb003a054486883e523e500161108051000a2c240379047010200740c185e907260ac434681af0b5213fc23f8c11177a03644668847111a22940c5928503661e1a158c393003a020403782b11f9e183c7d242b18bd20074040806f103e430c01b8194830701bc84d4005844201bc051805102de10fc00285e50002060c0a889691e52247414ac01b08fe03620c1c0010bca089403780a3010205bc00e873102a20a541c9891d16be11fc42588910ace03640c5818d026e0bbc187830b07da06cc1a188cb113a15a40c142958bca10fc4b48f2d16de0362002c06f02de0a547df9007089200741c981511f4a154c002429580de028c0b78295081a462c1c9815109560f5a14ac16f02a2007403782950726207c80e429580de028c040843f21ee00d452d84c712d23df2110cb09017701bc83b405196121c4c040806f087e15bc62891750b1a16a427f829d044201448b28fbf230e42dc8aa84c5039e00d419e80bb09510146037822102de014400e91c12186136c57282f28117006c0454221857e469a105c4c517c501be037810f0529075e0188ef883ab007400d8f3681db2a3c162406f83aa168423d884d0e2a0b8c56f80ed087e0a5430689e30d5201bc5d886e50c8201c484640ed852a04542d0847b09e6213438a82e315be03b410586a903ad082e17186ee81db07542d0884d0e2a0b8c21f89e3052a045427981db09fe183404d808100de1b04076820b090a16dc87040ed83aa0a5408a884d09fe168438a82e315be11ec03786c10d522ec42b7860d09e6076c04d808101da0ac411085e9256e00bc01d8e78856303b40ea8295022a213427f85a10e2a10fc1718adf08f601bc36086a91762183427981db013602044f1847f090a15fc158803b00e2163c8c740ed83aa0a5408a884d09fe168438a843f05c62b7c23d806f0d82278c3548bb10c1a13cc0ed809b010203b4240803b080d03b60ea8295022a213427f85a10e2a0b8c5bd8adf08f60da403786c10d522ec42b7860d09e6076c04d808108fe12142bf85d70076234445d92b70952175425f855b0aca18a422980b51db203b48b842218442476a241c48308f10ac687092171ece175c468877882830ac41f5823280eb09645d5814100e91bee00d80d889034654240919c8deb009465144fb9e7201ec8b5432d898a189a110cecd1eba00bc32d40d9898e49e40ec407581b201d20eac7c103a9075e11084fb0ee20cb20eac1d503ad1bae2868a4c8dd3004420846e791220bba372d20700e2490a371ce7b002a40fa368cf15002639e2269c4d30da2005472646e18d3a3a9236ad03d0626417a364d14f00323d12360c1130e2a128c2a2809b0d8224dc242907c8d83007448b8485209d1ad62308a548d4b45c400a8ed88d23149c75a80131e8919c6338801d002e3a9a338d15f002a3b1232fc65f1cc20074732465f802a005c7dd46599cba00547c245b7888a01c42db92d321f213fc242420ba19a082c86941d780de075a105c0710415101e34e91f7080e4762312c3ab05020a9c62944858bd221641c988cd111a229424246158e1e278a2c7c7fb256e22ec2ea8ab30b1d010e01280428b571c2c64343c9888a16aa063c4df018d0e261e4838887d70b4c1f542d188520b422dac01b17f5135e2da8ac084c70684131445189ae114227ac2b309e906962fa81a48b6f16dc32c44098cee1022095c4290255182603d86708b331c542cc426f887e0daa005c00b04dd15fe2518609235615fc04d85a10ba230448e54609894615fc04d85e90726213427f9013000b02045de92b7119a211c44680048ba70e4c46188588b7f18243d045af806a05fa0ebc5a10e2a075a203c0710a91075e4268b650dde) (ReplayFast.packedGroup 6 0x1482780cd1cee178c3808f84819b0ad431c409d80560272061c0310d890276002843f094615c4007917109f63aa426b85e30199025e04187d70862025c30280050d4e01ec34e8f36812f025c00280c31e25025e0028eb31e8601ec04b8fc7005a027204bcf4300f6025c18740838fa6020c14e904481071f5c08d904505e62ccc1798c6b0d7e072c12282f315fe19fc15482050f7609340418a7706820284272869d22ae456c36a8838810745c48ae8083217509360e586bf0b3a09120e5c2f318d60bcc57f802b06221974102824d0a220b9c18a85d514ee0d042a688eb03961fea18ac21317a20eda126c2f315fe00ac188865d16d608ac2ea85f1062a16341268476862b0d940e5c69d03950c46085841085e71afc43a80f104020a8423684ff062200ac179841122ca01848af43118d7e080407882ad056621d414dc245084e19fc20480910536299424a82570d650bce01585711f763aa479c80e9805a03a208dc3110fae0bcc5aa811b016f1afc05b411b8c8e081422b81050916144433e851108ae084c08d8bd1028a0eda179c2f320890c4618887d715fe2d52188c29520890c3e0028eb3217600bc04e429d8d6a134c0c0904282fb0a74628817d081209aa185cbc71f390bce0338457091a0d9c3d084b90a22191c204809308d206842f7845d09820eda173c0a30ca50b1601e8580848f053418841b1883e06c2056c2b50596142411e834f015a2ec20d2c6bf0349039635c80e4834b044c2fa8247173a2bb428f84710c9e06942ae41b1885e0d1c0d842a98d7e1da414984e713be185c0cc42958d7e21d2143c35510f9060e1a5818280a314040284209856a074c1ce83d90351031e3cc82bd018e14f428f42058d7e107421482bb175d03a603b80e8815702ac1c741cb9f7201dc79b41c1886e13c20dec8bf11a222ec25641b18bee31920d7c5a5050d067638a83610b4a155a074c01301d105ce08985f50ae505ae011849f02d606740b9876f0a4905263b683fa826f0eac49940e59266139c3b482930a761bb2057c0e5015d039e01384ed0381036672e80351ce5032e73280350a1d02763fd88eb11a212344e087a10b1a13fc04e40c380f61a9a03ac9c10b1a1e8427f823b004e01d205dc07f0c3102762a584a90aca12fc22e408d8bc61c0202fc01d00fe2aaa002c06f000a411a022c02d13fd0106037843f09a1001603790970d3a001402f801500de01143d0823b09fe009c0468f4b00f6191c13190c3238a00bc0bf86b9008102364e0808d0d4621f42538753097102360378f90808b02e4002848d094601bc4e084790c9e16fc28e92970eda1222002c06f20b201bc04e805f002a128c1728005008a01bc7f28875176221f45bd81d303f608e419a82e70cde0c24189920f0eda2d1c23980bd027e0aa2022c0a3011a011204ec05f005a0054037809d234e470c03f806f087e1fec4688be3098a470435c836b02fe471204ec06f08ce0efc25182e5000a011404680ba812b01bc84b405f89460b94002805e811b02340378095005615c204bcbb1056a078c21d409580de15c40378f9117620ad451c8c6904a60244102809d1875023603786ab00be01fc01680950ef6023204ac3710a450236037909480bf01bc741405595ae10dc037870b14361db40e5875d027e0ca41ea805f09ba11cc30e81a8808b01bc15880bb0d56026c0de80451d763d2c03784c70102296c01790c3087e4aac0d783c30529011603782b10d5601147578f3f00aa3efc43a86a30d7a461c1f38c110df611fc241405580de306c46884632311011603786ab010201540468045012a1a8c78584c70d4601bc52d802f02a23e92022c08100de304417984c514b6205c43480c304f623dc022809681873c2c5d882b510fa052421d4095810201bc8008f7710ea21f426386bd066a1ec4928888f0a2902360378e6b1caa2ec435184c704723bac3d8855e80ab01bc3558081018618640ad802d1836219c44787eb000e234445d82f30c26202c40882c5061604dc26380e701b20c644cb809508fe08240d8847b08f20154065858d09fe0232185c06f08c609bc7bd42c580de10fc7bb924f098e189c3b240c380de1aac72a8eed00de030c77586b9087e118c4688645062612ea061c4c701020bcc5c5827b14b6205c4348913012e1b3c10680c30dfa08e458884ae837b01bc04d905900de411c03782b10d5606f40378f9102761a8c43e909b212a0cd41c986e705e506f621f806f0d5602040de815b1836219c44782f30c26165c1b59094837b0214037846703790ac615882c50f3e2c8a162c4bd183e0ac418582c500c2418a162c2b1058a01bc5c4430b85620b14185830f0ade31442c684ff00f60afc5d19070861f10fc4b48f16861701bc8ea806f22ca10fc4b48f59098e01ec62884ff0952231c93889db03660f22162c2b10f3e4142158cc1f044312f40029045000a08840ba82b10ade16342d4901b067a06cc0c483f121210ac60029074844300143d9417580de422a002c4bd000905a6467862e8207006c3184005820600141588221087e01bc051896908fa01ec34e818b2149040e110806f173500161588005020602ec0b4807b1e3105a62b78c510b1a13fc5d1907c820710fc4b4801f11ba125c2b7849918a2169c0ba816902050ac615f822180de0884051879f087e))) (q (ReplayFast.packedGroup 6 0x219c46781d920fd063683f84c70e1a006484085e5140a15942bc908304f62b1c46388d1259e191434783090f4e1d120bec6bd0e3e0284171817d0dd241cc38f8057210105f67c6831302fa41fc0c9818d12d23c6a0c6c9850a0a42120bec2e320fe0c4c00c864511a205f404d80eb04ea218c484417da10a15d423191fa80bf131402f413b83ee05fc0168eda821f029c0ee809a821300d40178e6680d301a412640b58d364352034c05105c6014403481130212026c09d8393016a1a8c43e833505de223c467869b211e4274196907a816b014403481130212026c09d8393021e00240fd82b510fa2ec419a804f03a60bbc04b828f111e09b446783cf016a12fc31389e6827701440348113021e1f4c0fd82b510fa2ec45d5833503a6025c147826d07160f4413e80bd06560ba4443886102fa04ea084c7c100a101a637887d300a2110c34d818d0cd20ad4351887d17620cd411c866f061206ec08481d300d202f4147816704d906ee02884430056003a0c6c69b00a21ffc269887d17620cd411c81090af601a20bec0151d15050e221863282771a84107412fa40600148ea405182760142085c69b2139027612291dc80b71a2c86c4057878e1f8c322840a80a3014402b8111021a0ad443e8bb114720be41a783eb04da02441478259012d015e15a805700a2016c35180f1140e0d9c8ea80050146480a02dc05b00af200443e8051081e015c57f82b1025e0144030907d0d6a01840858aff0d460ad483a81d318d2405c83c8e7d013a3c62097c05706ce014202bc80100ae04bc02840578fae014402b908902fa0a540c6816f0285063604d86a32106042c80c82b5009e074c73f8c69002a00bc3118f1a82fb015c14a907e80af015c0b78051028721bc08b412f825e0184839412f8c56014208dc009002a04ba02bc11b00a20a540a1859313ce1a6c06b8057009e3a1a0a1c29500a225cc085809a82731a6c8fb411b861a4222056d241000a47d204bc2b504f20df4274811b096501a60fd8703086e11cc048405180d2014446f801110de02b404b8143212e050c15a80f1013604e48c9817d22d1050e15a80f101360ac435180030272422c0028081203a47c47648b9f23a904e615a80f1013604e4331906701020ad4119823910ea1a4c48e8b5f0d52212c434820d04ea09b41c5818d039a2ce456e4139856a03c404d88750d2608cc077891d0d522dec0fd8add03de2ce2077d0750002406a056c06900a2237c5bd82b501e20ac40e9820918d217ec015861f0c3a050a04bc069012e0142034c287015a0ad443e8bb114720d3c1f5813901221a4c1cc830507a609b2028c05100b7425c34d908080a321bc108801100d20a540289085204240dc41b908e80a301a4437821100220a543eb82b5013621d40fd869304f221f45d8805b066a014434d906480a3014483f859b203239fc04081bb05dd014614e805101de164c80d429da04a20dc8494069852a2ec415a81d30e0609641048c690afa01a42fd42998006412a126c69b20d9091634d91ea842f1a6c879419d8d3648f20c0c5e3214901b607e801f00d9050634d8f5a808f1c2c02341098cde0c4c8514047842e011a061c5db11ee0cc2035c6870ede127430840698d02202408480e080071a6c034806f10be01a4167800280d3411c34e87d700d2000c0358419013605040c080c300061ad482282450499060635e83ad053e1fa4030914e828301a41d9800280d7000c17b80698d3a01a40c087d7000606740a0903d053201843cf806a8533128c04d8fbb0a0a23242c692d316ca147432a837280d70674251818100d210343eb843f0cd2128c04d808100060934362891d0a9e0c2c4808355046a01ac07b424d9d4a0d747dc424585aa0f84030809b1f760d74296419d8fae000c0a0820122a606748b542018d7e072e21f92d8833b018416a41418fae000c117903c80d31a740c080030fae2bfc04d819d039640f415a8141176221f448e8a39069e024413c83990a8201a463084e883970a1c81e419d9002454a0c0c69d030105161d581110e2e2a341658a8106a605120c0d03d0006054608882d4828b0c842fb814d050a08f2056c2b5015a1a4c4b0412f805e0ee208dc67903dd0336087819c81871e7c81e40038fae1bdc001408380de0692001c7d3000601bc8214003a07e2c84066904f01061f5c06182b1000603c408282a109fe143408d90470726179c1228ba702a1020e3eb80830185046e21f848f028a4ac2061d03f01861f5c0018181081a026c08d904f05321ad40978f85049a1b82097c09b07260804097824d03950a6604d82990b4612d41268ea51d5a2eec46884f88533026c1008e77096a09361ae90448403026c7de865901021b142a782008303411c06187d70006413c066818116421ad41c98245025e05460a89010848b3eec000820182a23e720c0c7d701862c8435f80f10402060415084ff1cee3e140748f128397054474740cd8006409a061d03f209e1f5c0018aff081a026c08d80cd0d6a05f45aa80810dc2030c81e417d872621f419a82ef11222d7c822411b800a45fa066c0030fae2bfc04d864b2089025e57f82988007000c3eb8083056205f4590408395fe0ac2001c0830fae025c3718005209e1ad400186a6812f025c81f409d805e188a04bc7d70106025c590816f013a) (q (ReplayFast.packedGroup 6 0x1af402a838b0d5e09c41568275041a08e411a8713069a0f6c3d185d5153a279a02ac8d5111e219c1778335046e08d429082b30472083413a816500a9006600c83610d7a016400692a880b308dc07b838502da19dc2e381528033000400c891f024e0e2c4f388d510ce01f42a2811708222cec0db827505420ab402c802b089a0d3449f405980721af40bf858711de3a240428f250a0e03a202bc039026900660008019089a247c46a888f05de0cd411b82350a420acc02ac257012100662a281170d7a006404d8411005623bc73a86bb0c3240e200cc001115a235409388eb10ce223c17682ef250a0cd400c802b082203ba00cc6bd0002119c47780550032424202ac23511de08e4061400180020a62022c48b01250006000906500023e34000805700b20154022907f2112421405d801d015a0c4c055809f0136289c78d40ad8886421c30a8128815705a4231409f8a0a218c2e9404580aa00040558e7f00fe005401687fb11a2011444788670c26421418485ff17c6174457a90830af613148394047808e027a051c7b9090d015602a800100ae028c840907f015a007405dc04f20e502b62f1908507ca226480c40a38002057c02c8001211202ac840800101461f1c84240a38bc601fc76f80a30a0a0c241898be90a8e3b82055c00100ae41fa051cedf02d213e204fc22d0aee06bc1cb84a1076e095c0bc81bf065202f202bca7700ad023601381330a4a4a9c24d80e7264d015e3e080570002420400080b7210e07dc839405780023c6c53b8077011a1b6c19a8001009e056435f80571132027c0bf8909006a09ec87185d121c9027e87480350bfe010202bc6bf009e226402b92010b5e436202bc6bf00ad023604680011e35023600086bf00ee110415190870c3239fa02ac00100b24222020c7f724c6223c0f6401989be1adc5b58213057a175428f854d0aca1142000c0011f12028c1588041000201bc02a91e71d9200540468431025e01bc8f9802d00fe1e0c52d86d3098a00648f8408d856201bc0008ec9005a00548f3807f1eb205f432d812e80ab028c15880410002023400e8e7b00aa0ac473d801d0f8e419a046c04101460ac4000809f0862474c338808c813f010405182b10002198404f80010562198419f848d13821e842c6864f14da11742b28a1d05621a9c76340a3800201bc83480a30f3e0164078810508da1ce4082851101e20ab415986bf0dd610fc56b84370546077c0e3809101ca0f8c197828f076a0f7a051c79f000205dc05182e1020a13fc07882a101d23d52051c06f0156160a04fd1d3011b02347624055811a47aa020c00100b241c200cc4370d720a4c1d3400180b2000400c82210082015421f80a3086e1c2c1b5876d143611d409f84dd08f214c4258847f0472094c18487c5013e10d2051c7311f2d0106020805580de00147fb4041808201540d0876d14363f8c32f813f0b1a137406b84b119b623aa02ac13b1f1501060be8fe8803300640378f910d7e10fc39882a31f2d00660bb8f8a800301640008019003a010402a802d211e001403f80bb02b61fec433888f15f6184c2b2830915ea023492c405584423a1a020c019003a000402c8041015a01543e3800480ab01640008019031a05d4020873100de028c21f8ad7030601dc03e809b1e3a424450d82a30eda070402a85a7027e011c178843283071cc4016801d02b61fec433888f15f6184c2b2830915ea4242056c02d00de00740568731212601fc02287fb10ce223c57d86130aca0c2457a90a68083007411080411d02001403f85050bc61cc41608ba307ca163450d8e98808308847454019800208840c6806f00b204bc00c8ed5002a486c046920680330634000806f025e088402c8019002a41f43e3907480333b3c76c807f0bc6032c23086c4800306343cf800100de0064051879f01e204141568411056611b40158ad7086e06d40e98090803301bc3cf8ed10d7e03c4082846d00323d8c0dd912700fa186402040198f3e0062000c18d00b2060c08280f108da01bc05184110d7e1cc421f802b03760b0415190390002408a0c1c01903060414078846d08c2066c78c8cd7037640b20c1c10509fe03c423682ad05421a947b381bb225a201c870859d030606d40e9c28f076a2cea0ddc0f1055a0acc08286bf0535006608284ff01e20a8435f801900ee03a421f80cb05460b5a0cdc2c1202d032e16080ca831b05dc0bec263027505de22b848d1382019c308874b0729057e00a8e7e82b3007400c8f5e80af007402b413b80de27043d0848902bd02ae76480611d89016602c86f720c902a600e907280b332d402c8298810b428c30c8e8680b31bdc1af808520e6077405580590d6a1af47c6902f00fa04ec0bb4085a0e6021402c86b520fe3e3478d8e7f00fe00b417187ef255e02a404d819b2106082c84240a9a10239fc35a835d2109021602c86b5010a41fc7c680a91cfe131c01682e321022b4c4cb81e1210501660be80590b923c6a02cc17d00b205620b7cb791fd9056678d844d02b2026c0ff884e82b305bc44c836280b3110c053810f12d2181c2cf8f071ebe3da438c80590a9200d40ac8f2a80b301647b5417d82fa06340bbc177210d0636171817d210e41cc38686bd031a026c42780eb07620ab413a81ff05861edc3d185fd0baa0ef411a823924fa) (ReplayFast.packedGroup 6 0x2d6141825b0b6100fe01b803e808b129c5bd80448167097c24f844e807f00fc139407384be01ca009c0130c4502b622280ec814f01bc24440a383aa1b2204cc1110c49024e2cf9042811b00f4084405d80ba0002042c06f140d020e0289154800f081c003406980d20002028c0510001018e00f81b880af0dbc059405580022bda001c00322b1009e35c8026809f1d2c4e04027804e13bc499829308ca0b343768629079e1e6a00cc7170845000614c8001059e0062019c06f21090066019804f20061a6c0278033003200047f6843f0e2e0b5403889e32001013e0008055009e00cc042405580aa013c019806300320074000819d00ae054404d40578a0601fc01c92b70bd2200a02ac04f0066018c02a804f00c6006400e80010832026c1528a6280ab119c0c980010e36046491e835707c2141c05f809b039e2604624404f8066018c00c801d0002015402b804f243a48b41ab871724521544165913080af00cc00c800100ae03cc0e582d500e21ae48784057800200640318033006a020c03f801d0e2e0d5c11b8235086e08e402b408383960b5403886b92475015601980630032007400083bb0106487487180010832015404d816f054a201a042c0f3042d013e07990e280831afc4b082810ab208aa019c01900c20b54000401980821f7c00c803320e600540278e7e806700cc00c879f08c100ce25a8019803200cc7f0804180020ecc07a800080670064000808300823fa47f2871701e60d5c019879f1f420b2c7f18e65005e026c04088948107015400040478c9a07ca00cc04700c6064c00c8001010648740b7871701e60d5c87180bf0596026c07c84cb08bd020e03180470032000438b80f306ae0b2c36d809b010603d48ff91f90dba4362041d237244a0d7477140638e4a0002023c00100661e7c38b835705aa10dc1178237046a044411c809b00fa011c02bc4f5099a0c02023c02d019500ce100800080330064000804700aa47e48ff91fb0a0a00ca02ac6bd0395011e1d98000808308bc0004033a3f20eb420c88fd0136436401a881c80330bdc000c0010fa6001e0008007006600743ef40078002182c00c85d1008200640428006808301040008007008e026c5d582a10db60cd401c807d0fd64c0444c805714c602d2023c04100320004019800702ba1adc220803900fa011c1488b3b07a2259412c86db13c61bb43a684bf07ba1ac2023c063008d010602a80410032001c0008083012601f404640938d7200e43f687fb0c5e22ec184870b00c6011c14880a28107010400c8001000e020c46a808d813602160318371008d020e433888f0c7e214a02ac0190002001c019804100aa020c3f6862f0612018c1f78047869a011a02ac055010701fc53440558fda219c447863f0fb9011e11a8251046d010602380190d6e0004233866700aa020c35d804080ab1adc22080551e3e07dc1518f2480ab1adc01c807702fe1adc2208084808f000401987de803300640008033000e011c3ef8055011a042a02ac07d00fe026c5138054811b1a6c0468a270136423c26289f4811b00e43fd88d10d363c8c84785030ef1011e3e08018808300e40bf869b0286428a00cc041000223b401980410002001c023801900fe091200cc001000e00cc020804700721fec00c8139000207ac1224047808e01dc4b280610b920502023c6bf00721fec4b2840b0aca07041e440418082001c0008047011a01fc0ce408d8fda219c447869b0126184a023c0410066001c000808d00fe1a6c0239207062615ac2ee408d8002001c020803900661fb43fd8867111e234434d863f008e140c069844702524862023c69b0252491a020c0070002010422080390d7e1a6c02380771e46109c0ff8baa808f05fc22d40418066001c000804700720234020869b012704a4216408d80fa23c2023c44100721afc023817f0109011e03e804701b61042023c07700fa007c06f4033809e001e003801502aa000200cc9650001001e000824d0066001c00c8001011a011c04c803900fe1fec25181130d36024a04cc50300fe044c01c82270ae5011e003808d0032000404c80a70b22000434d84430032481c773836b24862b6c000869b0226110c2338f7506d6011c055c76d0e1e1cfc2398490813305cc4f3408d811a000400c80070132201401c807f0a061a6c0c092b68133140c01c807f0fd64acc42782a101aa07341d886bd0e1a4adc2ea85c50355023600089e7000e000435f84410e3e0212003c0330002001c2f680aa800f001c4f3800080ab01dc4f440078032000400384670349001e0558001000e07dc402400780021f7c00c8083000e00ce3058000800f00042338019000e015406380330156023418980b700821a6c04c408d8156000400c8007011a00040198313015a18d400040ad80ee25e2055c8530001015629484e1071d001e02a80b700721a6c05580070fe62184446863f1ded02ae03b8e56813f01dc0bf4057a3ce015c86740198002006412640939d0e423c83d8503037901660198e5e8033000402c80010c16000448f8001003222b4468809f0126279a04fc50310b1024e35f84410726000446a888f250a021634d845a8033000418680010032016600a81548033000400c860a80ab1a6c736401980aa006400088f10d7a1c642e2810e80ab000446a8867255a)))) (q (q (ReplayFast.packedGroup 6 0x23402c8fa2813f092c62c821c806f0fdc01b409786ee0c7a04ac827185625b2049c41f021a0d1c0b0814f03e2052a047c5890b0901d643a800080d7001c3eb406782ae0e7c1d4405d85ca001a02bc69b235d013e01c8035217d00ae21482d90c59001e002820700a201bc0349065000e2ec411c887d066a21d435f820700a20b8c02e806f00d200ac027809300ce0254028404f840e01440038bb1047221f419a806f03f60ad44378069009e015c0af80668057001c03586f1040e01445d881fb10de025c01581da80d7081c034805100de001c5d8823910fa0cd4054805700cf17fc337405780a20ad451c82e300ba21f402b834d051e13c4136816700d602f202bcbb10e2a0ad443780ff07d60b6412a89fd01c2044c0cf81e5032215842cc8056809f289c2dd4005800a4142024c005008b467c34d9196800b033c037804f04de00148e191cd008a46ec1588ebf002a01248d483c1239e009c7a7807b112a00bc32390c68093005413791cd008a46ec03791c30d7210fc2b584170156473c7a7807b1441011603791c300ce07dc8d44005840e033c027826f0d72012415880050142027c1e080270d8e011473c808f00ea13dc323865d02fd011613783c1004e1b1c0538563040e1b5400280450146415c24689c109d641842c6875503f215942f188e910522faa051c005237a47447608f510bc601ec362802f0c8e432204fc0cf009e01241378207000a417c037833b20ae414c35c80c301563c5203ac0151f9a01d47a4408f81be3f4a024c207019e01bc027826f0d722bfc0628067040a028c36a80a10092030404f404984de01bc033833b09ca2bfc35c8497020a1434288826b009213640e289c317ba2bcc0478f14813f3f3c75d91c51e9601d6016809e809f033c06d804f06be081c002807520ad037e8de87c723a1013e06d80cf08ae1afc4ce804f0971036e067820701b6037c8298207000a0ac44cc80e30d7a172c36a905720b6081c2628bed08021fc2071c2b11332416c103800520ae146c83040df80de159419d8af509e21db41bf842f09a9001603780052371036e067843f0d7e0a8c0608228815724cc149838b0bc24a143d386f9111d018e33f881901fa007c0b184bf0c5a09d403140958af602ac0048094819f417434d9054818b277c44084e70ed22e043108199055203f423640c1a0be07dc82940bf817e3ea403b8f2e817f01e434140b3803a07f41f48438812b15ec52381e703b6180429c80c4810b425c01fc06120f5004e01f801308821afc38f869d08b5006622b899d0cca1cbc25c4013802600fc13782fa802732ac0098019007d004e4a4801305f6119c07180bf05621a7479180e7099201ec52d907a80331bd42c580b3003210843b6806b09860ff436f406b8e160a5c0a44019804a0c940bd80190446096c193403f8026089417d803f0d7e01ac012828b0cf60e4457f80da80d7089400982fb007e033c35f806f00d6039404a8f21213e255c199907901821f54042851306da09dc4a68f92812b039403582fb007e1afc34e8f2320f6006c79190a30ad616d466287d480d70bec01f8123023e048425e84bf04ea183434e80df1e4500fe17d8013012a0094092806b0d3a00fc83d406b824a01aa04ac2fb01c61a74847809520f63c8c851856b0185037e743890b1f2901ce12f8743093e01cc1c186b081b70aec17a812a81ab1afc10140cf851a2bfc1c88b3b07ee0aec16985b080d701bc03540c380f622aa05fc4fd05620352059c693040501ae014806b091a149201fc08511bd00de16982ba8027004c38d850b001a0a7a00cc0250165004e00983230e22006414686b90b2a088a00cc0130646006400485aa8033036c19187110a5611641d08399012207443ba8167019d004e39280130d7202fa009c0e90026006406180650d3a035c84b803724863dd40c485b51ff500de03280bb006e2d12009c01900ca035c34e803f05f610142158013240d030e03282250132030c06380cb0d26037a065c0f312c20a0c201867301220c6c1a382fe818f19d432685ad01d9006600c80bf83960bea00cc065003203d4293869f0d3a035c1129097017e031c81892432492491c7ba84cf0bce304a063c52700ca1a745a28b5f01021fec06581d6803300641d58111054e1a4c54080c681eb1a7417d840520f500fe34f869d2452101490640378a4e179401b87ef078a4abc0ec894e806f00dc018803f1ce2288473740f3875609c2020c2a70d7e026454b89610506100c048831b05fe0d1c4a385f10081037e1d580990a120b2c02689470cea193425280ec818f037c0a6823c80cb0a9c145802504061bd45e68b8f0d26031c31682df01220e8426182b707fa1d9c08383070d020192078c3ab05962a042dc40ef8d2609a418040ed875604440d440df8e2e0a0c13480df012103a660f82fa81cf00c428c40e581ae2e6a071c69f080a11aa06fc353060d036e141825b0719031e01283ab054e2f3416584c3018e0ff404840d78d3e00ce34e803281ab3c6c00d907281931adc26f80c881a728945158b6a80273b547b2921b0026484a065c18b0bc61b1451080311cb1031e141821f05a609b205bc14d012207a405b40c385120e741ba40bf8d7e48bc89992351596228205dc6070c1240c205bc0e301ba14dc16d40b382f6087a039c0730165) (q (ReplayFast.packedGroup 6 0x29c78a4037a0ae3cbc231911480673e1c013802d002e1afc1c88b3b006e00cc020838d017e1d4482f4033804e0e4459d803707163e1c0168017043a414478a830900ee1c82013cc1f1cf100360048055087e25aa004c009001a08ec0198027019d0036013803300b60032019c05f0d3a00fc0064027804e0036006869f001a00cc023400d809a0024006804700ae013c037800920aa09fc821404d954a0132030c06f019d0136023806f20a9011e006906905fa1a7c026804680bf0d9c17d405984921af403340398072016202bc00d000d013e13f8068804f1514026400d804e1a7c027800d0d85013e0278061004e003408683670c85013e02f8027821a0034027811505ca15b403090bd218e1a6c1b390be801b013c013800d022a470c02b804f022a072c35c91c100e20d9c8d34057809e009c006811500ad017e08a8b9a804f1a7408a9097001b12dc013800d0fb2018c02780650222045402f9057078601b404d864b0102018c013804f00ca01842e086c5005e06cc75a406d80c6013c55284a300c6013c032800300c2044408a91a30136046c0b58eb680cb009c388800d00120904153832313a6088c25b869901de05c41a9838680bf009c3888394804f009c02f81150d3a021202fc02700c2013c829402780be018c013804f001208ec82a88370e4a415a013c065009e018c08a903d0d960054013816b1cf10196031804f022a01cc03286d080c7018434f8242804f16f4013405f82221c9404d80130c7640a202dc06120a5013e08a804d8152014201cc0b9007202340168e94807b02e401680d88057092435f80a3049e034c0158ab701422cea015c24f0d5a3084611815680370074262861a800b11142e08005202640f4037844500563c5413d8339003500ae038801f1cf200bc251806f20b2131422285c10aaa026c81e805f1f0e001c20c814520c20cec28d400588ce0464015903d000a40f4037905900e210fc251803d0b9a417c0d88711008601fc040807b001e3e1c04d8f150a120eac0f18321048d010e26285df14ea159a01ec06f20b2128c2f285e301361064830402ba0aa01bc82c8071087e1314251804d14b6010c1588e79005a3e1c4b58f15005617542f285e3205241841d8803c809b01ec00780251e29010e037905900e213142228043067628c2021c06f20b2010c78a802b0bca178c81483af20c1012e037843f00264164030844512d63c5400d81950e1627cc830401ba0a6006c03d905920be0cec2ec80c320a9012661186ac808f1a6c8e1403d907a404a01dc69b1e9d00ae26386fb14ea177a00fc01f0056003a01ac1a9008e068a015c695040600d40158443007610fc02480de806b10fc17d402b815600ac025803d006a013407e80c504f2003434b8695055e03ec182404d8882026c34a869f181610fc22182bf0882132c07c91811306013421f8be6809b10fc0e785b2806b02ac01e8697001a0c1c366801f074200d201ec04b005602ac221843d087e110420f804d007a0c741c08377057e460427280f90d3e132c4c18975130e265408e805a809b003434b83490605012e055800d0d2e012c0498347007a0c0a025c00d0d2e1a540258307060a0d440c78270809702ac00f83a1073200d60488101050a18b2015c441088600ec82b84410156026c01a802b00aa110c01d8f87003e012c049804d087a10fc2f2804f2346170454e404f809a00740938443007610fc82a404d888600ec21e843f0882007c8d391af003a46e4281803900fa2a743fd83c311a20e6c1d283a30a6a024425f91c105ba069c974404b9f0e01f41c58443087a10fc22085c3009e073c02591a7235e46e400e8503058a06143f588d1035a4acc1d180d1097e02ba025c441087e10f41c585c3017a17940528b0f003a468a015c0350156007c025842100c600ac03682d1009900ae07e801f0055018e01a804b0156003434b830304c210bc21480fd088210fc0fe80630bf249b406e86570a66145a031c0fd003e18b2026c0fd027a16ea025c00d0d2e012c181804d06f60de4036404d87ea007c1638091079a229a025c0fd079600f410d83f9012100f61c0837f00d900d622080ab0136110c01d800d0d2e007c183830506ee00d4041804d1f0e03f4062803d01220f4c1ea88a6807b110c01d804d1f0e1a5c006830701fa031422091b9010210fc8d7843d234e0c141bb80630b8616ec1f5803d009602ca031c42901fa110c01d843d234e1a5c0068307003e018a026c443007610f48d3801d088246e421f91af0a0600e4040800d0d2e0c14184844300761a54220801f115a2a7493188d10baa0f0c13a83a3071212fc08080b0806b003434b830506120c1c22080ab0136110c01d843d087e007c06d80810bca01342e180e101c6468c00e80c11f0e00d40c3855507e6498a060c3770181038e0708443007601342e184410156026c06d843d0d36065c8d440e1888600ec21f80df8fa64542031c06300560b4406e82c900d9036e22080ab0136003434b8305060e110c01d9153009a110c01d843d0882469400e843f235a0ddc19a85c30b26150c7c380c181fa0304062c3fd07fe0372060c695055e16ea05ec2b9235902ae34b8695084500ee0fa8050806b00d401d8f868153002413f40a780f6040a051c24f04920a3435c8271156e028614b821c80b3) (ReplayFast.packedGroup 5 0x2a006c003000209241a282a701220acc1d08317042a09b2005c003000200840148011000a093c5378ab7000e2ec40a3833500b2009c005884304ce0c240068017001e036200bc7f7131224a4834906b20e2228c837400f807a00bc7c0400da0c639f454d8f8a800f001c04f400b8006000412480a3049e319c31b853f0e11002613f800280030004001400580060014000c051000201bc400806a800b00141458025171e002c00740058006001400c81c30175001600182490146093c5c78005051230840038091056608c41ff8032800f00dc611812d157d0016001824f1762092410e8005156e0a5c1bb809107aa210c0044005856631d2001caa50032415c82a802b001a001404d800720a6000c00e897720be02042f2843f0086416c02e87d920a1001e0158019001a001404d90570c964152001c00d000500160068003000e415401a801920ae005c829841920c20014262905a800b006482b802b0bc6003482a843f0112417c3ec800520b5005e01580170046006482b841920c201ec82a89eb00a5005e00b8f148047415421f800f0046006482b802b083241842f1801100f6132401f8ebd0d8a00bc1ac90c4807f415401ac6b9039500ae0309058801b41540158061040e003482c402b880a415200cc02b00c20062004c009006900ce00486d8801f0024007401980324164015c6bf005601d200cc033003100ee10a8289062e024201bc24b009100ce2a2802b00a1006639280370e4a00640228009040e003401488de8033151435f803f040e00ec019800d08ae199425c8019011d00ce0199054807700fc019820701920102019c009007e00ec01990528077012c023803a809700242208967007d00ee7c3804b0a4e29dc82f85d900ee00ea025c0d5007d011e35f844100960a8c00482e5007e02d482f804d0882259c35f820308ce414c34885d90d363d3c8638079008e180a026c009088200fc4b3804b20a629dc82f80870dad012e00484410fea00fa023c0090d7e078c04a82c30db202dc132825d012e0872020c00d20a900fe1728037800e000a019c4410fe900b603782aa804f055c03a401f8012007a00bc0090ffd0036829800d00062bfc0259056801b01540068017051a0a241458283087e009c1ac8033005a0722019c0bf00de1c4482f8337001200cc82b836d0a4e19742974033815a28c2016c0090d2609a410c800e804f026406380f10d26032a00bc28b1f0e09d4146801700120db47c38e791e2a242c267905a802f415c15880ad1cf2242c78a400d80aa3e1c00680270066415c03f802d002e1fec468803f006e03ac78a84c708c604c48e7403f8bca))) (q (ReplayFast.packedGroup 3 0x1400190970bc6002483d80a71e4640840098299047e00742518b610136002c851802d028a0c24175906c8017001c004907b000a000c84b85e30002004c14c85cd084a427409b906c8013001c0019097000a000400982990012421425e8e87002a00c444a807b08623c8a004c69f0001001e34e8000800b000415f8a948007035c000c00300120002001c0030002001400c8011004a00a4010800d001601bc0078007002e2ec410e8309046a0cd406680390ff623444c48c25013a4194254869b154247da00bc001049e000a003c00700060004124803a800f000c0008007001f000c05180008017003400180010146) (q (ReplayFast.packedGroup 2 0xbea001c00317360002002c00105f6001c004907b000a000c84b85e300163a1c0d9801f2146022c791400b800e002483d8003212e00040098299057e08fc00583590d1241b421290a280170004018843f00260a64003800920f600740019097000a002c7ca807f0036288484e86b908b5002e00380010062) (ReplayFast.packedGroup 1 0xa000465580010d3a1c9435f844100060004009829908b641b40fb907b02ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39778 : (runProg 6 (evenMask 217) (s39778,get4 s39778 0) p39778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h57 h67 h69 h74 h85 h114 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,Z7153,(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4921,Z7738,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5704,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z6570,Z2345,Z2345⟩⟩,⟨⟨(R u1 Z212 1),Z3533,(R (R Z7258 u10 10) u74 74),(R u1 Z212 1)⟩,⟨Z1121,Z5002,Z1121,Z1121⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R u112 Z2478 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z391,Z3759,Z7403,Z391⟩,⟨(R Z1302 u81 81),Z5139,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1989,Z6150,Z1989,Z1989⟩,⟨Z2864,Z6887,Z2864,Z2864⟩⟩,⟨⟨Z634,Z4224,Z7541,Z634⟩,⟨(R u96 Z1451 96),Z5342,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6360,Z2183,Z2183⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7037 u10 10) u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R (R (R Z7184 u10 10) u74 74) u119 119),(R u65 Z64 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4937,(R Z7772 u119 119),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5749,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6618,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z287,Z3613,(R (R Z7286 u10 10) u74 74),Z287⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨Z1866,Z6010,Z1866,Z1866⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),(R Z6789 u119 119),(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩⟩,⟨⟨Z520,Z3830,Z7441,Z520⟩,⟨Z1340,Z5184,Z1340,Z1340⟩,⟨(R Z2029 u119 119),(R (R Z6192 u10 10) u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2958,(R (R Z6912 u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z663,Z4739,Z7585,Z663⟩,⟨(R u85 Z1503 85),Z5492,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u123 Z2229 123),Z6398,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3155,Z7058,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z141,Z3441,(R (R Z7205 u10 10) u74 74),Z141⟩,⟨Z1001,Z4956,Z7802,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z6698 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z305,Z3654,Z7324,Z305⟩,⟨(R u32 Z1210 32),Z5057,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1925,Z6052,Z1925,Z1925⟩,⟨Z2734,Z6815,Z2734,Z2734⟩⟩,⟨⟨Z548,Z3867,Z7471,Z548⟩,⟨Z1381,Z5225,Z1381,Z1381⟩,⟨(R u112 Z2074 112),(R (R Z6230 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2994 u114 114),(R Z6955 u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z706,Z4821,Z7613,Z706⟩,⟨(R u32 Z1531 32),Z5571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6434 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3210,Z7090,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z182,Z3488,(R (R Z7226 u10 10) u74 74),Z182⟩,⟨(R u116 Z1034 116),Z4979,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1761 u114 114),Z5863,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2459 48),Z6734,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3697,Z7361,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1245 96),Z5078,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1957,(R (R Z6102 u10 10) u74 74),Z1957,Z1957⟩,⟨Z2775,Z6853,Z2775,Z2775⟩⟩,⟨⟨Z599,Z3884,Z7513,Z599⟩,⟨(R u123 Z1406 123),Z5266,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2134,Z6294,Z2134,Z2134⟩,⟨(R u123 (R Z3050 u115 115) 123),Z6993,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z749,Z4896,Z7700,Z749⟩,⟨Z1572,Z5627,Z1572,Z1572⟩,⟨Z2311,(R Z6518 u119 119),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7128,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R Z7163 u119 119),(R u65 Z21 65)⟩,⟨Z894,Z4925,Z7745,Z894⟩,⟨(R u32 Z1627 32),Z5720,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6584,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z250,Z3555,(R (R Z7264 u10 10) u74 74),Z250⟩,⟨(R u85 Z1126 85),Z5009,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1845,Z5968,Z1845,Z1845⟩,⟨(R u112 Z2482 112),(R (R Z6761 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z405,Z3763,Z7408,Z405⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨Z1997,Z6166,Z1997,Z1997⟩,⟨(R Z2890 u119 119),Z6893,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z641 u9 9),Z4512,(R Z7548 u119 119),(R Z641 u9 9)⟩,⟨(R u96 Z1458 96),Z5368,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6368,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7042 u10 10) u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R (R Z7189 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R u51 Z945 51),Z4941,(R Z7778 u119 119),(R u51 Z945 51)⟩,⟨(R u96 Z1649 96),Z5797,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6634,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z292,Z3617,Z7293,Z292⟩,⟨Z1167,Z5030,Z1167,Z1167⟩,⟨(R (R Z1894 u33 33) u53 53),Z6018,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z6796,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z530,Z3848,Z7448,Z530⟩,⟨(R Z1354 u74 74),Z5192,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2045 48),(R (R Z6200 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6918,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4751,(R Z7593 u119 119),(R Z669 u69 69)⟩,⟨(R u85 Z1507 85),Z5508,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u123 Z2235 123),Z6410,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3163,Z7069,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z153,Z3447,(R (R Z7210 u10 10) u74 74),Z153⟩,⟨Z1016,Z4966,(R Z7814 u119 119),Z1016⟩,⟨Z1725,Z5829,Z1725,Z1725⟩,⟨(R u112 Z2429 112),Z6707,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z310,Z3663,Z7329,Z310⟩,⟨(R u32 Z1218 32),Z5062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1934,Z6066,Z1934,Z1934⟩,⟨Z2754,Z6832,Z2754,Z2754⟩⟩,⟨⟨Z557,Z3871,(R Z7485 u119 119),Z557⟩,⟨(R u123 Z1390 123),Z5247,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6244,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3026 123),Z6963,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z721,Z4845,Z7624,Z721⟩,⟨(R u32 Z1535 32),Z5579,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3234 u59 59),Z7096,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z186,Z3496,(R (R Z7241 u10 10) u74 74),Z186⟩,⟨(R u85 Z1077 85),Z4986,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u51 Z1771 51),Z5870,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2463 48),Z6740,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z356,Z3704,Z7367,Z356⟩,⟨(R (R Z1275 u9 9) u17 17),Z5097,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R Z2782 u114 114),Z6862,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4060,(R Z7518 u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1419 32),Z5280,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,Z6314,Z2141,Z2141⟩,⟨(R (R Z3077 u52 52) u59 59),Z7001,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z767,Z4904,Z7707,Z767⟩,⟨(R u32 Z1576 32),Z5645,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,Z6530,Z2315,Z2315⟩,⟨Z3318,Z7136,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,(R (R Z7174 u10 10) u74 74),Z35⟩,⟨(R (R Z908 u17 17) u50 50),Z4929,Z7753,(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5727,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6592,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z263,Z3561,(R (R Z7269 u10 10) u74 74),Z263⟩,⟨(R u85 Z1130 85),Z5013,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 Z1850 116),Z5986,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2487 112),Z6766,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3813,Z7416,(R u65 Z449 65)⟩,⟨Z1314,Z5147,Z1314,Z1314⟩,⟨Z2014,(R (R Z6175 u10 10) u74 74),Z2014,Z2014⟩,⟨(R u113 Z2928 113),(R (R Z6902 u10 10) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z647,Z4644,(R Z7561 u119 119),Z647⟩,⟨Z1478,Z5380,Z1478,Z1478⟩,⟨Z2202,Z6376,Z2202,Z2202⟩,⟨Z3141,(R (R Z7046 u10 10) u74 74),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R (R Z7194 u10 10) u74 74),(R u1 Z91 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4945,Z7788,(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5809,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,Z6642,Z2399,Z2399⟩⟩,⟨⟨(R Z296 u69 69),Z3632,Z7304,(R Z296 u69 69)⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨Z1900,(R (R Z6034 u10 10) u74 74),Z1900,Z1900⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6802 u119 119),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z534 u9 9),Z3859,Z7454,(R Z534 u9 9)⟩,⟨(R Z1358 u74 74),Z5196,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2058 112),(R (R Z6206 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2976,Z6935,Z2976,Z2976⟩⟩,⟨⟨Z680,Z4769,Z7600,Z680⟩,⟨(R u85 Z1512 85),Z5537,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2248 48),Z6415,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,Z7075,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z160,Z3454,(R (R Z7216 u10 10) u74 74),Z160⟩,⟨Z1021,Z4970,Z7826,Z1021⟩,⟨(R (R Z1735 u33 33) u50 50),Z5837,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6720,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z322,Z3670,Z7346,Z322⟩,⟨(R u96 Z1229 96),Z5066,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1946,Z6082,Z1946,Z1946⟩,⟨(R Z2758 u53 53),Z6841,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z563 u67 67),Z3875,Z7492,(R Z563 u67 67)⟩,⟨Z1398,Z5258,Z1398,Z1398⟩,⟨Z2110,Z6268,Z2110,Z2110⟩,⟨(R u123 Z3032 123),Z6968,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z736,Z4861,Z7631,Z736⟩,⟨(R u96 Z1549 96),Z5583,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6498,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u123 Z3250 123),(R Z7103 u119 119),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3505,(R (R Z7247 u10 10) u74 74),(R Z190 u67 67)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4993,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u51 Z1785 51),Z5875,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2468 48),Z6747,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z366,Z3715,Z7378,Z366⟩,⟨Z1281,Z5116,Z1281,Z1281⟩,⟨Z1970,Z6132,Z1970,Z1970⟩,⟨(R u51 Z2792 51),Z6868,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z620,Z4092,Z7530,Z620⟩,⟨(R u32 Z1430 32),Z5293,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u10 10),Z6324,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7008,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z774,Z4908,Z7713,Z774⟩,⟨(R u32 Z1581 32),Z5652,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,Z6542,Z2336,Z2336⟩,⟨Z3322,(R Z7141 u119 119),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3382,(R (R Z7179 u10 10) u74 74),(R u1 Z41 1)⟩,⟨Z926,Z4933,(R Z7763 u119 119),Z926⟩,⟨(R u32 Z1640 32),Z5743,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6604,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z273,Z3575,(R (R Z7275 u10 10) u74 74),Z273⟩,⟨Z1138,Z5017,Z1138,Z1138⟩,⟨(R u116 Z1854 116),Z5998,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6776,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z512,Z3826,Z7435,Z512⟩,⟨(R Z1333 u10 10),Z5167,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,(R (R Z6180 u10 10) u74 74),Z2025,Z2025⟩,⟨(R u113 Z2936 113),(R (R Z6907 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z654,Z4708,Z7580,Z654⟩,⟨(R u85 Z1497 85),Z5459,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u123 Z2218 123),(R Z6386 u119 119),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3151,(R (R Z7052 u10 10) u74 74),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R (R Z7199 u10 10) u74 74),(R u1 Z101 1)⟩,⟨Z989,Z4949,Z7795,Z989⟩,⟨(R u96 Z1657 96),Z5814,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z6680,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z300,Z3639,Z7315,Z300⟩,⟨Z1191,Z5046,Z1191,Z1191⟩,⟨(R Z1920 u69 69),Z6044,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6810,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z541,Z3863,(R Z7464 u119 119),Z541⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨(R u112 Z2067 112),(R (R (R Z6218 u10 10) u74 74) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,Z6949,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u10 10),Z4778,Z7605,(R Z694 u10 10)⟩,⟨(R u32 Z1521 32),Z5560,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6422,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3202,Z7082,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z165,Z3460,(R (R Z7220 u10 10) u74 74),Z165⟩,⟨(R u116 Z1025 116),Z4974,(R Z7850 u119 119),(R u116 Z1025 116)⟩,⟨Z1751,Z5849,Z1751,Z1751⟩,⟨(R u112 Z2437 112),Z6728,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z336,Z3677,Z7353,Z336⟩,⟨(R u96 Z1238 96),Z5070,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1953,Z6090,Z1953,Z1953⟩,⟨Z2768,Z6847,Z2768,Z2768⟩⟩,⟨⟨(R Z586 u10 10),Z3879,(R Z7497 u119 119),(R Z586 u10 10)⟩,⟨(R u123 Z1402 123),Z5262,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2125,Z6282,Z2125,Z2125⟩,⟨(R u123 Z3044 123),Z6985,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z741,Z4867,(R Z7693 u119 119),Z741⟩,⟨(R u96 Z1559 96),Z5597,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,Z6506,Z2303,Z2303⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7120,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3514,(R (R Z7252 u10 10) u74 74),(R u1 Z199 1)⟩,⟨Z1113,Z4997,Z1113,Z1113⟩,⟨(R (R Z1814 u67 67) u115 115),Z5943,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3733,Z7391,Z378⟩,⟨Z1292,Z5128,Z1292,Z1292⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u51 Z2804 51),(R Z6880 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z627,Z4148,(R Z7535 u119 119),Z627⟩,⟨(R u96 Z1444 96),Z5305,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6346,Z2168,Z2168⟩,⟨Z3108,(R Z7018 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4912,Z7733,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5686,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R Z7154 u119 119),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4922,Z7741,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5706,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z6572,Z2346,Z2346⟩⟩,⟨⟨(R Z218 u21 21),Z3540,(R (R Z7260 u10 10) u74 74),(R Z218 u21 21)⟩,⟨(R u85 Z1122 85),Z5004,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1822,(R (R Z5962 u10 10) u74 74),Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z392,Z3760,Z7404,Z392⟩,⟨(R Z1304 u81 81),Z5140,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1990,Z6152,Z1990,Z1990⟩,⟨(R Z2865 u52 52),Z6888,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z638,Z4236,(R Z7542 u119 119),Z638⟩,⟨(R u96 Z1452 96),Z5353,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6362,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7038 u10 10) u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R (R Z7185 u10 10) u74 74),(R u65 Z65 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4938,Z7773,(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5785,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6620,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z288,Z3614,(R (R (R Z7287 u10 10) u74 74) u119 119),Z288⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨(R u116 Z2671 116),Z6790,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z521,Z3831,Z7443,Z521⟩,⟨Z1342,Z5185,Z1342,Z1342⟩,⟨(R u48 Z2038 48),(R (R Z6194 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R (R (R Z6913 u10 10) u74 74) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R Z665 u69 69),Z4741,Z7588,(R Z665 u69 69)⟩,⟨Z1504,Z5499,Z1504,Z1504⟩,⟨Z2230,Z6400,Z2230,Z2230⟩,⟨Z3156,Z7059,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z146,Z3443,(R (R Z7206 u10 10) u74 74),Z146⟩,⟨(R Z1013 u52 52),Z4957,(R Z7808 u119 119),(R Z1013 u52 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5826,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6700 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z307,Z3658,Z7325,Z307⟩,⟨(R u32 Z1212 32),Z5058,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1929,Z6058,Z1929,Z1929⟩,⟨Z2748,Z6817,Z2748,Z2748⟩⟩,⟨⟨Z550,Z3868,(R Z7479 u119 119),Z550⟩,⟨(R Z1385 u59 59),Z5230,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2076 112),(R (R Z6232 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u114 114),Z6958,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z707,Z4831,(R Z7614 u119 119),Z707⟩,⟨(R u32 Z1532 32),Z5575,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6436 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7091 u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z183,Z3491,(R (R Z7238 u10 10) u74 74),Z183⟩,⟨Z1036,Z4981,Z1036,Z1036⟩,⟨(R Z1762 u114 114),Z5864,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2460 48),Z6735,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3699,Z7363,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1247 96),Z5083,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1958,(R (R Z6104 u10 10) u74 74),Z1958,Z1958⟩,⟨Z2776,Z6855,Z2776,Z2776⟩⟩,⟨⟨Z600,Z3885,Z7514,Z600⟩,⟨Z1407,Z5267,Z1407,Z1407⟩,⟨Z2135,Z6298,Z2135,Z2135⟩,⟨(R u123 (R Z3051 u115 115) 123),Z6994,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z761,Z4897,(R Z7701 u119 119),Z761⟩,⟨(R u32 Z1573 32),Z5630,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,(R Z6520 u119 119),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7129,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R Z7167 u119 119),(R u65 Z23 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4926,Z7747,(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5723,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R Z6586 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z255,Z3557,(R (R Z7265 u10 10) u74 74),Z255⟩,⟨(R u85 Z1127 85),Z5010,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1846,Z5970,Z1846,Z1846⟩,⟨(R u112 Z2483 112),(R (R Z6763 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3764,Z7410,(R u65 Z443 65)⟩,⟨Z1309,Z5144,Z1309,Z1309⟩,⟨Z1998,(R (R Z6170 u10 10) u74 74),Z1998,Z1998⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6894,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4536,Z7551,(R Z643 u9 9)⟩,⟨Z1466,Z5375,Z1466,Z1466⟩,⟨(R Z2188 u74 74),Z6370,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3132,(R (R Z7043 u10 10) u74 74),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3422,(R (R Z7191 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R u51 Z954 51),Z4942,Z7779,(R u51 Z954 51)⟩,⟨(R u96 Z1650 96),Z5801,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6636,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z293,Z3618,Z7296,Z293⟩,⟨(R Z1174 u21 21),Z5031,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6020,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6797,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z531,Z3849,(R Z7449 u119 119),Z531⟩,⟨Z1355,Z5193,Z1355,Z1355⟩,⟨(R u48 Z2047 48),(R (R Z6201 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6923,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4757,Z7596,(R Z670 u69 69)⟩,⟨(R u85 Z1509 85),Z5520,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨Z3176,Z7071,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z154,Z3449,(R (R (R Z7211 u10 10) u74 74) u119 119),Z154⟩,⟨Z1017,Z4967,Z7816,Z1017⟩,⟨Z1730,Z5830,Z1730,Z1730⟩,⟨(R u112 Z2430 112),Z6713,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z314,Z3665,Z7331,Z314⟩,⟨(R u32 Z1219 32),Z5063,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨(R (R Z2755 u50 50) u53 53),Z6834,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z559 u67 67),Z3872,Z7487,(R Z559 u67 67)⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6256,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3028 123),Z6964,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R Z723 u74 74),Z4848,Z7626,(R Z723 u74 74)⟩,⟨(R u96 Z1546 96),Z5580,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,Z7097,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z187,Z3498,(R (R Z7243 u10 10) u74 74),Z187⟩,⟨(R u85 Z1083 85),Z4988,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u51 Z1773 51),Z5871,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2465 48),Z6741,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z359,Z3706,Z7370,Z359⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5100,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1967,Z6118,Z1967,Z1967⟩,⟨(R Z2783 u114 114),Z6864,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z616,Z4068,Z7523,Z616⟩,⟨(R u32 Z1420 32),Z5283,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z6318,Z2144,Z2144⟩,⟨(R Z3078 u52 52),Z7004,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z771,Z4905,(R Z7708 u119 119),Z771⟩,⟨(R u32 Z1577 32),Z5646,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2316,Z6532,Z2316,Z2316⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3375,(R (R Z7175 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z920,Z4930,(R Z7759 u119 119),Z920⟩,⟨(R u32 Z1635 32),Z5730,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2360 48),Z6598,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z267,Z3564,(R (R Z7271 u10 10) u74 74),Z267⟩,⟨(R u85 Z1131 85),Z5014,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1851,Z5992,Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z6769,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,Z7418,(R u65 Z450 65)⟩,⟨Z1316,Z5152,Z1316,Z1316⟩,⟨Z2016,(R (R Z6176 u10 10) u74 74),Z2016,Z2016⟩,⟨(R u123 (R u113 Z2930 113) 123),(R (R Z6903 u10 10) u74 74),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z648,Z4648,(R Z7563 u119 119),Z648⟩,⟨Z1485,Z5389,Z1485,Z1485⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨Z3145,(R (R Z7048 u10 10) u74 74),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,(R (R Z7195 u10 10) u74 74),(R u1 Z92 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4946,Z7790,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5810,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6650,Z2401,Z2401⟩⟩,⟨⟨(R Z297 u69 69),Z3633,Z7310,(R Z297 u69 69)⟩,⟨(R u85 Z1185 85),Z5036,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1905,(R (R Z6036 u10 10) u74 74),Z1905,Z1905⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6805,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z536 u9 9),Z3860,(R Z7457 u119 119),(R Z536 u9 9)⟩,⟨(R Z1359 u74 74),Z5197,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2061 112),(R (R Z6208 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,Z6937,Z2978,Z2978⟩⟩,⟨⟨Z681,Z4773,(R Z7601 u119 119),Z681⟩,⟨Z1515,Z5554,Z1515,Z1515⟩,⟨(R u48 Z2249 48),Z6416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7078 u119 119),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,Z3455,(R (R Z7217 u10 10) u74 74),Z161⟩,⟨(R u116 Z1022 116),Z4971,(R Z7827 u119 119),(R u116 Z1022 116)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5843,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6723,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z323,Z3671,Z7348,Z323⟩,⟨(R u96 Z1232 96),Z5067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1948,Z6084,Z1948,Z1948⟩,⟨(R (R Z2759 u50 50) u53 53),Z6843,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z564 u67 67),Z3876,Z7493,(R Z564 u67 67)⟩,⟨(R u123 Z1399 123),Z5259,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2113,Z6274,Z2113,Z2113⟩,⟨(R u123 Z3035 123),Z6970,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z737,Z4862,Z7689,Z737⟩,⟨(R u96 Z1556 96),Z5585,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6500,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3261 u119 119),Z7104,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3506,(R (R Z7248 u10 10) u74 74),(R Z191 u67 67)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4994,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1787 u33 33),Z5879,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2471 48),(R (R Z6748 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z374,Z3716,(R Z7379 u119 119),Z374⟩,⟨Z1283,Z5120,Z1283,Z1283⟩,⟨Z1971,Z6134,Z1971,Z1971⟩,⟨(R u51 Z2794 51),(R Z6874 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z621,Z4100,Z7531,Z621⟩,⟨(R u32 Z1431 32),Z5298,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2161 u10 10),Z6330,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u116 Z3092 116),Z7009,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z775,Z4909,(R Z7714 u119 119),Z775⟩,⟨(R u32 Z1582 32),Z5658,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6544,Z2338,Z2338⟩,⟨Z3323,Z7142,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3384,(R (R Z7180 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R Z930 u81 81),Z4934,(R Z7765 u119 119),(R Z930 u81 81)⟩,⟨(R u32 Z1642 32),Z5744,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6612,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z284,Z3577,(R (R Z7277 u10 10) u74 74),Z284⟩,⟨Z1140,Z5018,Z1140,Z1140⟩,⟨(R u116 Z1856 116),Z5999,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6778,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z517,Z3827,Z7437,Z517⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨(R Z2026 u119 119),(R (R Z6182 u10 10) u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2937 113),(R (R Z6908 u10 10) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z656,Z4720,Z7581,Z656⟩,⟨Z1499,Z5476,Z1499,Z1499⟩,⟨(R u123 Z2223 123),(R Z6388 u119 119),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3152,Z7053,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3436,(R (R Z7201 u10 10) u74 74),(R u1 Z102 1)⟩,⟨Z990,Z4950,Z7798,Z990⟩,⟨(R u96 Z1658 96),Z5815,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z6686,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z302,Z3641,Z7319,Z302⟩,⟨(R Z1199 u119 119),Z5053,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1922 u69 69),Z6046,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2724 113),Z6811,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z542,Z3864,Z7465,Z542⟩,⟨Z1372,Z5211,Z1372,Z1372⟩,⟨(R u112 Z2070 112),(R (R (R Z6220 u10 10) u74 74) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z6950,Z2988,Z2988⟩⟩,⟨⟨Z695,Z4779,(R Z7608 u119 119),Z695⟩,⟨(R u32 Z1522 32),Z5561,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3206,Z7085,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z179,Z3462,(R (R Z7222 u10 10) u74 74),Z179⟩,⟨(R u116 Z1028 116),Z4976,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1753,Z5852,Z1753,Z1753⟩,⟨(R u48 Z2456 48),Z6730,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z346,Z3680,Z7354,Z346⟩,⟨(R u96 Z1241 96),Z5071,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1954,Z6092,Z1954,Z1954⟩,⟨Z2769,Z6849,Z2769,Z2769⟩⟩,⟨⟨(R Z588 u10 10),Z3880,Z7498,(R Z588 u10 10)⟩,⟨Z1403,Z5263,Z1403,Z1403⟩,⟨Z2130,Z6284,Z2130,Z2130⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z6988 u119 119),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z742,Z4875,Z7696,Z742⟩,⟨(R u96 Z1560 96),Z5603,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,Z6508,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7121,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3528,(R (R (R Z7253 u10 10) u74 74) u119 119),(R u1 Z201 1)⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R (R Z1815 u67 67) u115 115),Z5951,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6753 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z3735,Z7400,Z379⟩,⟨Z1293,Z5133,Z1293,Z1293⟩,⟨Z1975,Z6139,Z1975,Z1975⟩,⟨(R u51 Z2805 51),Z6882,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z628,Z4172,Z7536,Z628⟩,⟨(R u96 Z1445 96),Z5306,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨Z3109,Z7019,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4913,Z7734,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5692,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨Z3327,(R Z7148 u119 119),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7155,(R u1 Z8 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4923,Z7743,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5707,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z6574,Z2347,Z2347⟩⟩,⟨⟨Z247,Z3546,(R (R (R Z7261 u10 10) u74 74) u119 119),Z247⟩,⟨(R u85 Z1124 85),Z5006,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1843 u52 52),(R (R Z5964 u10 10) u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2480 112),(R (R Z6759 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z403,Z3761,Z7406,Z403⟩,⟨(R Z1305 u81 81),Z5141,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1993,(R Z6156 u119 119),Z1993,Z1993⟩,⟨(R Z2866 u52 52),Z6891,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z639 u9 9),Z4440,Z7545,(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z5357,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6364,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3128 u57 57),(R (R Z7039 u10 10) u74 74),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,(R (R Z7187 u10 10) u74 74),(R u65 Z67 65)⟩,⟨Z936,Z4939,Z7775,Z936⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6626,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3615,(R (R (R Z7289 u10 10) u74 74) u119 119),Z289⟩,⟨Z1165,Z5028,Z1165,Z1165⟩,⟨Z1873,(R Z6014 u119 119),Z1873,Z1873⟩,⟨(R u116 Z2672 116),Z6793,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z522,Z3832,Z7445,Z522⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨(R u48 Z2041 48),(R (R Z6196 u10 10) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R Z6914 u10 10) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z666 u69 69),Z4742,Z7589,(R Z666 u69 69)⟩,⟨Z1505,Z5501,Z1505,Z1505⟩,⟨(R u123 Z2231 123),Z6406,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3157,Z7061,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z147,Z3445,(R (R Z7207 u10 10) u74 74),Z147⟩,⟨(R Z1014 u52 52),Z4958,Z7811,(R Z1014 u52 52)⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6705,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z308,Z3660,Z7327,Z308⟩,⟨(R u32 Z1215 32),Z5059,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨Z2749,Z6829,Z2749,Z2749⟩⟩,⟨⟨Z551,Z3869,Z7480,Z551⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨(R Z2997 u114 114),Z6961,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z718 u74 74),Z4839,Z7615,(R Z718 u74 74)⟩,⟨(R u32 Z1533 32),Z5577,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6438,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3225,Z7092,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z184,Z3493,(R (R Z7239 u10 10) u74 74),Z184⟩,⟨(R u85 Z1070 85),Z4983,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1763 u114 114),Z5865,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2461 48),Z6738,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z353,Z3701,Z7365,Z353⟩,⟨Z1254,Z5091,Z1254,Z1254⟩,⟨Z1959,Z6108,Z1959,Z1959⟩,⟨Z2780,Z6856,Z2780,Z2780⟩⟩,⟨⟨(R Z612 u74 74),Z3886,Z7515,(R Z612 u74 74)⟩,⟨Z1413,Z5269,Z1413,Z1413⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨Z3052,(R Z6997 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z765,Z4900,Z7702,Z765⟩,⟨(R u32 Z1574 32),Z5636,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,Z6522,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7130,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3359,Z7171,(R u65 Z32 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z4927,(R Z7750 u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5724,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R Z6588 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z261,Z3559,(R (R Z7267 u10 10) u74 74),Z261⟩,⟨(R u85 Z1128 85),Z5011,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u116 Z1847 116),Z5974,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2484 112),Z6764,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3787,Z7414,(R u65 Z446 65)⟩,⟨Z1311,Z5145,Z1311,Z1311⟩,⟨Z2004,(R (R Z6172 u10 10) u74 74),Z2004,Z2004⟩,⟨(R u113 Z2924 113),Z6898,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z644 u9 9),Z4620,(R Z7557 u119 119),(R Z644 u9 9)⟩,⟨Z1472,Z5376,Z1472,Z1472⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,⟨Z3133,(R (R Z7044 u10 10) u74 74),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,(R (R Z7192 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R Z957 u17 17),Z4943,Z7781,(R Z957 u17 17)⟩,⟨(R u96 Z1651 96),Z5805,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6638 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3619,Z7302,(R Z294 u69 69)⟩,⟨(R u85 Z1175 85),Z5033,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6026,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6798,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z532,Z3854,Z7452,Z532⟩,⟨(R Z1356 u74 74),Z5194,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2048 48),(R (R Z6202 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6931,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4758,Z7597,Z671⟩,⟨(R u85 Z1510 85),Z5524,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2242,Z6413,Z2242,Z2242⟩,⟨Z3179,Z7073,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z158,Z3451,(R (R Z7212 u10 10) u74 74),Z158⟩,⟨Z1018,Z4968,(R Z7823 u119 119),Z1018⟩,⟨(R (R Z1733 u33 33) u50 50),Z5831,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z315,Z3666,Z7343,Z315⟩,⟨(R u32 Z1221 32),Z5064,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1941,Z6074,Z1941,Z1941⟩,⟨(R (R Z2756 u50 50) u53 53),Z6838,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z560 u67 67),Z3873,Z7490,(R Z560 u67 67)⟩,⟨(R u123 Z1395 123),Z5253,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6260,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3029 123),Z6966,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z724,Z4853,(R Z7627 u119 119),Z724⟩,⟨(R u96 Z1547 96),Z5581,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z6494,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3236 u59 59),Z7099,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3500,(R (R (R Z7244 u10 10) u74 74) u119 119),(R Z188 u67 67)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4991,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u51 Z1775 51),Z5872,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2466 48),(R Z6744 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z360,Z3708,Z7374,Z360⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5105,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1968,Z6126,Z1968,Z1968⟩,⟨(R Z2785 u114 114),(R Z6865 u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z4076,Z7526,(R Z617 u74 74)⟩,⟨(R u32 Z1425 32),Z5284,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,Z6320,Z2150,Z2150⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z7005 u119 119),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z772,Z4906,Z7709,Z772⟩,⟨(R u32 Z1578 32),Z5648,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2318,Z6534,Z2318,Z2318⟩,⟨Z3320,Z7138,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3378,(R (R Z7177 u10 10) u74 74),(R u1 Z38 1)⟩,⟨Z921,Z4931,Z7760,Z921⟩,⟨(R u32 Z1636 32),Z5731,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z6600,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z269,Z3566,(R (R Z7273 u10 10) u74 74),Z269⟩,⟨Z1133,Z5015,Z1133,Z1133⟩,⟨(R u116 Z1852 116),Z5994,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2516 113),Z6770,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,(R Z7419 u119 119),(R u65 Z452 65)⟩,⟨(R Z1328 u10 10),Z5160,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2021,(R (R Z6178 u10 10) u74 74),Z2021,Z2021⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z6904 u10 10) u74 74),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z650,Z4656,Z7578,Z650⟩,⟨(R Z1488 u21 21),Z5414,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2210 u59 59),Z6383,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3146,(R (R (R Z7049 u10 10) u74 74) u119 119),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,(R (R Z7197 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4947,(R Z7791 u119 119),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5812,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z6652,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3635,Z7312,(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z5042,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R u113 Z2712 113),Z6808,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z538 u9 9),Z3861,Z7458,(R Z538 u9 9)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨(R u112 Z2064 112),(R (R Z6214 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R Z6942 u119 119),Z2979,Z2979⟩⟩,⟨⟨(R Z692 u10 10),Z4774,Z7602,(R Z692 u10 10)⟩,⟨Z1519,Z5557,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6418,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,Z7079,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z162,Z3456,(R (R Z7218 u10 10) u74 74),Z162⟩,⟨Z1023,Z4972,(R Z7829 u119 119),Z1023⟩,⟨(R (R Z1737 u33 33) u50 50),Z5845,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6724,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z326,Z3672,(R Z7349 u119 119),Z326⟩,⟨(R u96 Z1235 96),Z5068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1950,(R Z6086 u119 119),Z1950,Z1950⟩,⟨Z2763,(R Z6844 u119 119),Z2763,Z2763⟩⟩,⟨⟨Z565,Z3877,Z7494,Z565⟩,⟨Z1400,Z5260,Z1400,Z1400⟩,⟨Z2119,Z6276,Z2119,Z2119⟩,⟨(R u123 Z3037 123),Z6982,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z739,Z4863,Z7690,Z739⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3510,(R (R Z7249 u10 10) u74 74),(R Z192 u67 67)⟩,⟨Z1095,Z4995,Z1095,Z1095⟩,⟨Z1796,(R (R Z5887 u10 10) u74 74),Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R (R Z6749 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z375,Z3724,Z7380,Z375⟩,⟨Z1284,Z5122,Z1284,Z1284⟩,⟨Z1972,Z6136,Z1972,Z1972⟩,⟨Z2795,Z6877,Z2795,Z2795⟩⟩,⟨⟨Z622,Z4104,Z7532,Z622⟩,⟨(R u32 Z1432 32),Z5303,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u10 10),(R Z6334 u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u116 Z3093 116),(R Z7012 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z777,Z4910,Z7717,Z777⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6552,Z2339,Z2339⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3385,(R (R Z7181 u10 10) u74 74),(R u1 Z45 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z4935,Z7769,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5745,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6614 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z285,Z3578,(R (R (R Z7283 u10 10) u74 74) u119 119),Z285⟩,⟨Z1141,Z5019,Z1141,Z1141⟩,⟨(R u116 Z1858 116),Z6002,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6779,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z518,Z3828,Z7439,Z518⟩,⟨Z1337,Z5178,Z1337,Z1337⟩,⟨(R Z2027 u119 119),(R (R Z6184 u10 10) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2939 113),(R (R Z6909 u10 10) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z657,Z4732,Z7583,Z657⟩,⟨(R u85 Z1500 85),Z5480,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2224,Z6390,Z2224,Z2224⟩,⟨Z3153,Z7054,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,(R (R Z7202 u10 10) u74 74),(R u1 Z103 1)⟩,⟨Z991,Z4951,(R Z7799 u119 119),Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2406 48),(R Z6691 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z303,Z3644,Z7322,Z303⟩,⟨(R u32 Z1203 32),Z5055,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1923 u69 69),Z6048,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6813,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z544,Z3865,Z7469,Z544⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨(R u112 Z2071 112),(R (R Z6222 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,Z6951,Z2991,Z2991⟩⟩,⟨⟨(R Z697 u10 10),Z4789,Z7609,(R Z697 u10 10)⟩,⟨(R u32 Z1523 32),Z5562,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6430,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,Z7087,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z180,Z3463,(R (R (R Z7223 u10 10) u74 74) u119 119),Z180⟩,⟨(R u116 Z1030 116),Z4977,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1759 u114 114),Z5855,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6731 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3682,Z7357,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z5072,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨Z2770,Z6851,Z2770,Z2770⟩⟩,⟨⟨Z590,Z3881,Z7500,Z590⟩,⟨(R u123 Z1404 123),Z5264,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2131,Z6290,Z2131,Z2131⟩,⟨(R u123 (R Z3047 u115 115) 123),Z6991,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z747,Z4878,Z7697,Z747⟩,⟨(R u96 Z1561 96),Z5618,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2308,Z6514,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7124 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3530,(R (R Z7256 u10 10) u74 74),(R u1 Z205 1)⟩,⟨(R Z1116 u21 21),Z5000,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5954,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z380,Z3756,Z7401,Z380⟩,⟨Z1299,Z5137,Z1299,Z1299⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨Z2840,(R (R Z6884 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z632,Z4192,Z7538,Z632⟩,⟨(R u96 Z1446 96),Z5309,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6352,Z2176,Z2176⟩,⟨Z3115,Z7021,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4915,Z7736,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5693,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6566,Z2343,Z2343⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3339,Z7157,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z883,Z4924,(R Z7744 u119 119),Z883⟩,⟨(R u96 Z1608 96),Z5712,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z6576,Z2348,Z2348⟩⟩,⟨⟨Z249,Z3553,(R (R Z7262 u10 10) u74 74),Z249⟩,⟨(R u85 Z1125 85),Z5007,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1844 u52 52),Z5966,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2481 112),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z404,Z3762,(R Z7407 u119 119),Z404⟩,⟨(R Z1306 u81 81),Z5142,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1996,Z6158,Z1996,Z1996⟩,⟨(R u116 Z2879 116),Z6892,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z640 u9 9),Z4496,Z7547,(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z5362,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6366,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7040 u10 10) u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R (R Z7188 u10 10) u74 74),(R u65 Z68 65)⟩,⟨(R u51 Z943 51),Z4940,Z7777,(R u51 Z943 51)⟩,⟨(R u96 Z1648 96),Z5794,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6628,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z290,Z3616,(R (R Z7291 u10 10) u74 74),Z290⟩,⟨Z1166,Z5029,Z1166,Z1166⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6016 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2673 116),Z6795,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z529,Z3842,Z7446,Z529⟩,⟨Z1351,Z5189,Z1351,Z1351⟩,⟨(R u48 Z2044 48),(R (R Z6198 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R Z6916 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨(R Z668 u69 69),Z4745,Z7590,(R Z668 u69 69)⟩,⟨(R u85 Z1506 85),Z5505,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u123 Z2232 123),Z6408,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3158,Z7068,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z152,Z3446,(R (R Z7208 u10 10) u74 74),Z152⟩,⟨(R Z1015 u52 52),Z4960,(R Z7812 u119 119),(R Z1015 u52 52)⟩,⟨Z1723,Z5828,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6706,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z309,Z3661,(R Z7328 u119 119),Z309⟩,⟨(R u32 Z1216 32),Z5060,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1931,Z6064,Z1931,Z1931⟩,⟨Z2750,Z6831,Z2750,Z2750⟩⟩,⟨⟨Z554,Z3870,(R Z7483 u119 119),Z554⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨Z2084,Z6242,Z2084,Z2084⟩,⟨(R Z2998 u114 114),Z6962,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z720 u74 74),Z4843,Z7617,(R Z720 u74 74)⟩,⟨(R u32 Z1534 32),Z5578,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6440,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3226,Z7094,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z185,Z3495,(R (R Z7240 u10 10) u74 74),Z185⟩,⟨(R u85 Z1072 85),Z4985,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z6739,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z354,Z3703,(R Z7366 u119 119),Z354⟩,⟨Z1255,Z5096,Z1255,Z1255⟩,⟨Z1960,Z6110,Z1960,Z1960⟩,⟨(R Z2781 u114 114),(R Z6859 u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4056,Z7517,(R Z613 u74 74)⟩,⟨(R u32 Z1414 32),Z5272,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6310,Z2138,Z2138⟩,⟨(R Z3075 u59 59),Z7000,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z766,Z4903,Z7705,Z766⟩,⟨(R u32 Z1575 32),Z5644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z6524,Z2314,Z2314⟩,⟨Z3317,(R Z7133 u119 119),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3361,(R (R Z7173 u10 10) u74 74),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z907 u17 17) u50 50),Z4928,Z7751,(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1632 32),Z5726,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z6590,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z262,Z3560,(R (R (R Z7268 u10 10) u74 74) u119 119),Z262⟩,⟨(R u85 Z1129 85),Z5012,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6765,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,Z7415,(R u65 Z447 65)⟩,⟨Z1312,Z5146,Z1312,Z1312⟩,⟨Z2010,(R (R Z6174 u10 10) u74 74),Z2010,Z2010⟩,⟨(R u113 Z2927 113),(R (R Z6901 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z645,Z4632,Z7560,Z645⟩,⟨Z1476,Z5379,Z1476,Z1476⟩,⟨Z2193,Z6374,Z2193,Z2193⟩,⟨Z3138,(R (R Z7045 u10 10) u74 74),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3425,(R (R Z7193 u10 10) u74 74),(R u1 Z90 1)⟩,⟨Z967,Z4944,(R Z7787 u119 119),Z967⟩,⟨(R u96 Z1652 96),Z5807,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R Z6640 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3620,(R Z7303 u119 119),(R Z295 u69 69)⟩,⟨(R u85 Z1177 85),Z5034,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6799,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z533 u9 9),Z3858,Z7453,(R Z533 u9 9)⟩,⟨(R Z1357 u74 74),Z5195,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2050 48),(R (R Z6203 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2975,Z6933,Z2975,Z2975⟩⟩,⟨⟨Z679,Z4763,Z7598,Z679⟩,⟨Z1511,Z5528,Z1511,Z1511⟩,⟨(R u48 Z2243 48),Z6414,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z7074,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z159,Z3452,(R (R Z7214 u10 10) u74 74),Z159⟩,⟨(R u116 Z1019 116),Z4969,Z7824,(R u116 Z1019 116)⟩,⟨(R Z1734 u33 33),Z5834,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2432 112),Z6718,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3668,Z7345,Z320⟩,⟨Z1224,Z5065,Z1224,Z1224⟩,⟨Z1943,Z6076,Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),Z6840,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z562 u67 67),Z3874,Z7491,(R Z562 u67 67)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6264,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3031 123),(R Z6967 u119 119),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z735,Z4854,(R Z7629 u119 119),Z735⟩,⟨(R u96 Z1548 96),Z5582,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6496,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u123 Z3249 123),Z7100,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3503,(R (R Z7245 u10 10) u74 74),(R Z189 u67 67)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4992,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u51 Z1782 51),Z5874,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2467 48),Z6745,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z365,Z3710,Z7376,Z365⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5110,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1969,Z6130,Z1969,Z1969⟩,⟨(R Z2786 u114 114),Z6866,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z618,Z4084,(R Z7527 u119 119),Z618⟩,⟨(R u32 Z1426 32),Z5287,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2158 u10 10),Z6322,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7006,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z773,Z4907,Z7711,Z773⟩,⟨(R u32 Z1579 32),Z5649,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,Z6540,Z2330,Z2330⟩,⟨Z3321,Z7140,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3380,(R (R Z7178 u10 10) u74 74),(R u1 Z39 1)⟩,⟨Z923,Z4932,Z7762,Z923⟩,⟨(R u32 Z1638 32),Z5733,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z6602,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z270,Z3572,(R (R (R Z7274 u10 10) u74 74) u119 119),Z270⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨Z1853,Z5997,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6772,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3823,Z7422,(R Z455 u74 74)⟩,⟨(R Z1330 u10 10),Z5164,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2024 u119 119),(R (R Z6179 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R (R Z6906 u10 10) u74 74),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z651,Z4696,Z7579,Z651⟩,⟨Z1489,Z5453,Z1489,Z1489⟩,⟨(R Z2214 u59 59),Z6384,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3147,(R (R Z7050 u10 10) u74 74),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R (R (R Z7198 u10 10) u74 74) u119 119),(R u1 Z100 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4948,(R Z7793 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5813,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R Z6676 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z299,Z3637,Z7313,Z299⟩,⟨(R u85 Z1188 85),Z5044,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1919 u69 69),Z6042,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2713 113),Z6809,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z539,Z3862,Z7460,Z539⟩,⟨Z1363,Z5202,Z1363,Z1363⟩,⟨(R u112 Z2065 112),(R (R Z6216 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z6946,Z2984,Z2984⟩⟩,⟨⟨(R Z693 u10 10),Z4775,Z7604,(R Z693 u10 10)⟩,⟨(R u32 Z1520 32),Z5558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6420,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,Z7081,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z164,Z3458,(R (R Z7219 u10 10) u74 74),Z164⟩,⟨(R u116 Z1024 116),Z4973,Z7847,(R u116 Z1024 116)⟩,⟨Z1749,Z5848,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6727 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z335,Z3675,Z7352,Z335⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1951,(R Z6088 u119 119),Z1951,Z1951⟩,⟨Z2764,Z6845,Z2764,Z2764⟩⟩,⟨⟨Z573,Z3878,Z7496,Z573⟩,⟨(R u123 Z1401 123),Z5261,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2121,(R Z6280 u119 119),Z2121,Z2121⟩,⟨(R u123 Z3041 123),Z6984,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z740,Z4866,Z7692,Z740⟩,⟨(R u96 Z1558 96),Z5591,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2302,Z6504,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7119,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3512,(R (R Z7250 u10 10) u74 74),(R u1 Z195 1)⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨(R Z1812 u115 115),Z5923,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3725,Z7382,Z377⟩,⟨Z1290,Z5127,Z1290,Z1290⟩,⟨Z1973,Z6137,Z1973,Z1973⟩,⟨Z2796,(R Z6878 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z626,Z4124,Z7534,Z626⟩,⟨(R u96 Z1440 96),Z5304,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,Z6338,Z2165,Z2165⟩,⟨Z3105,Z7017,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4911,(R Z7723 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5679,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,(R Z6556 u119 119),Z2340,Z2340⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3392,(R (R Z7183 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4936,Z7771,(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5746,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z6616 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z286,Z3589,(R (R Z7284 u10 10) u74 74),Z286⟩,⟨Z1147,Z5020,Z1147,Z1147⟩,⟨(R u116 Z1860 116),Z6004,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6784,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z519,Z3829,(R Z7440 u119 119),Z519⟩,⟨Z1338,Z5183,Z1338,Z1338⟩,⟨(R Z2028 u119 119),(R (R Z6190 u10 10) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,(R (R Z6910 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z660,Z4734,(R Z7584 u119 119),Z660⟩,⟨(R u85 Z1501 85),Z5489,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u123 Z2227 123),Z6392,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3154,Z7055,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,(R (R Z7204 u10 10) u74 74),(R u1 Z104 1)⟩,⟨Z992,Z4952,Z7800,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R Z6692 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z304,Z3651,Z7323,Z304⟩,⟨(R u32 Z1209 32),Z5056,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z6814 u119 119),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z545,Z3866,(R Z7470 u119 119),Z545⟩,⟨Z1377,Z5217,Z1377,Z1377⟩,⟨(R u112 Z2073 112),(R (R Z6224 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2993 u114 114),Z6952,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z705,Z4816,Z7611,Z705⟩,⟨(R u32 Z1530 32),Z5570,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2266,Z6432,Z2266,Z2266⟩,⟨Z3208,Z7088,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z181,Z3467,(R (R Z7224 u10 10) u74 74),Z181⟩,⟨(R u116 Z1031 116),Z4978,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1760,Z5859,Z1760,Z1760⟩,⟨(R u48 Z2458 48),Z6732,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3684,(R Z7358 u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z5077,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1956,Z6100,Z1956,Z1956⟩,⟨Z2774,(R Z6852 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R Z591 u10 10),Z3883,Z7512,(R Z591 u10 10)⟩,⟨(R u123 Z1405 123),Z5265,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2133,Z6292,Z2133,Z2133⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6992,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z748,Z4895,Z7698,Z748⟩,⟨Z1570,Z5624,Z1570,Z1570⟩,⟨Z2310,Z6516,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7125,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3531,(R (R Z7257 u10 10) u74 74),(R u1 Z207 1)⟩,⟨(R Z1119 u21 21),Z5001,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z382,Z3758,Z7402,Z382⟩,⟨(R Z1301 u81 81),Z5138,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨Z2843,Z6886,Z2843,Z2843⟩⟩,⟨⟨Z633,Z4212,Z7539,Z633⟩,⟨(R u96 Z1450 96),Z5312,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6359,Z2179,Z2179⟩,⟨Z3121,(R Z7027 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4916,(R Z7737 u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5700,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨Z3331,Z7151,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39778 ok39778)
