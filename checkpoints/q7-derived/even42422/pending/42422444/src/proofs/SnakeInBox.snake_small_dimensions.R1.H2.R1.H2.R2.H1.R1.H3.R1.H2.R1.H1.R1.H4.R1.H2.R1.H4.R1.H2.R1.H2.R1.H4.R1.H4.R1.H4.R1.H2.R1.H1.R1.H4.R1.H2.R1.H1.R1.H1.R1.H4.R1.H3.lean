import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26136 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9371729694952907980816) (lf 1138823) (lf 1138823)) (node (lf 19998916654) (lf 7527046293573482151976) (lf 19998916654) (lf 19998916654)) (node (lf 14027448525) (lf 141297579147276) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 1216014783430770703) (lf 7895990173451506008088) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12282290327) (lf 7527172396562072010796) (lf 12282290327) (lf 12282290327)) (node (lf 52232909840411) (lf 88520619114516) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 84628054252200188107194376) (lf 9371657643955939688476) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 891820489163980868) (lf 1777873) (lf 1777873)) (lf 3293515)) (node (node (lf 8191210140627843104910) (lf 7527028273677414498334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 9371909873022863589454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873069) (lf 115456640434188) (lf 132507057873069) (lf 132507057873069)) (lf 878288799225069596))) (node (node (node (lf 11208302727) (lf 6420169582758764707864) (lf 11208302727) (lf 11208302727)) (node (lf 4228243471) (lf 8043591156435308150824) (lf 4228243471) (lf 4228243471)) (node (lf 46734814781461) (lf 141302814277644) (lf 46734814781461) (lf 46734814781461)) (lf 17114833083)) (node (node (lf 44531361898509) (lf 7822239225953552613400) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622745) (lf 8855401020266358947884) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1157515274522755098) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 102815008792731) (lf 6862972507520915324956) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 9371927874227233570870) (lf 1548465) (lf 1548465)) (node (lf 15638241445) (lf 1157554859894734918) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 98967590600869) (lf 7379481342685233922078) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081294923) (lf 9150666044325327929434) (lf 50033081294923) (lf 50033081294923)) (lf 1648386740367253550) (lf 1117004870861127756))) (node (node (node (lf 40134926016521) (lf 7895918115857467949080) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 7822320299542938452008) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 891801246435426318) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711701987074490430)) (node (node (lf 46732801187861) (lf 9150485864056349065240) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 747687708901818404) (lf 8523604059) (lf 8523604059)) (lf 3260715)) (node (node (lf 51129237069845) (lf 7600896313666168111132) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111747322053) (lf 9371927876426256826426) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 1157552661676752978) (lf 66528037642281) (lf 66528037642281)) (lf 3408241)) (node (node (lf 127004935774343) (lf 7600896314765679738910) (lf 127004935774343) (lf 127004935774343)) (node (lf 42336231399437) (lf 1157503178686709768) (lf 42336231399437) (lf 42336231399437)) (lf 9372026984762366017742) (lf 6346391609265000529936))) (node (node (node (lf 13624369291) (lf 8043537104443686584344) (lf 13624369291) (lf 13624369291)) (node (lf 11363464596172608667668) (lf 9372026945722454507560) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901705) (lf 1157509776561881108) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 1252030385236410391) (lf 9372062965723380514840) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 9371873826633658515502) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 882796797234806822) (lf 778321) (lf 778321)) (lf 3522881)) (node (node (lf 34636696870935) (lf 9371873816738053865500) (lf 34636696870935) (lf 34636696870935)) (node (lf 118210990497927) (lf 9372062992111659581512) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579047833768) (lf 909808493555515404) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391869)) (node (node (lf 92919941079177) (lf 8855355976573503766558) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 1157540562082611208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974931) (lf 6420241635954756255760)))) (node (node (node (node (lf 106505) (lf 8043618164838932889616) (lf 106505) (lf 106505)) (node (lf 7315234829) (lf 7379481348182792060968) (lf 7315234829) (lf 7315234829)) (node (lf 16174948553) (lf 91270269943820) (lf 16174948553) (lf 16174948553)) (lf 8523800663)) (node (node (lf 113811198713999) (lf 9297942723055982067736) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 9371846803936382615596) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 882794047717539862) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 7969822190145161576596) (lf 7379454319987958022172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516153) (lf 8043681236124437119030) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 1044942876494856260) (lf 1712289) (lf 1712289)) (lf 3457357)) (node (node (lf 270365) (lf 8043537107742221467678) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 9298276019115222040654) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167116) (lf 7748371182666264117268) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 7895909108658213191704) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 7822239234749645635624) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200349672429617172) (lf 10805493772) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 139654890078426)) (node (node (lf 82209907356971112272592904) (lf 9371765728147973521432) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 8855419034664868462636) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 909815645750247450) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 120409073885339) (lf 7895990175650529263644) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (node (lf 1876165) (lf 141300532691014) (lf 1876165) (lf 1876165)) (lf 3514795)) (node (node (lf 125356406571173) (lf 8855220868584682405918) (lf 125356406571173) (lf 125356406571173)) (node (lf 120410416455883) (lf 9372063014101892137072) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735783) (lf 5829855753602429288464))) (node (node (node (lf 110512261111943) (lf 9297870665461944008728) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702697) (lf 9150485872852442087464) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907479) (lf 945844441963970574) (lf 65427317907479) (lf 65427317907479)) (lf 1056893)) (node (node (lf 117110136348821) (lf 7822347312344609701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 7896107279136445759534) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 1157532867380150308) (lf 8523604047) (lf 8523604047)) (lf 3440941)) (node (node (lf 85835946946058649289785356) (lf 8855274910680699322396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954875284611965122) (lf 9298077857433082495048) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621357445551554600) (lf 141301337997394) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506545)) (node (node (lf 1035923583082487942) (lf 8855274911780210950174) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344237589254090412032012) (lf 725164211529007112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9372026984762097385646) (lf 7526983229984559317008))) (node (node (node (lf 24740957921293) (lf 9371702677753190219800) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482917) (lf 6715398563727063498796) (lf 1482917) (lf 1482917)) (node (lf 14564384969) (lf 1157516373631746068) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 118208171548823) (lf 6420178592157042720796) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 9150666020136072118318) (lf 4228309039) (lf 4228309039)) (node (lf 729169) (lf 909818394999078950) (lf 729169) (lf 729169)) (lf 3227975)) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486430125394151096454) (lf 9150548943038434689100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 81371779465228) (lf 15906726091) (lf 15906726091)) (lf 3506557)) (node (node (lf 128104447402121) (lf 8855364983772758523934) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 1071945231127920648) (lf 131405532684431) (lf 131405532684431)) (lf 16980418773) (lf 7600833256674315042832)))) (node (node (node (node (lf 172045) (lf 9298077826646756917264) (lf 172045) (lf 172045)) (node (lf 103365905588388) (lf 9150368779262130241576) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107619411) (lf 141300398063628) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 113811198828687) (lf 7527082313574408159256) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 8855355984270085161004) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 1157540563022135318) (lf 14698569883) (lf 14698569883)) (lf 3293467)) (node (node (lf 32437673631771) (lf 9150341751067296202780) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 9371864823832450269238) (lf 466993) (lf 466993)) (node (lf 1876163) (lf 1157555959272161348) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 1319069) (lf 7379472335485979164702) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 9372062998708729348180) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 7231862351899992031258) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 927848736225869854))) (node (node (node (lf 7305658333200028598407) (lf 6420178589958019465240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731410598) (lf 9150404808059149271080) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295802005) (lf 1157507577135939598) (lf 14295802005) (lf 14295802005)) (lf 139653681987770)) (node (node (lf 936845490254913678) (lf 8043618169236979400728) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819325083) (lf 9372026947921477763116) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 1044923634571608090) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 120409073868939) (lf 6862999529118679597084) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105505) (lf 9150485882748046737466) (lf 2105505) (lf 2105505)) (node (lf 15638257863) (lf 1157552661139882058) (lf 15638257863) (lf 15638257863)) (lf 3178861)) (node (node (lf 161631296618535) (lf 7379508364282998194206) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416439435) (lf 88520619204628) (lf 120410416439435) (lf 120410416439435)) (lf 132507191861423) (lf 5829873768000938803216))) (node (node (node (lf 110512261243017) (lf 6641584554839210524696) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550856885) (lf 9298077839840896450600) (lf 12550856885) (lf 12550856885)) (node (lf 8191327264458147414166) (lf 1062938032275816462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 116560313385109) (lf 9150512885654113337368) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107357) (lf 7896125293534955274286) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 1157536165915082788) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 85837127663781805736230924) (lf 7896107269240841109532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 1157555961956515948) (lf 128108474212521) (lf 128108474212521)) (lf 3424633)) (node (node (lf 22542605918217) (lf 7600959365160463040542) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 1157516372826439688) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856946257) (lf 8855148803294062952464))) (node (node (node (lf 5167620109) (lf 7895981166252251250712) (lf 5167620109) (lf 5167620109)) (node (lf 12148056213) (lf 8855220876281263800364) (lf 12148056213) (lf 12148056213)) (node (lf 16711885013) (lf 1157533965818052628) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 118209782145159) (lf 7526983236581629083676) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1044926383820439590) (lf 1827037) (lf 1827037)) (lf 3375433)) (node (node (lf 86441664234464075638292494) (lf 9372062967922403770396) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 44535120453701) (lf 9150666036628746534988) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 882795691481792524) (lf 1941613) (lf 1941613)) (lf 3441023)) (node (node (lf 8560118005452542083208) (lf 9298140884738121613342) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125265038) (lf 88520215609356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 138555109966036) (lf 9371720687753653223440)))) (node (node (node (node (lf 565269) (lf 9298275985030361579536) (lf 565269) (lf 565269)) (node (lf 1433647) (lf 7379508369780556333096) (lf 1433647) (lf 1433647)) (node (lf 117661972979906) (lf 141300800765964) (lf 117661972979906) (lf 117661972979906)) (lf 113643749955258445145505848)) (node (node (lf 7600842271574581174410) (lf 6863008534118911098904) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639145) (lf 8855364991469339918380) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 1157555956185153558) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 1270046982769180699) (lf 7379472334386467536924) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564849) (lf 8855401025763917086774) (lf 1564849) (lf 1564849)) (node (lf 128658297356482) (lf 945864784204152902) (lf 128658297356482) (lf 128658297356482)) (lf 3391835)) (node (node (lf 1315079681447624741) (lf 9150359766565317345310) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560226109437932765320) (lf 9372026971011221946454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 882795694837497892) (lf 69826572574767) (lf 69826572574767)) (lf 927848737299611694))) (node (node (node (lf 4899086345) (lf 7379409281792660979736) (lf 4899086345) (lf 4899086345)) (node (lf 3288719377) (lf 7896044225443127574568) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587159) (lf 1157515273717448718) (lf 48934106587159) (lf 48934106587159)) (lf 2072813)) (node (node (lf 1946361877) (lf 7822320290746845429784) (lf 1946361877) (lf 1946361877)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 1071945232335880218) (lf 16980353181) (lf 16980353181)) (lf 3506473)) (node (node (lf 981886983818403978) (lf 8043600157037493141532) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1157555959674814538) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 96218610196615) (lf 7896026205547059920926) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 17247944737) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203773452495) (lf 7600761199080276983824))) (node (node (node (lf 7379454317793767399558) (lf 7527028270378879615000) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1523894) (lf 8855401018067335692328) (lf 1523894) (lf 1523894)) (node (lf 5973401685) (lf 88520216461326) (lf 5973401685) (lf 5973401685)) (lf 3219847)) (node (node (lf 30238650343447) (lf 8043744270026546003992) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 8043708253324154880046) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 1157552658589745188) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 990895282853224602) (lf 8855355975473992138780) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835670185) (lf 738671705165299724) (lf 136904835670185) (lf 136904835670185)) (lf 3539321)) (node (node (lf 89464347826477860678582280) (lf 9150485867354883948574) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556295) (lf 1157533965012746248) (lf 61028197556295) (lf 61028197556295)) (lf 132507192107241) (lf 7379454313390888255504))) (node (node (node (lf 43432789811215) (lf 7379481339386699038744) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 1157552657516003348) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 7822320306140008218676) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 1071947981584711718) (lf 1826977) (lf 1826977)) (lf 3490121)) (node (node (lf 122608365592731) (lf 6641584558137745408030) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259986953) (lf 9372081008709192351820) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 882796790993436684) (lf 68726792233005) (lf 68726792233005)) (lf 878288798956634136)) (node (node (lf 163831125229612) (lf 9372062969021915398174) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436448785) (lf 141297176444940) (lf 5436448785) (lf 5436448785)) (lf 138553767657652) (lf 7822203192758487072784))))) (node (node (node (node (node (lf 1597575) (lf 7896026197850478526480) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7895981175048344272936) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 90170758299660) (lf 14027448521) (lf 14027448521)) (lf 69827109511255)) (node (node (lf 96216999387275) (lf 8043564126041450856472) (lf 96216999387275) (lf 96216999387275)) (node (lf 855785096552431766) (lf 8855337969871575646252) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 50033349713947) (lf 141297177247764) (lf 50033349713947) (lf 50033349713947)) (lf 3408153)) (node (node (lf 84122774184073) (lf 6420223628153316507676) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 1157533969039278148) (lf 2105561) (lf 2105561)) (lf 3342667)) (node (node (lf 8191210140627843072142) (lf 7600815249972386922526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 9150666037728258162766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307900154029) (lf 6051225691885624573972) (lf 130307900154029) (lf 130307900154029)) (lf 878294296783290396))) (node (node (node (lf 13355786375) (lf 6862891440528599253016) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 9150395800859894513704) (lf 7449468943) (lf 7449468943)) (node (lf 102762089264516544363790356) (lf 141303082745868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980467899)) (node (node (lf 26939175854089) (lf 7896026202248525037592) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 747686059164614682) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 120407194837147) (lf 7379481341585722294300) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 9150666024534118629430) (lf 1548449) (lf 1548449)) (node (lf 1941733) (lf 1071965573770756166) (lf 1941733) (lf 1941733)) (lf 3440993)) (node (node (lf 1026919682631073957) (lf 7600842271570151194654) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 181424653697099) (lf 9298239996915272777818) (lf 181424653697099) (lf 181424653697099)) (lf 1648379043718479918) (lf 1144031966183538774))) (node (node (node (lf 40134926082057) (lf 8043492068447412797464) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 7896107275837910876200) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 1157533965415399438) (lf 47834326425623) (lf 47834326425623)) (lf 1153061708313116862)) (node (node (lf 99516339658901) (lf 9298059816646293913624) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 7527172397661583638574) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 1157516374705487908) (lf 6376087583) (lf 6376087583)) (lf 3309867)) (node (node (lf 33537051025421) (lf 7822257242551085383708) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 1157554860700041298) (lf 62129453998121) (lf 62129453998121)) (lf 3441009)) (node (node (lf 100617059360903) (lf 7822257243650597011486) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 725160912994074632) (lf 59928551710733) (lf 59928551710733)) (lf 9372026984762366017710) (lf 6420178585559972954128))) (node (node (node (lf 111061010333835) (lf 8855193843688383250456) (lf 111061010333835) (lf 111061010333835)) (node (lf 12685058213) (lf 9298275998224501112872) (lf 12685058213) (lf 12685058213)) (node (lf 5973286937) (lf 738678859507204116) (lf 5973286937) (lf 5973286937)) (lf 3416479)) (node (node (lf 1252047977422454807) (lf 9372080980121890029592) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 1157532867514368038) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 127007083520135) (lf 9372081006510169096264) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052578913616040) (lf 945837291111350284) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3416479)) (node (node (lf 128104447402149) (lf 9298077834343338311710) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717255) (lf 1044923633363648520) (lf 131405532717255) (lf 131405532717255)) (lf 16980582613) (lf 6641602564839673528336)))) (node (node (node (node (lf 172041) (lf 7600959357463881646096) (lf 172041) (lf 172041)) (node (lf 59926403915789) (lf 7600842277067709333544) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 141298384551948) (lf 1728595) (lf 1728595)) (lf 8523800631)) (node (node (lf 113810124955787) (lf 9371729699350954491928) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639543) (lf 7600977387255553949740) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 1157533965952270358) (lf 122610245066907) (lf 122610245066907)) (lf 3522841)) (node (node (lf 7969822190145161576584) (lf 7600815248872875294748) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 8855337975369133785142) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 1157552660737228868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490125)) (node (node (lf 270361) (lf 9150341752166807830558) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 9372062995410194464846) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167084) (lf 738671710668357652) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 878297595452440606))) (node (node (node (lf 11208417415) (lf 8043483061248158040088) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 7896026211044618059816) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916741) (lf 17247944716) (lf 14295916741) (lf 14295916741)) (lf 139654890078394)) (node (node (lf 82209907429036952849072140) (lf 7379535382582227583000) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 1157536165243994138) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 102815008776331) (lf 8043564128240474112028) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105529) (lf 7822320309438543102010) (lf 2105529) (lf 2105529)) (node (lf 1876133) (lf 945866983227408458) (lf 1876133) (lf 1876133)) (lf 3539297)) (node (node (lf 1368103) (lf 9150368773764572102686) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 9372081028500401651824) (lf 113813212455051) (lf 113813212455051)) (lf 132507192058063) (lf 6346364587667236257808))) (node (node (node (lf 92919001391241) (lf 9371657641756916432920) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 9298059825442386935848) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 1157540562485264398) (lf 65426780905495) (lf 65426780905495)) (lf 1056889)) (node (node (lf 98966516727957) (lf 7896134288639582126104) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107741) (lf 8043681231726390607918) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 891802896977936420) (lf 6375989279) (lf 6375989279)) (lf 3457325)) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026932878649893058) (lf 8855365006862502707272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1621361843598065704) (lf 1157554862176436328) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3252619)) (node (node (lf 1035927981128999046) (lf 9150422816960100646942) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344827939109294114897932) (lf 738678858701897736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9372022478413690945710) (lf 7600770206279531741200))) (node (node (node (lf 42333143965709) (lf 6420241640352802766872) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482901) (lf 7527055302971760164908) (lf 1482901) (lf 1482901)) (node (lf 16711885015) (lf 882794047583322132) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 100615582834823) (lf 6641539521041959993372) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 1056857) (lf 1157536166049300518) (lf 1056857) (lf 1056857)) (lf 3260743)) (node (node (lf 34636696838159) (lf 9298140883638609985564) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 738675003700232204) (lf 1958123) (lf 1958123)) (lf 3539325)) (node (node (lf 128104447385737) (lf 8043735266125826129950) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 1157555955245629448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980418741) (lf 7822194185559232315408)))) (node (node (node (node (lf 303117) (lf 7896134284241535614992) (lf 303117) (lf 303117)) (node (lf 1062952877965025444) (lf 9297942731852075089960) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1522266157846528083) (lf 108862456250380) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 13872528070710259417176)) (node (node (lf 6420178585566483398790) (lf 7600869289869380583448) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639529) (lf 9150503889449974857772) (lf 8120639529) (lf 8120639529)) (node (lf 14698504347) (lf 1044923634303172630) (lf 14698504347) (lf 14698504347)) (lf 3375389)) (node (node (lf 50029859676187) (lf 9371702679952213475356) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 7896134305132256542774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925351) (lf 141300398473284) (lf 1925351) (lf 1925351)) (lf 3424597)) (node (node (lf 1319065) (lf 7527046288075924013086) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 9372081013107238862932) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007367613317292) (lf 882790197279359002) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 981891931754414110))) (node (node (node (lf 1122313) (lf 6641539518842936737816) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 9371765736944066543656) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8117540287063797563540) (lf 725164211931660302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 9297996766251510611992) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564859) (lf 9298276000423524368428) (lf 1564859) (lf 1564859)) (node (lf 14832804045) (lf 1157552657918656538) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 837756402579759242) (lf 8043591149838238384156) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638257831) (lf 1062960573539254346) (lf 15638257831) (lf 15638257831)) (lf 3162479)) (node (node (lf 161631833489447) (lf 7600869293167915466782) (lf 161631833489447) (lf 161631833489447)) (node (lf 8634058124478226456770) (lf 88521021857818) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140203773485263) (lf 6346382602065745772560))) (node (node (node (lf 756688309946753158) (lf 6715371531134182948888) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12483739828) (lf 7896134297435675148328) (lf 12483739828) (lf 12483739828)) (node (lf 999917878962176150) (lf 1157554856136638478) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105593)) (node (node (lf 116560313417877) (lf 9298086838244058185752) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091067) (lf 8855355985369596788782) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 945846092506480676) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 103914386186389) (lf 8043681221830785957916) (lf 103914386186389) (lf 103914386186389)) (node (lf 179225630408775) (lf 8855401035659521736776) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803273) (lf 141303082827884) (lf 136905372803273) (lf 136905372803273)) (lf 3449251)) (node (node (lf 57727112241189) (lf 7822320294045380313118) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298815690) (lf 882794046778015752) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 62129856946225) (lf 9371657637358869921808))) (node (node (node (lf 42334217805837) (lf 6641611576436974796824) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9150368781461153497132) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 909815645347594260) (lf 14564368537) (lf 14564368537)) (lf 3408145)) (node (node (lf 819742003801809030) (lf 7600770212876601507868) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 1157552658723962918) (lf 1827033) (lf 1827033)) (lf 3408201)) (node (node (lf 86441664369572614550798358) (lf 9372080982320913285148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259987013) (lf 9298239989218691383372) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 945846087204503564) (lf 68727060930637) (lf 68727060930637)) (lf 3506559)) (node (node (lf 8560118009301034123400) (lf 9371927861033094037534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465225) (lf 141296773742604) (lf 5436465225) (lf 5436465225)) (lf 138555109966004) (lf 7379481334988652527632)))) (node (node (node (node (lf 565285) (lf 9372080975723843518480) (lf 565285) (lf 565285)) (node (lf 3288719375) (lf 7600869298665473605672) (lf 3288719375) (lf 3288719375)) (node (lf 119860996235458) (lf 115459526115340) (lf 119860996235458) (lf 119860996235458)) (lf 13872528070709319761976)) (node (node (lf 7600842271574581174406) (lf 7379517368183718068248) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639129) (lf 9298086849239174463532) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 88520753332246) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 1270064576834273307) (lf 7527046286976412385308) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564833) (lf 9150548930943806783542) (lf 1564833) (lf 1564833)) (node (lf 15906709733) (lf 1157540566243360838) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 99517413531813) (lf 9371720695450234617886) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 9298276023513268551766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856700463) (lf 1144021519950659638))) (node (node (node (lf 4899151881) (lf 7526983234382605828120) (lf 4899151881) (lf 4899151881)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 52232641470535) (lf 747686058359308302) (lf 52232641470535) (lf 52232641470535)) (lf 2089087)) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 8855256906177794457646) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1157555956453589018) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 1286173) (lf 9371765730346996776988) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8855419042361449857082) (lf 1728707) (lf 1728707)) (node (lf 1071984270166769830) (lf 111061479899210) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309935)) (node (node (lf 127005338443943) (lf 8043600158137004769310) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 88519812939784) (lf 1679437) (lf 1679437)) (lf 140203773452463) (lf 7895909104260166680592))) (node (node (node (lf 900812294652559497) (lf 7600815246673852039192) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 9150548923247225389096) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 141296774594574) (lf 8120901719) (lf 8120901719)) (lf 3252619)) (node (node (lf 47830836387863) (lf 9150548914451132366872) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 8855364992568851546158) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 1157554857613033508) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 990895282853224596) (lf 9298077833243826683932) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127007486189767) (lf 9298239987019668127816) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 747678904554258444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3187075)) (node (node (lf 89464347826477860678565896) (lf 9298059819944828796958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 43435743043599) (lf 909815644542287880) (lf 43435743043599) (lf 43435743043599)) (lf 9445818464107209818288) (lf 7600815242275805528080))) (node (node (node (lf 43433863553039) (lf 7527055291976643887128) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161687) (lf 9371765739143089799212) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1157554856539291668) (lf 1794139) (lf 1794139)) (lf 3522833)) (node (node (lf 13745439023113) (lf 8855148809891132719132) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 7896107282434980642868) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 1157555957258895398) (lf 1810649) (lf 1810649)) (lf 3162443)) (node (node (lf 7010483411371519295630) (lf 6715371534432717832222) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259970569) (lf 8855401038958056620110) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441600868428) (lf 945863679390810124) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 878294296514854936)) (node (node (lf 163831125229612) (lf 9372080983420424912926) (lf 163831125229612) (lf 163831125229612)) (node (lf 7583965257) (lf 88520752545804) (lf 7583965257) (lf 7583965257)) (lf 1135043460841767092) (lf 7895990169053459496976))))) (node (node (node (node (node (lf 1597579) (lf 9371765723749927010320) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 8855211866882985787432) (lf 3020201997) (lf 3020201997)) (node (lf 16174948559) (lf 90168610816012) (lf 16174948559) (lf 16174948559)) (lf 69827109511223)) (node (node (lf 113809185431691) (lf 8855220865286147522584) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 9150485875051465343020) (lf 1515577) (lf 1515577)) (node (lf 12765570287955625000986) (lf 738678859641421846) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 6641584557038233780252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 7822320307239519846454) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 1157536168062566468) (lf 1777825) (lf 1777825)) (lf 3375437)) (node (node (lf 1318945) (lf 7822176178857304195102) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 9298239990318203011150) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 7231817312605183361044) (lf 139104127590605) (lf 139104127590605)) (lf 878304192388087836))) (node (node (node (lf 10134610055) (lf 7379400274593406222360) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 9371756729744811786280) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200349672429731860) (lf 130852689133580) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16980336827)) (node (node (lf 44531361898505) (lf 8043600154838469885976) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416524441) (lf 9298122878036193493036) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 882794047985975322) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 102814874558603) (lf 7527055294175667142684) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 9372026953419035902006) (lf 2105533) (lf 2105533)) (node (lf 15906676933) (lf 1157555959406379078) (lf 15906676933) (lf 15906676933)) (lf 3473761)) (node (node (lf 125355869667493) (lf 7895990176750040891422) (lf 125355869667493) (lf 125355869667493)) (node (lf 181425459003467) (lf 9372026973210245202010) (lf 181425459003467) (lf 181425459003467)) (lf 13503584177088541343790) (lf 1144046259834699888))) (node (node (node (lf 92919001325703) (lf 8855148807692109463576) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703057) (lf 8043681228427855724584) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 909815644944941070) (lf 65426781003799) (lf 65426781003799)) (lf 2105473)) (node (node (lf 117108525703317) (lf 9371846792941266337816) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107765) (lf 7600959373956556062766) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 882795697723179044) (lf 8523604055) (lf 8523604055)) (lf 3326251)) (node (node (lf 51129237069837) (lf 7896044218846057807900) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377215173) (lf 8855355999663247949896) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 1157555960211685458) (lf 66527500509225) (lf 66527500509225)) (lf 3457393)) (node (node (lf 127005875364007) (lf 7896044219945569435678) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1157506477221642248) (lf 44535388872717) (lf 44535388872717)) (lf 8855513644349823500462) (lf 6862900443329807499280))) (node (node (node (lf 1946296333) (lf 9150341748868272947224) (lf 1946296333) (lf 1946296333)) (node (lf 12685058197) (lf 9372062974519473537064) (lf 12685058197) (lf 12685058197)) (node (lf 8120901657) (lf 1157515274120101908) (lf 8120901657) (lf 8120901657)) (lf 3449251)) (node (node (lf 1252047979033116695) (lf 6198817663272125448220) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341791) (lf 9150548926545760272430) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 891803996489564198) (lf 761937) (lf 761937)) (lf 3162439)) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023109831) (lf 8855365009061525962828) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1062930883167813644) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 128104984289447) (lf 7896134291938117009438) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813078204559) (lf 1157552656710696968) (lf 113813078204559) (lf 113813078204559)) (lf 16980582581) (lf 6862963493724590800912)))) (node (node (node (node (lf 303113) (lf 7600977371862391160848) (lf 303113) (lf 303113)) (node (lf 90673421238059478307602444) (lf 7895990182247599030312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033618231379) (lf 107762944606220) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575)) (node (node (lf 113811198697611) (lf 6715425574329711493144) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639449) (lf 7896125292435443646508) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 909815645481811990) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 7969822190145161560200) (lf 7895963154052764991516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 499769) (lf 9150485880549023481910) (lf 499769) (lf 499769)) (node (lf 1892581) (lf 1062957275004371012) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 270353) (lf 6420241643651337650206) (lf 270353) (lf 270353)) (node (lf 128107668906183) (lf 9372081009808703979598) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855504637150434525356) (lf 7231871355800711905300) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878304192522305566))) (node (node (node (lf 13355901063) (lf 6198817661073102192664) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 8043600163634562908200) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 725160913396727822) (lf 117112149942421) (lf 117112149942421)) (lf 139654889947322)) (node (node (lf 82209907429036952849072136) (lf 7600896311467144855576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124059) (lf 9371927868729675431980) (lf 4094124059) (lf 4094124059)) (node (lf 14832853205) (lf 945844442769276954) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 120407194820747) (lf 8855220867485170778140) (lf 120407194820747) (lf 120407194820747)) (node (lf 1450145) (lf 7896107285733515526202) (lf 1450145) (lf 1450145)) (node (lf 15369543845) (lf 1157540566511796298) (lf 15369543845) (lf 15369543845)) (lf 3178857)) (node (node (lf 30239724216359) (lf 9371729702649489375262) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221707) (lf 9372081032898448162936) (lf 120410282221707) (lf 120410282221707)) (lf 140203907735759) (lf 6420151563962208682000))) (node (node (node (lf 110511187435657) (lf 6346436649659320827928) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 9371846801737359360040) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 1044923633766301710) (lf 118211661586583) (lf 118211661586583)) (lf 1056881)) (node (node (lf 116558702772373) (lf 8043708241229526974488) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 1157533966891794468) (lf 8523603999) (lf 8523603999)) (lf 3506477)) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276696404162) (lf 9150512912042392404040) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404873) (lf 1157555961688080488) (lf 132506789404873) (lf 132506789404873)) (lf 3375481)) (node (node (lf 1035927981531652230) (lf 9297996769550045495326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 1157515273314795528) (lf 130305886871749) (lf 130305886871749)) (lf 1974385) (lf 7895918111459421437968))) (node (node (node (lf 42334217707533) (lf 7379472332187444281368) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996881045) (lf 7600842279266732589100) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 1157532866306408468) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 118209782161559) (lf 6862900449926877265948) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 729121) (lf 945847192018108454) (lf 729121) (lf 729121)) (lf 3293511)) (node (node (lf 52228882882575) (lf 9371927859933582409756) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486466157489704943750) (lf 8855419052257054507084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 882790193923571724) (lf 16040943819) (lf 16040943819)) (lf 3359103)) (node (node (lf 6789194545579406164104) (lf 8855419026968287068190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8191291231262545068174) (lf 88519813808136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980287669) (lf 7895981161854204739600)))) (node (node (node (node (lf 565261) (lf 8043708236831480463376) (lf 565261) (lf 565261)) (node (lf 129754989985965) (lf 9371729708147047514152) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410953392339) (lf 141300532297740) (lf 120410953392339) (lf 120410953392339)) (lf 13872528070710259417144)) (node (node (lf 7600770206283894702214) (lf 7896017195049270280216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639513) (lf 9371864818334892130348) (lf 8120639513) (lf 8120639513)) (node (lf 8191345281055680184474) (lf 1157552657650221078) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 50031738724379) (lf 6420241642551826022428) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 9150512902146787754038) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 909835987185123398) (lf 1892547) (lf 1892547)) (lf 3539285)) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769540) (lf 9150666042126304673878) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 7305793448880598712356) (lf 1957999) (lf 1957999)) (lf 1080971123556745246))) (node (node (node (lf 1677860873) (lf 6715326495137909162008) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959783715618958) (lf 7379535391378320605224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1157509776159227918) (lf 1761367) (lf 1761367)) (lf 1711438235534327868)) (node (node (lf 936845490254913672) (lf 7527172385566955733016) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1532059) (lf 9372080991117006307372) (lf 1532059) (lf 1532059)) (node (lf 14832803997) (lf 1062938033081122842) (lf 14832803997) (lf 14832803997)) (lf 3424553)) (node (node (lf 981871590655615114) (lf 7379517370382741323804) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1614019) (lf 8855355991966666555450) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1157554860163170378) (lf 16040911047) (lf 16040911047)) (lf 3211631)) (node (node (lf 161631833538599) (lf 8043591150937750011934) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634004080183119200394) (lf 91270270689318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485231) (lf 6420169578360718196752))) (node (node (node (lf 900803498022609030) (lf 6862945483724127797272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1491124) (lf 8855364989270316662824) (lf 1491124) (lf 1491124)) (node (lf 999917878962077846) (lf 1071945231530573838) (lf 999917878962077846) (lf 999917878962077846)) (lf 2105585)) (node (node (lf 954862087519273109) (lf 9371873814539030609944) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 9298077843139431333934) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 1157540563961659428) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 121506572230805) (lf 9150485866255372320796) (lf 121506572230805) (lf 121506572230805)) (node (lf 179226167279687) (lf 9150548940839411433544) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803241) (lf 141303217045614) (lf 136905372803241) (lf 136905372803241)) (lf 3473785)) (node (node (lf 57727112241161) (lf 7896107270340352737310) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815684) (lf 1157532865501102088) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 111225898279995991730552880) (lf 6346436645261274316816))) (node (node (node (lf 1171471) (lf 6715398552731947221016) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 945844442366623764) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 963857191877664902) (lf 7822131141761518780444) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325111) (lf 9371765743541136310324) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 1062940782329954342) (lf 1827025) (lf 1827025)) (lf 3424585)) (node (node (lf 86441664369572614550798350) (lf 6346436652957855711262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 9372026965513663807564) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 1062939679260966924) (lf 68727060930605) (lf 68727060930605)) (lf 3539327)) (node (node (lf 8560118009301034107016) (lf 9298239963929923944478) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465169) (lf 88520618311692) (lf 5436465169) (lf 5436465169)) (lf 138555109834932) (lf 7527055287578597376016)))) (node (node (node (node (lf 9597689991) (lf 5829873772398985314328) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 7822230227550390878248) (lf 3154436111) (lf 3154436111)) (node (lf 119861130453186) (lf 141301337702412) (lf 119861130453186) (lf 119861130453186)) (lf 1153058409375531192)) (node (node (lf 9346855575561) (lf 7527091320773662916632) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 9371873825534146887724) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 141297311465494) (lf 8389369947) (lf 8389369947)) (lf 3522845)) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105535) (lf 9298122883533751631926) (lf 2105535) (lf 2105535)) (node (lf 1908965) (lf 1044943976006484038) (lf 1908965) (lf 1908965)) (lf 3318163)) (node (node (lf 125905692598437) (lf 6641611579735509680158) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443753096) (lf 9372062999808240975958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438094895) (lf 981891933633462330))) (node (node (node (lf 22541666230281) (lf 7600770210677578252312) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 7527172394363048755240) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907539) (lf 1157516373229092878) (lf 65427317907539) (lf 65427317907539)) (lf 14093889002893308837950)) (node (node (lf 46731190542357) (lf 8043681219631762702360) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 88521021767706) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 141300801126474) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 100616656707719) (lf 7379535385880762466334) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162635) (lf 141296371073032) (lf 59928820162635) (lf 59928820162635)) (lf 131407143362735) (lf 8043483056850111528976))) (node (node (node (lf 10403045515) (lf 7822176175558769311768) (lf 10403045515) (lf 10403045515)) (node (lf 11363464596172608667668) (lf 9150666016837537234984) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901717) (lf 725162013311025172) (lf 8120901717) (lf 8120901717)) (lf 3285391)) (node (node (lf 47832447000599) (lf 9371909843336049639448) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 9150512897748741242926) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1157555957124677668) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 1302559) (lf 8043708243428550230044) (lf 1302559) (lf 1302559)) (node (lf 113812943986823) (lf 9372026963314640552008) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063144) (lf 882786895388639244) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3219847)) (node (node (lf 97318121824421) (lf 7600977379558972555294) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556239) (lf 1157536164036034568) (lf 61028197556239) (lf 61028197556239)) (lf 9445818464106941382832) (lf 7895963147455695224848))) (node (node (node (lf 43433863667727) (lf 7600842268271616311320) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 7527109346167288709164) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 1071945231933227028) (lf 51133398278171) (lf 51133398278171)) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 9150296715071022415900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 8043681235024925491252) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 91270270599206) (lf 2105565) (lf 2105565)) (lf 3195211)) (node (node (lf 8191075032088930599054) (lf 6862945487022662680606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 9150548944137946316878) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639371844329504812) (lf 107760058925068) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 878297595049787416)) (node (node (lf 19998818348) (lf 6420241649148895789096) (lf 19998818348) (lf 19998818348)) (node (lf 5436416017) (lf 141297310679052) (lf 5436416017) (lf 5436416017)) (lf 8523817079) (lf 8043564121643404345360))))) (node (node (node (node (node (lf 13020250246) (lf 7896044212248988041232) (lf 13020250246) (lf 13020250246)) (node (lf 7315234853) (lf 6641611585233067819048) (lf 7315234853) (lf 7315234853)) (node (lf 14027432137) (lf 141298250317836) (lf 14027432137) (lf 14027432137)) (lf 66528440148023)) (node (node (lf 113810124972175) (lf 9150368770466037219352) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 9298059827641410191404) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955624935450) (lf 747686058896179222) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 6715371533333206204444) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516157) (lf 7896107283534492270646) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 1157540566109143108) (lf 2105553) (lf 2105553)) (lf 3391821)) (node (node (lf 270367) (lf 7895963155152276619294) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 9372026966613175435342) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 7231862348601457147924) (lf 130307497500845) (lf 130307497500845)) (lf 900827138327379996))) (node (node (node (lf 11208351879) (lf 7600761203478323494936) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 7379517376979811090472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 141303216979980) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 15772377275)) (node (node (lf 44531361882121) (lf 9150404799263056248856) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 9371909854331165917228) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 891801247240732698) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 120407060603019) (lf 7600842270470639566876) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 9372062982216054931510) (lf 1515697) (lf 1515697)) (node (lf 15906676901) (lf 108862456643654) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 125356406538405) (lf 8043564129339985739806) (lf 125356406538405) (lf 125356406538405)) (node (lf 181425459019851) (lf 9298276037806919712880) (lf 181425459019851) (lf 181425459019851)) (lf 132507192090799) (lf 1144052856904466556))) (node (node (node (lf 110511187370119) (lf 9150296712871999160344) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702701) (lf 8855337967672552390696) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1157536164438687758) (lf 52232641372183) (lf 52232641372183)) (lf 1056895)) (node (node (lf 117110136316053) (lf 7600977376260437671960) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 7822320302841473335342) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 882795695575695396) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 51129237020685) (lf 8043618171436002656284) (lf 51129237020685) (lf 51129237020685)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361844068098120) (lf 115459526410322) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3482023)) (node (node (lf 1035927981531660455) (lf 8043618172535514284062) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551661581) (lf 725162012505718792) (lf 59928551661581) (lf 59928551661581)) (lf 9372026984762365821102) (lf 7379409277394614468624))) (node (node (node (lf 5167521805) (lf 9297915701458217795608) (lf 5167521805) (lf 5167521805)) (node (lf 12148056213) (lf 9372080988917983051816) (lf 12148056213) (lf 12148056213)) (node (lf 14564384981) (lf 747686058761961492) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 100615985504407) (lf 6346391615862070296604) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 1056861) (lf 1157533967026012198) (lf 1056861) (lf 1056861)) (lf 3211591)) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393151111) (lf 9298086866831360507980) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941739) (lf 1071938082556772364) (lf 1941739) (lf 1941739)) (lf 3473789)) (node (node (lf 128105521160359) (lf 8043708244528061857822) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 1157554855733985288) (lf 131405532717199) (lf 131405532717199)) (lf 16711852213) (lf 7527046280379342618640)))) (node (node (node (node (lf 565257) (lf 7896125277042280857616) (lf 565257) (lf 565257)) (node (lf 130304812884133) (lf 8855220874082240544808) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 107760797122572) (lf 5839167571) (lf 5839167571)) (lf 69826975031351)) (node (node (lf 113811198697607) (lf 7379508360984463310872) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639541) (lf 8043699245025388494892) (lf 8120639541) (lf 8120639541)) (node (lf 14698569931) (lf 945844442500841494) (lf 14698569931) (lf 14698569931)) (lf 3277083)) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 1056829) (lf 9371846809433940754486) (lf 1056829) (lf 1056829)) (node (lf 1925349) (lf 1157554859760517188) (lf 1925349) (lf 1925349)) (lf 3277139)) (node (node (lf 1319071) (lf 6862963501421172195358) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 9372026969911710318676) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 882786898744475668) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 900827138461597726))) (node (node (node (lf 13356032135) (lf 6346391613663047041048) (lf 13356032135) (lf 13356032135)) (node (lf 855780697969049742) (lf 8855256902879259574312) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916693) (lf 1157506477624295438) (lf 14295916693) (lf 14295916693)) (lf 138554170359994)) (node (node (lf 82209907429036952849055752) (lf 7896044216647034552344) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1414164371881811994) (lf 9150666019036560490540) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832853197) (lf 1157540563290570778) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 120409073901723) (lf 9371729701549977747484) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 16040927463) (lf 1044946175029739594) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 1324087980348211239) (lf 6862999530218191224862) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129206375243915) (lf 88520216551438) (lf 129206375243915) (lf 129206375243915)) (lf 140203907735727) (lf 7895891089861657165840))) (node (node (node (lf 110512261177481) (lf 6420223625954293252120) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 8855355982071061905448) (lf 16174686377) (lf 16174686377)) (node (lf 999917878962176198) (lf 1157552657113350158) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105599)) (node (node (lf 954862087519273109) (lf 8855364980474223640600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 909817295487451172) (lf 14967070935) (lf 14967070935)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 9371783744745506291740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276964839618) (lf 9371873840927309676616) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608430249) (lf 141302814392424) (lf 128108608430249) (lf 128108608430249)) (lf 3408249)) (node (node (lf 1384489) (lf 9371783745845017919518) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 747686057956655112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856946281) (lf 8043492064049366286352))) (node (node (node (lf 3020136461) (lf 7600833261072361553944) (lf 3020136461) (lf 3020136461)) (node (lf 12685058213) (lf 7895990184446622285868) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 891801246838079508) (lf 14564368585) (lf 14564368585)) (lf 3211535)) (node (node (lf 118209782210711) (lf 7379409283991684235292) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 1157540564095877158) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342663)) (node (node (lf 86440483642843358226989070) (lf 9372026939125384740892) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1646665) (lf 9298140910026889052236) (lf 1646665) (lf 1646665)) (node (lf 1925323) (lf 909811792090447884) (lf 1925323) (lf 1925323)) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 9150566932148176764958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297806) (lf 141296371941384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15369674933) (lf 8043555114444149587984)))) (node (node (node (node (lf 303125) (lf 9372026932528314974224) (lf 303125) (lf 303125)) (node (lf 1062952877965025444) (lf 6715425583125804515368) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 981902380739748034) (lf 111061479538700) (lf 981902380739748034) (lf 981902380739748034)) (lf 13872528070710259286072)) (node (node (lf 7600842263877932630150) (lf 8043591147639215128600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 7896134299634698403884) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1157554856673509398) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 50031738740763) (lf 6862963500321660567580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 9371900852629469298742) (lf 1564857) (lf 1564857)) (node (lf 1925315) (lf 1157536168196784198) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 1351717) (lf 8855211861385427648542) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 9298239994716249522262) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 7748515306650433257508) (lf 69826572574799) (lf 69826572574799)) (lf 900827139535339566))) (node (node (node (lf 2751602697) (lf 6862900447727854010392) (lf 2751602697) (lf 2751602697)) (node (lf 3288719405) (lf 7822257249148155150376) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 738678859104550926) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025498287898684)) (node (node (lf 1220629) (lf 7600959361861928157208) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7379508373079091216430) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1157554856941944858) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 981886983952629915) (lf 7896026204447548293148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630403) (lf 9298077849736501100602) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1071967772794011722) (lf 16040911015) (lf 16040911015)) (lf 3244399)) (node (node (lf 100617059377319) (lf 8855247890182446678046) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 141303082745889) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411798191) (lf 6862891436130552741904))) (node (node (node (lf 900812294115631238) (lf 7379454317788934766616) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1523892) (lf 9150512894450206359592) (lf 1523892) (lf 1523892)) (node (lf 1777753) (lf 1157555955648282638) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 7896134300734210031662) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1044925284308811812) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 8117414157133615939732) (lf 8043699236229295472668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179226167328839) (lf 9371909869724328706120) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789159081) (lf 693635708220506124) (lf 132506789159081) (lf 132506789159081)) (lf 3506553)) (node (node (lf 57727112224777) (lf 8043681222930297585694) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 891801246032773128) (lf 1695823) (lf 1695823)) (lf 111225898279994892218925104) (lf 6420223621556246741008))) (node (node (node (lf 25840603766799) (lf 6862972505321892069400) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 9371729710346070769708) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564270233) (lf 1157540562887917588) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 963870386419859607) (lf 7895918118056491204636) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 1157554857747251238) (lf 2105567) (lf 2105567)) (lf 3457353)) (node (node (lf 86441664369572614550765582) (lf 6420223629252828135454) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874311) (lf 9298276018015710412876) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 90167872618508) (lf 62129722466349) (lf 62129722466349)) (lf 878288798419763216)) (node (node (lf 3959808045) (lf 9372026940224896368670) (lf 3959808045) (lf 3959808045)) (node (lf 7583965261) (lf 81372517662732) (lf 7583965261) (lf 7583965261)) (lf 136354744402100) (lf 7600842263873569800208)))) (node (node (node (node (lf 10134560903) (lf 6198808653873847435288) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 7896017203845363302440) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 127554154201100) (lf 1744981) (lf 1744981)) (lf 17114833131)) (node (node (lf 26939175854093) (lf 7600878297068635340824) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622761) (lf 9298113870836938735660) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 738678859909857306) (lf 6241869853) (lf 6241869853)) (lf 3359007)) (node (node (lf 87421711769739) (lf 9371720694350722990108) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548473) (lf 9371909859828724056118) (lf 1548473) (lf 1548473)) (node (lf 15638241477) (lf 1157552660871446598) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 125906229469349) (lf 6862972508620426952734) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (lf 1648386740367253582) (lf 1080973874818842696))) (node (node (node (lf 40133852274697) (lf 7822131139562495524888) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 7600959370658021179432) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470487) (lf 882794047180668942) (lf 52232641470487) (lf 52232641470487)) (lf 14093889002892771967038)) (node (node (lf 46732801155093) (lf 8855337958876459368472) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 9371765740242601426990) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 141297579900954) (lf 6376087631) (lf 6376087631)) (lf 3244331)) (node (node (lf 33537051025429) (lf 7527109337371195686940) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 9298140900131284402234) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 1044950573076250706) (lf 66528037642313) (lf 66528037642313)) (lf 3375473)) (node (node (lf 127005875314855) (lf 7527109338470707314718) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710789) (lf 725157614459142152) (lf 59928551710789) (lf 59928551710789)) (lf 140203773255855) (lf 9371648630159615164432))) (node (node (node (lf 13624270987) (lf 7895963151853741735960) (lf 13624270987) (lf 13624270987)) (node (lf 1387141674136010772) (lf 9298239969427482083368) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 5973385241) (lf 725164212334313492) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 47832447049751) (lf 9372026936926361485336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 778329) (lf 141298250989604) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 17044242358287) (lf 8855364982673246896156) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023060679) (lf 9298276015816687157320) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 891794094777597964) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375485)) (node (node (lf 101716168335525) (lf 8043699237328807100446) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 945844441561317384) (lf 61028197523471) (lf 61028197523471)) (lf 9445818463007429755056) (lf 8855193839290336739344))) (node (node (node (lf 1216014783430656015) (lf 7822203197156533583896) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819292327) (lf 8043618180232095678508) (lf 12819292327) (lf 12819292327)) (node (lf 51133398212635) (lf 1157555956050935828) (lf 51133398212635) (lf 51133398212635)) (lf 3227927)) (node (node (lf 84628054252200188107210760) (lf 9297870667660967264284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 9372026952319524274228) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 141298385207334) (lf 1810593) (lf 1810593)) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 7379454321087469649950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 9298122896727891165262) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639378441399271468) (lf 108859570569228) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 900827138058944536)) (node (node (lf 19998916652) (lf 7379472340983537303592) (lf 19998916652) (lf 19998916652)) (node (lf 7583965201) (lf 88521021014028) (lf 7583965201) (lf 7583965201)) (lf 8121147479) (lf 8855220860888101011472))))))
set_option maxRecDepth 524288 in
private def p26136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1424a8de50a5e143431582ab08f619543298d9d0d7e171c10c82010d7a196435586e7036a06c4354860d0a86182c5d4460d9bca1a9c2b586510c9e18ac15586550d7e171c10c82010d7a196437386ab036a18341aa46a98c0e15141aa46a58d4a1aa235fc6c509ee1a9c1eb856b0ca2193c314847b0c560aac286852f1bca13f424a8d9d0a2a1954664865b0d7e1bfc0ff83a70406162c69a820918313326374835306ae0dcc21a841919921b0c32f8701074e10ac6824cc98caa19440ff8203157e10ac2c58d0f040e33226cec6550ca234c46ce81ff0406162c6a58207157e33626cec6550ca61944361865f0e020e941dd85891a960efc50a8d0a8d8b3794353852f0a2a14342b586510c9e18ac3148d9f0bc21b12534c6550ca629a2362cde7055606ac32a864f065e0c746a786c50b8e08bc02f8de91b3a0d542218db5193937a637386ed0cb2197c35e86b103f206c41018dda8d8b0f5c1d48dd506a61bbc10086618cc21b126f3c6550c9e08642e383e70bc2087462d4d9f8d4e15ac328864f0c52123c2868d9e9bcb1a9c2b586510c9e18ac29a852f1a3e1434155862908f6379410086bd0cb21aac0d881d3157e33326f2c5350a1a1954328864f043208742e38c4307ae0f9c68b83a70e02197c36181ff04062afc2c58ccd040e34826f1c3a71b7a08026e6cdcd06a5378633086b29bbf1acc1ab8ddd8cc21bba337c75d0cdd376e0e781d3034a337a6ecc6550ca6156c2ae836f039e0d4c0d886ed0e3a1ac26eac36f06e60d2c6894d9d86f236e45f74c7f8caa194c2a18545164529a62a185451729293e3a586fe8d4f19443278a690c521a9c6ea8c7f149e3444295801b19b9293e52785230356367418e832f046219541958d430a3a14ac6a081ef19aa173c0e98a0e949f13f427b84950a3a148c29585e1064a0cbc10981ab063a08c46a986550c9e293c66c8207043e29dc53a8a710b2e29ac1d48a6c949f0cac19781ab03de173c52781d319bd293e32a86510c9e283c52f8a61140a16742bc8a550752293a63fcc7f09fa13dc3538495067229a428c4dd78a5214626eaca6909fa13dc35384950a520ce428c8c7f8d4e143463f8d9f8ca619442f98abf04d6335400b8c7698ff29a4328864f0c56143423d86530be62afc1358c7f1b3e30040088c609b3f0aac6cf86c10cba1a3c08d85e1190604f46154c7f99ba005c63f4dd3827a046a6e5c01f000d1c3e39c870e9b8308940da46a794d21944327848f0d4e18aa6ddcd5507b234a264bc50d0caa194c28385030a620e5c2b14a15885617c2352c75b0d49284e3298651085e17c2353c2ab08f619543288a150a1a1a9c69c8a130b12354464b81ff0d86197c3808dcb0749325e1048c2694e736840d84a139a72143432a865107760e94380865f0d8607fc101858b1aa22afc53946a7942a1434155847b0caa194450985890b160aac18e81ab065e08c46dd865b0d4e1ab4374847b0776367c361865f0e020e94101850d0ca6194464b85310be62afc12d8cd11b82066264bcd3d043e14340d586550ca6193c68b853b192e06c40e7856306de0d543038dc38c1e2bc26dfc607171536ee35f8d9e942714345098abf8ca6194413485f2942714340d5831d065e08c410f8dbb1b3e1b0c32f8701043e0c94197821303560c7411883a5074e0f6453a8d210a62336c50981d31a9529d632a86511b7e29d250ac2ab0676146455f851d142936f63618abb8e3a1c0250ac52303560c74197823108f628542958d9f0d86197c3808dc1157614a46de4dc199a2074c6984abb843e0cec1d283a7077e2aea6deccc903a6342a50ac5230a56284e0d5831d065e08c432a86510c9e0cac192821303de087c6cf8a0f142628544fe86c30b2e15d432f8d350e020e9a64bc21f1b4d297632a86530c9e299452e859914212afe19d85190a4634e4155847b1aa22afc1d283bf0a52344255fc7010cbe1b0c2958a7294d3194432785670ade29a43168dbd09fa13dc24a847b03560c7419782310a2e144c6e08d51043e2aec1d386fd0cb21aac6e18258957706ac32a864f06560c741eb83dd07b2314c690802906da354c2268c97050609f455d8597157d37461d38dcf86ae37366d886fc9b8336f427e84f7092a06ac18e832f0462143c32986511b8217c4217842b18fe00646884dcb8786309a6e0c47b1b8209626e4c20303f9371e20a85f09b8b0d041e74dc1843e370432c86ab1b8709cc0da4dc18d7a1bf40fe83a51b7f195432885770af22baa6dec4fd09ee12540d5831d065e08c42878d39043e36ee69a86550ca6194428384fd065e0c942f885f308560f3c1348cd10426081c5358a7594ea15cc5384a698ace29a26dac025000d29a628786531b6a19442f9826904d629a26dcc01d000d29ce6cf81ff040e3372534c325065e084c0d5831d046229cc6a88d5319b6087c5348205184529ce28786510ca617c45398cdf002e320a539c1ab063a0cbc11885e114e6081c5348017043e31fa539ccd518ca10ac00c8cc894d3194c3278a7314ee18145344db78ca619442f94db58a1e19443298db384a217ca6d8c75d0dcd36be2f08cae9b5b1d2c35f4dab997634e42418d449b53145c226841c974715dc2bc8ba29b4f367c6d2c1b51b471af46d0c75d0d55367e10f82009b3b351410f8cee9b37141c28183590729) (ReplayFast.packedGroup 6 0x19544248847108a128c164845d0aea10a410687130ea61b2270cc551069d1b2e1a082651b0d0c860af803500660034004800f0016063405280a3006e00e4087811d132205ec4198839105a207436582b706420b6416e882f1092129c41d84070e1638641a08343035207d42ac85fa9c3335c41ce855103511c2e22b846908ea11bc4208847107e0a3c2518590894f129c2bc86cd841a0f2c36687290e151b2e0c680a3006a057c08e8033001a0024007800b014a00dc01c810f132205ec4198e19103a06444168333049a093c4178845058219340ac8497096e12e441d88490af2083431b86cb0e8e1d9a711c2870c1e388618987451c3f1b5c70ec76f0ed9386e23780d09c33002c00686450c9e1944329884b1092211c162828f04c21b4433186d906260b9c176811901c21a343ae867c9c2f191432786510ca6212c424884705e23856162828f0f1d05ee019800f0016063405280350072043c0af811d1322035c03a818f02f605f4180831509e2136c0ac88269c1721e403d88b69c03181430788da9bff0ae4143878e9bfb222c03d88d49bf321d403d889e9b1b0cd40038ca11acb07cc017839a9943078c19a83891941276e439807b1125209e410807b104d264606b8075032604146ed845709e613ec239847708f211b40be89d513a6276447780c313620a3c2c884a313b60b740ac478f84c20c4c36887630db1164632584290e22198c390874f09de112430b4221849a09244c88df10582098436886630db2088418942638a3e0d3208ec11d02be043c06b8039006a00dc03a800b001e0024006803304c60c5c6fd813b0b2220b414f80cb1ab2077c6ad459186520c9c18f813b01ae0a84152897f08ee041c0698591034235d22c8c211034e09fe293821484c700cc0068009001e002c0c680a5006e00d401c811d01ae37e4131813b02be1e3c416883904fe20bc70982c71bfa35645fb8591107e129470045919aba14b44178d8d0bda20ec42485791aca159c2c84dfd8276384c6f2c0cd04e235d62188d7084ff00d401980d71bf2057c01b800d0012003c005818d014a00e408e82630f1e20b409d827f033635646b882b38862033213fc033006a035c6fc815f001a0024007800b031a029401b8039023a098c3c7813b0196356c159827f04b11e3e18d813b01ae04146ed845708e611dc23c846d01a61e3c4bf89d513a62764252864b0b0e26441638dfc8b0f0c6418a819b1ae2085c1a685870691098e0af826284cb14ac0d44263827637fc41688391c16384c1328bf91ab22fd46ad82631bc9099641780cd04ce09946038c031ae20ccc1a08345049e20ec42285771aea159c2c64e13819635746ac852d0351384612682d50336383e6038c030665382e1268e0b1c1b093416a819b0421382e0658bf917ea0ccc16782569bff04ec06b8ddb1bfe115c239847708f211b44c889d513a6276416384a50c9637f60a886950d2e198c33287210e2610e421144e78586139a6c6c40708de0d046fe8d8c9c13064c6ed85030665381e0a88e0584c21a5c701c7530da537fe0c98e03020937e60878075031e05ec0878df9022a37fa273c2e104bb139c12e4e038326376c281847308ee034c4bf82d5049a0cca700c1510d2e1a6c33286690e261da4214863508ba21242f288469bff0c6c03a817d060213cc26984db1bb6220c03d88cc9bfb078c1ce4dfb831e05ea6fcc31b00ea05f417c830109e6136c6ed8df7915a01ec43b4df58d360c4c33486de98d3319c63483329be7219c0858a4a9be3268408588309bdf0cec215841a9bdb09ac12b4deb84ce032a6dec3a31b7a07fa0e3c537038d37a62b585370a31379e13482549bcb0774199410b832611dc0854ddb8326042a6e9c53906d936be3a586709b3f0a5c141443f8a5a146221cc43f087213ba6cec42f08353286018800699071dbc36a465d84fa1972607c56b0a3130161398c8294e7191c26486408e8b191c32046af8c9212ac18981510db21d8c34a46818c9a175418987450e8e1b7232ec0e10d02197435781b28e6309a41358d588e1b14ac28c46578ede1c3213cc75b0e6109d66de83a4823b047401b821d14e61af40fe41af83fa1aec32b87310afd047601b803502be08740d7827904ea028c0c6800b001e00240068203058e04740a886950cc61b641898c0f180a2fdc2968ca09993195c398857a994309c40d4411d82be00d401b821d035e09cc24f81b10d561964346811d19070aac12c44e78da21b4c33186650db21a5c18984e702a106be0d780e10d5e1ce639c86808ddb1954328864f171a16645c246a78a0e0cc419780b08c1b06ac32a86510c9e13f427b832f063a1a9c2b586290c1a17042e1822f011a023c1f384950d7f0cec003468f8e3a1bb2306c6a70a1a14bc3068cb30d7e074c34746bf8d4e183465f856b0ca2193c31486bf1956123c6d746c5843a080235fc6a70c1a15ac328864f0c561434155862908f6195435f81ff0406162c65b82070d1f2afc650460d8d4e14bc286856b0ca2193c31582ab0c5211ec32a86c50c1a34f46a7868f0d7e07fc101858b0dff354c360c20918551afe32a864f0d7a1b0c32c865f0d561c040d883a704320f5c2e3468f839e376c0e9820319be07fc36081a70cba099c3478c831ba630aa354c01d01291836353856b0ca2193c31484fd09ee)) (q (ReplayFast.packedGroup 6 0x139e20184e707351abe20180cb081a00040308d5d07da0e24273c35b039a07ca0f2c18d1bf237dc41389db050e139a070c107031e035c01c8035006e02940c680750016003c0198dfb030613c427984f509ee134c26b84db09ba038408f812104ae0b5c0f2886910c2217c32383c910ba19f6064815a83cb0b5c19980d70492382c12c8283037a079432cc007066e0e6a206cd5d1b1a3562070c0e1001600240068730860f067c1a7426f84de3562107c86b00f621ba070c0d700ea063c0c184dd09ae134c25d8107023200d401b80a5031a002c0078009001a00cc18382db01c2214440f886510c2217c161820e85b7191c32588e0841f127c0a4845b08190476335872a81c30034004800f0016041c03a80d71bf6063c0c184f7023a00cc05280a3006e00d408c830709ba136c26b84d309ea13cc278815d031a032c09c8001000a01847098d5d1ab22fdc6b08203049a067419982b705b6083c1e9834b0ee21e0c41386af029209cc34a80e10cc619f436c86590d7a07f40ff807b05c6234414783128f0708bc0f181bb06da0e6a357c18d1bf237f4413828708460bb435788b28ee3225c44983a111210c1e06b8075031e060c26e84d709a612ec0c6830710a2207c434886110be0b0c0a48647093e121634986950cda198c38b872108721212183c075031e060c26d84d709a613dc27a84f309e237ec08e83068ecf191c18646418ab21872186c89b111e108c4554307819604e4000800500c2384c6ae8d59049a0674199820f07a60d2c2ac81f31ba60e6a08ec18f1c2609341678332820f063c08c80d7007200dc05180a5031a01d4005800f00120034019811d050a0c5c19382a1054a0a6c1548dfb030612ec27984f509a6135c26d84dd020e1d9c1838121018a0c343208423145a28ac1e48a288c8328e451d83c9146d0c365108a1d0792287a183c0370ece046401c80a3031a01d40058009001a0c343b8830714322424161864102911dc6000822f046614dc0e547678c8e192c5324307823200dc05180a5031a01d40058009001a00cc18683070c8205244868905120e2444366c45b04f51906005800d0d2a1a5c33186650db21b4c1898261144a0bb450b4307860e1b343c18913121a241c48880070c0a116c1178233005e16541cd86410a7a1dc430c86d18cca1d42366c2c31442288c50f849f08b61a360a5840d89de1a543b18720861b0634186840d058638140a4440d921601ec481430d940e01ec50d411d831e035c0828ddb08ae13cc239847708f211b40be818305be0be417f8301060a0c3409180c3081a1a3408e86470c962d8208ec6cd0932047457d8dff160d1b3657e8dff16111a365a88af9160a192c6ff440d9662192c5958b2d165e0f2624c811c861b0b7c1868a351492289c48482bd0c960a2c187cdf502910c360698319061a248c3c3893512a2255449e8607061e066c0fb8918861f07d41318d98861b0c6416f830d02921a5433186d904e207b40fa8533039a000c01782631b2a3664663844b06262d541458b06861b0c3415e8b2b165a2cc4252859082f7125c25884b5108620fc08ec4bd081904660c680a5014600dc01a803902be04740bd807501ae043c18b8dfb061e20b41538847001a002c14f8833053220d4325842302321a3432c867d01c6116c14283c904f5108e1708dfe8793063405280a3006e00d401c815f023a05ec03a80d7021e0c5c6fd830f105a0a7c419881d06520c7c1628766864306e4117430f86520c7c142810f01ae002c007800d00660a84152829b055223944bf897b12f2262c23b8107018a261422e827b057204641e4868d13021964250867d0b22038a13dc64b04c21b4433186d90e9e0c4c13d861682f704740af810f007200d401b80a3014a0634005800f00120034019899102f620743bc882d10720644190831506320c74187842302ae12d425b84b9107e20ec4248e31033620bc16486cc9c63361c0fa84278a3a0d3a211c30f06420c7418c831502be00d4019800d0012003c005818d014a028c01b8039021e04744c8817b103a064441c882d019220fc211882f084e20ec36682c90ecf212425c81588d9b128471388450812155c2ef85710d99109e0af80350066003c005818d014a00e4087811d132205ec40e8321062a0f22211c0c902be20e43bc810f033607d42a883c9069e35c21e4c191096e0562187c033001e002c0c680a5006a00e4087815f023a26440bd883306420c540af803500660024007800b031a029401c810f023a26440bd881d032238c441f8159092e12c425b84b9108620ec424830f0c9218d43b287670cca199c3898709084e120c1e4440d88b2103427784231c6b1c84716c7630e211c9e334872709dd131617b8e2d106d0c3e250832105be05ec019800f0016063405280350072043c0af811d13220c3c15c883702320bd417d868d106a212c32c867d01c61164262860f1c6713bc38f866d0eda18f2718c321062a057c01a8033001e002c0c680a50072043c08e899102f62074717c191096a0562716c2df05fa0c0c41a884b1c53191c6ff432182be00d4019800d0012003c005818d014a028c01b8039021e04744c8817b103a0644416832105ae38a40ab84b70972384441d8849105e38ae16484a69c5309ac1904e27894215dc3664e2586ba00c2364c6510ca6) (q (ReplayFast.packedGroup 6 0xe3411581f2854719542ef41e580f601e46f84149820e04e406580d5023200d4051818d0016003c004800d0292079410c82f7026e04cc23d80611c26358410181fd0d86197c38082a3074d079618e831b019601d420b800500c22fdc6ae8d5903ca14b415884ad026d105e18e831b019601d409a81331c260bec20b84030ee213441f684890f0e11bc285441783ca191c6fe4149820e04e406580d50232035c01a80a3031a01d4005800f0012003401981490432092420b806117f22fdc7098bf5045e35841018333036e0b3c0fe81370d8611ec32f8701074e01e441a8837084620ca20bc249019604cc70982cf082e0c1c6368c6b06650526065807508ee00140308bf91aba35647098bf50a5a093419982cf026e0524256c4d104ba121625684af069d05265fc8bf506660adc0c688270292276a23bc0cb0266384c167824d17f22fd4199441798ca318c199425f880e1dc426883a907d905260a486970cca1b4c12f440d86060bdc17e86ae873320f403b887c854701e4262883283cb0b7c0c6882713b60a8c161814908ea1a540f28663051e0c8636c8312862b0bdc36a4307866a328400381b903e50c162e785a28603037c44f42a3863a0b7c0c6882713b60b0c0a486950cc61b64189828f0c82079213bc249058e052434986950cda198c3b686d9045e08cc0db85950b7e226c46286470e8a09dc1894139820e04640058009001a04e212ec4031122142a0e3c83500ee21d209cc139038e355a0f3c4431195071e1338d6a8273032c6ab410781aa046406b803900ea003c004800d0066064c0828ddb09e61404239847708da041c09c81e7038e0ac409941e781a60c6409182f70266001413381f504c635c209cc319023e099c06941078066035c6ed846d08ee11cc28084fb09e6064c08280d5023200e403a800f0012003408380d30272092409181c7026a079c19b833907d9079e0078009001a099c6b8834d069214941d483d28273064c0828ddb08e6034c23b8e09059a09b409c41c78002001403081c6820f376c23b84730326041408380d2838f0fb41f7853506d504e609981f51ae200141314123824601ec03c89a08247274403b8ac4823f364419a81f504c63642083cd6b1ada067c070c3350699035608c80d7007200d401b80a3014a063403a800b001e00240068033031e041c06a8285062e37ec0c184bb09a6135c26d84dd01c2048408f812310ae21a4430885f10aa191c1738139053a0a5c43288510c0605f615c863d02f3387c189413990d2191c42f83c910ba0b9c429860f084618f4428876d0546032433688651b1e1c7c22d834109de126c42c4123864e0c5c0c68075053e0a6415386af05b6048c09c84f509e60cd419b8396824706344ed8df9084637da070c0d700ea063c18b818309ba135c26984bb031a038440f886910c2217c323849f090a052a070c0d700ea063c18b818309ba136c26b84f509e637ec1938285031a0a7c14c80e102461dfc357812b02730c840034123853e0c9c18b80cb0246000400287831ab1048e1938317064208bc0f3865881c306346fe882713b637e416182ed04b90356083818f01ae00e401a803700ea00cc07082ff0602035409188570ef6213c03d885b09b6100c0be811f0ee2001c1f881c70061048e06a80e1060a0c0417f82f9063a0c6416f8107031e035c01c8035014602940c680750016003c004800d006604e426d817d023e048c0bc877f118a21e444d86af117a191c2608155060e142c22b831511821814145863d0eda19b43a68616862b11c423588b9079222ea183c4c10c8e101420088bf116a166424d863f0eda19b4382873f079617542bb853d10da083e0cd81f482ab12d425b8155069235720bcc4030ee20fb41f883390ada001c1db8e250382170c2ab85df079a0e6209cc0d501c20c540c7813909e205e40ac4139806a041c0708301001a002c0c680a305f237dc17f8df9060a37f4323842313b600e470580330632035418e818f01ae01d4007800902fa047c091813908d211d4700846f08d237dc6be8d77066a0e1c0cd84171afe083c6c0844303ee220209ccdfd1bf201d4320813903ca101c302815d9ad203246be8d77066a0c1a09cc50b02aa103206ac0e105f20b7c0838119006a00dc0c6800b0012035440f865d10a90356070830105fe0be418e831905be041c0c7815d0232035c01c80350146063403a800b001200cc06a86d50ece136c09c817c8ecf0c1418082ff05f20c6416f87668dab2094455865d857a0524349866d0daa0aba09cc65d08de002c0078009001a033444b81390ee2100c1f68339075235741838d588cbb100c285840301ae002c0078009001a00cc4378403006a00dc00780090066000403084e707da153c1c481cd1afa19746bc486f881a04e425680cc8ecf06346fc8e0b1bfa37dc4138647057a052434a86630db20c4c14581e50ab209a40fa41e591a201ec44340d581c20c1418082ff05f20c640838039006a028c0c680750016002400681e50d5e136c06a46af8ece231206ac0d7031e05f4005800f00121abc23780d510de225e20180611aba22461c383ec90df11bc06a84030016003c004800d0272384c3c3877107d91e1e19c83a91ab235740ce834e8ee30cdc1ae80068d5f035c005800f0012003401986ae8e630fb41f8856d0b85) (ReplayFast.packedGroup 6 0x2264301817a84df12c4137424f851e192c15b878e837709240c881f1113e0a1c15381bb11a2192c21188ad05a20ccc328824f11a50a9e18182f711aa38a445642a181ae224c0a58267912a037c44681f185fa07c2106c0770322035c0c6807503ca21cc201820d08ae13cc27d850308d211d42378881110e21fc325828f0792164444184a110f608ae1d4825d07a10836201807702da05ac06b818d02f2221c325828f0296220406f81c7045608343288889049f0b143c7420d83220834285422b896212d444183c910fd083622d828f0c961364445860302f621dc152824d049e21ac44282c106261b5c36c86db0cda198c332876d0d8e1d443a2820d02fb173c30c417b851e192c0be41798ca61902071c033001a0024007800b014a028c01a803901aa041c094818d00ea20cc0bd8219049213140f8883501c606ec42340e3820e064406a803501460634005800d0c960a3c2118179106e020416886710666196c328867f1092038c16286cc83e309240db822e82f30a3c3258191084620dc16883330c9e194432a884b109221141768605058a165c0bc8a72837706443298559066607d429582d9035105ee419819101ae063403a81e51be206ec0bd845709f611a423a846f0e162104423883f1092192c14783c905ba164442181570942049c12f883a82f720cc70b84030ef20644133884102f61904423864b054105ee3bc8267108220cc41a81f1108e192c3038423106e05ec16884030322055c092877107360e5c6508d8a83e3100c2ac839b06ba0d6c27381cd049a09940f841bb9c3606444198e170376211c32584030ef2099c420822b05430a840bd850a85430a3c32584bb09b2212c30182f105420a940be8836854b064416882f506650a86178828f0c960934127882f108a0b042cc8e2084cf100c0c884d506b2142c1cd8397096a12dc70c422b9066064470b81bb108e192c41a8423106e0a3c20180d71082116c115883f0b220f2424b826f108508ae42388351082181c174864b080620cc0c884b50a1612ec26c884b04560934127882f108a0b042cc8e2284570b4471781251aee36346be4221832205620ddc40308ea15641ce843101a104a60c880d7031a04146ed810b0186031422b84fb0a0211e4236812900ee06ec124825705a20bdc70441bb831a048c5638ac90f2e2adc567828f0c9616441e484a115962b0c1d483d307a214941a6414988321252094c0d71bb611b423c8191020a0314061810b027627544e98991136227640a9828f0c9608841e48e0913ae0b7c09489bd05721e3a083c0d5023200e401a8037014606340058009020e0a140a481bb10ae25fc48482a1055205ac50c822b149106ee142829f054a0a9c4478839104a099c4604149820e0a1406a811901ae00d401b80a3031a002c004814903be20b440f807702d601e4427885b04ee0c3c1618851052e06ea13bc40306560c9c323864b0c9a21a443288630b7e09b62a985dc83bf0a8414d82548293041c1938317050a035408c8035014601d40058009001a0a7c14c82a5054e05241368d5903be08ba136c18d038e09b403b82e9103a20cc115884684db20c44108873110e099e0b5822b8586192c18741dd80f601e44184149820e0a9414f80ca820f035408c80d7007200d401b80a5031a002c0048033020e052442b897f1212376c0b6845708e611e45208a49094a192c3464149820e035408c80d7006a00dc052818d00ea002c0078009001a00cc085882d00ee01e4427885b029207745fc8d5d1ab22fd429681a7034a134c16a8247026e079e17b833283bb035c62f8d8318c2361429681a7034a091c16a833305fa06ee42980df10be11a40a5c4d506b211520a4c40301ae042c40f81490196033423781bb00c211dc42c84a902961a643338709079615c41598d71073a09b429081a5048e08520ddc0cd08de100c3bd882d01ae001c3b881351c4a070c1cb84d110a610b406f845110bd05266b58d6d0a5a099c0d3413986820e5a083c0d5023200e401a80a3031a01d40058009001a041c09c8839104a01dc0b5816d00f221e445b81bb17f22fdc5fa8315049209dc0a4833310da0b3c11781b7061906ee41280cb062a052613b8e1110d904e609c80d500ea002c0078009001a05240ee831b063a12cc6ae8d59033e06ec26982b1026d06ee0a4800d0966002400580d5027207746ac819f001e357419a810701ae00e401a803303ca0bdc09b8485026600040308d61037611a41c38d5f1ad20f6c22588ca837711ec01980350072035c06a81e50016003c0048d5d066a0c7418d831903ce07cc11581bb1ace0b341ee8385074e37346af41e787220e242858d5f099e122c1ed81e71ac509be268850a83bb041c06a80d7007200d40058009006612cc0ee8bf917ea07941378249066509be0a4800d09660024005826e859b142c1cd84cf06d907960f2839883bb12cc0a4813901aa00dc03a800b001e002400682cd065a0cbc6ae8d59033e07742698d5b026e0aac10e81b109b7368c36242cd97f235746ac8bf5033e0ccc166813709a70cd420184d1090a097428583a908de0d3a259c149020e003c004800d1bc912b6267850a860f0cd41248307000e06e40f64489981a30441994477868212cc1e844178a9e154428c438d89a2100c18e831b095e0ea428583ef07da)))) (q (q (ReplayFast.packedGroup 6 0xa41174139865e0c740158025045d04ae22680e282530174003411f85f204ac0c04119849a066c0f641078c96116c25e84ee81c70cdc1b640d5880e04e201bc4f70c9e1cc2018c31d09ee0602007c039006a00dc05180a5031a01d4005800f00660354083819100620a1419581df01c620b442b807702d605b403c884f10b609dc201811910ba04a422b84f309f611a423a885f10ca0f244308591094208ac42c411988061dec195819101ae12d4237850b09b21354434885f01be214c14e829710ca2144301817b10aa052408284b5063e0882082c125000d038e14c829f04a900c608380d50232035c01c8035006e028c052818d00ea002c0078009001a00cc01880e3105a215c03b816b02da01e4427885b020a047c32286510ca637cc432825f041a217208fc2d70ef6035c08f81e710ba04a427d846910be037c1e4885310c2088409380070293070c712410581ae214408286450ca2194c6f98e1510c90416428885708061dec0c8811f020a2174094845709e613ec234847510be21941e4828f10c2164425184a110ce21641d483ed07de09741e7835b0b6e161428c412990ba100c3bd81bb025221841e4885e820b215c2378104823f192c08f88648253100c0c884d506b2142c1cd8397096e109a08fc4030c8e193443488630b7e092c136410590ae100c0c880d7096a142c26a885f01be214c17e81050666091c0d084b5032235d40ad410590ae0adc16c82dd034221346f984a710b20d0436581531b21038e0c880d7031a01d40828ddb0216030c062845709e61404281847908da25fc50c8a411492290c03b80790c960a3c06f83c9141228fc2c88a27148a128c25082fd149628f416e83a906660fbc11482828063041c0c880d50232035c01c8035014602940c680750016003c004800d006604a4071877f107201dc0b5816d00f221e445b824902920b5c0aa833302960c0c17e8457118a226c06f88bb08ce11ac45c88c10c0a09bc45e811f024e001c1b381b90061047e2338249023e067c1a68d9282ab19143288653118623045fc80c9041a22e20a5c2d704921dfc0c8833306060bdc17e88c51156226c06f88bb09aa052c460860503ce22e422e826f117a05740dd414b91560b5c0c883330efe179c45c814b02aa142c0aec405080222fc45a815d0b0e21b20aec2bb1c4d052e08f819f069a09c46c2414984920644447840d02920ccc32286510ca6230c70a88c082930b4412b40e380660034004800f0016029405180350072035408381290322035c0c6807501c60b5c0bc816b02da01e40a5845709e613ec281846908ea11bc0a4824905420ccc18182fd04ce05f445188dd1c0209bc46c838d02b905f618182fd05b6092406f824f1152229c1c6860302b9052603b80d7031a01d40f2877d1102221c43f80df0c96071c1e481491105052e03c816d02d6035c0c6807503e205f432286510ca6097c13d814b11a2234c464820d88ba083213dc31d01ae0b04329864f04f6228c46e8e01185509ee329864f01be22a415888a684cf228406f88d684bf03245fc417d84920b5c0c880d706660c0c17e864105b6097c0a588d5113e2344302828b03ce232422e826f119a12c4267850b080e102446388cf094213bc38f87210e4619b433186650eda1c1c3a8874502fa0f2a12fc2d703220924199830305fa190416d82a1080606ec0f3824f1146236c46e88d711b21174700826e849f037c45083c9114907c60b6807701ae06340f2814b1102079c43f845903e219143288889041b128c2778e35085107c620181bb11060f24324864b11121794443417985ae063403a824f03e220d40bc84fb08d211d42378841108e20fc32586070792210c1108127060e35f20bcc1f1106a097c41e814b108205e4423860718560834420425f83e220d4124825f0c8a193c32886530caa212c4248847108a1324176828b0c0a165c3a2876d0cda1b5c39f83130baa0b2429e820f105d097e0f8883504920b5c0c8833305be0c0c42584c904ce1904423860503ce20fc22e825f04de210c25884ac84df191c24c8e3284cf0b5c0c8824906660c0c425864705be07c441a88410c1e1904423845b03ce20fc1e488430962097c285826f024e12340ae830707a1097e2648647080e102441d88450942165c27787451c3a1c7a127c779031a01d40f2824f09e613ec234847508de2104423883f0c960f24421825f0293099c09383b10291097e4238841106a181c137812704be0572137c2d70441093e201814b1082093c423864b03ce20fc1e4884303760c743648e11105d079e16b819103cd099e3b88007037a00c2127c4030ca6179c0dd85e5107e210c424864907910836423864b08060b5c0c881bb10860f2441f81e7896a19f20ddc19104dd038e019800d0012003c00580a5014600d401c80d5020e04a40c6807501c605ac0b68079041a09240dd84570a0611a423a846f04ce0a840f382a504ad079e1248191049e228c46d82870c96108c13d88af056e079a127c2490322037c45388a10c960a3c12783c90666164445284a1071a2272150c8cb03e20c020ddc24901ae0a840dd817902960a9c17e82c1836e0a0a153c191054e228c46d864b084622bc16882f70666193c46e860518550a9e06f88a7049e0a9c32788a90563180c61542a783220ccc18182f71152) (q (ReplayFast.packedGroup 6 0xb242eb87410e86198c33287610ea218dc30d84ab093a0a5449d8b21115203240ab810d0212049c6e54199850e147432986510caa077c2f9856303320cbc192825e850f193c32a8b250ca62c9c0ef8b0f0a7e194459481991a9615d453d826d865e0c9410a422b8c9e077c3cd822b049f14a41a6422b8c9e2c5c27e85070332193c3288b290caa2c940ef8b0f045615cc19f8d0e83cb166c6a841df8c9e079458881df0066141c198832f016a09b440241e583be00cc32a86530a0e140c0f2824f06820e7464b851d0ab9093e3278655164a194c59381e51466150414981df006606643288b290c8a141c28184fd06620cac58b845d0946186c3a786630e22093c402803d1152043405b828588520cf41ea42298a3a092a0f2c1df0066066432786530ca2141c28184fd06620cbc195832504520a1429e839d03ea0d041a18b170bf609c40f28c7a850b08a40cc850709fa352c2a8824b04cf0d041ea424b8ca619442f842298332141c27e83d50c9e1944594826703be00cc3298b270c8a140c27e833106560c9419e8341162e117425182290a7a186c3a786630e2210a405b81e5821a22a405e81e4845319443278b290682194c1a18655164a077c019857514f60cbc195824b03e9077e0cc864f0ca62c9c32a8b250ca22ca42838503065e0cac0ef853d0a8228cc1148be7073a07d42ba85730a5a29ec588819b068217ea114c64f0caa2c943298b2703be1504519804f100a08a4588826d8c9e19545928651165215cc0cc832f064a308c036821514f508a63278655164a194c59381df0a8228cc0278805009206643cd850709fa0cc419283d507a60d041a1822904da29ec034893b04f7056413bc061000d09b63278655164a194c593854114660664328832f064a085c125c19b0bf508a6328864f1652194c0cc8655164a0cbc1928c230aea17ec12f8a7a83bf06643278655164a1944594850709fa092c2b98b1104ce08a40ef83d484cf193c32a8b250ca22ca42ba8a7b0332194c593832f064a0a4c1478a3315ea097e0cd82168453194c328822917ca14742f842298c9e194c5938b1708ba194459486450c361d5433386b70caa2c941258573162215d453d81990a0e13f4197832504520f5410b8343032e076c2fd819b1465092e3278653164e06645f382671a960e4c32a8b250452092c3a186650d6a343c12f846511520144519801b03b5099e149829514660144454425f83322f9c6a583930c9e1954592822904961d0c33287510ca62c9c322861a849706643278655164a191428384fd0bae0fdc115c3d5162108a612182451466013c40241df8332193c32a8b250ca22ca41a08b110ae62f9c1c98d4a8333148c2b3864f0ca62c9c32a86510a0613f42c4819903be11742308465162e2c3c45483410866031c2f941df83be15c43278653164e19545928651165219142838331065e08a449d84ab059607c431b831105260a543b08a331152198c3a085d707f60ffc587880500a202d2114c229016e19540ef85710c9e194c5938b250c8a08ac30d874f0ea21d5c33186650cd21d843a18689049622a40c581010066093c402825d848a0ffc2eb424b8ca2193c5948645018a030c58b8af509460b1431b422b852a0a3c45480c315e908a632784fd06620c940f281df0ae2193c3298b270caa2c943288b290c8a140c198832b09560b2c31b81f10ec20c4414982950cc628cc4548741021a175c02883fb161d07c616584ab0c3618dc3a781c78ec61d820ccc6550ca2077c2b8864f0ca62c9c5928b290c8a13f41988325033228cc149824303e202dc0e3861b0e9e1d4433186650ec21d0c2eb84e50c6e0b2c0f241c78452065c0f880b70caa19442b385890c9e194c59385070a060cc4195845b08ba11842328b1f162e2c3c4548341021211340e38394845307c405b864f0caa2c940cc8a330486194c593829303be15c4322850306620cac115861b09d211942eb88a90e86043433280330d6a076a0f8c64f0ca62c9c0cc8a330526102c32881df1652191411481f10456092c30d424f8a0e0cc419780b484971914328864f1652194c59381df081606645198293045207c458b8655164a090c2b385890ae21e6c283850309d2116c23085d7163e2c3c3a183410cca146435a835f03b600cc1cb422b8c9e195459282430ca62c9c14981df0ae219142838331065e1d443aa86650cce1d0c35b85d703b60ffc01980b5100908a622e84a30c361094716874e83e3066432a86510ace16240ef864f162e07c42178c7883e3193c58b86530caa158c1a081f0841b096c2f941f18036284c63641998caa19442b3858b0406077c327879b0ca60cbc1958325063a073c2f985191426096c0cd81f10a66083400b8c6903321a940d9420d82a6330a0f8ccd9002e31e20efc5670c9e194c5938655164a1e6c32885070a0614f42a0853f14662c3c291858b0b1217c40ef83410729079e335868a83cb056c49d41df8ca61944197832b0a3217cc29c819b03dd071e32986510caa141c27e832f064a08442c585930a2615a42ad83d1068217c20ddcc23040a336a0cfc5c90a26171a0c0c50306620cac084801f021905f615a825882f7354410f8cf682f314ac55f416b9a8605762f08d5282ab0ad409941538ca2193c31484910c19052e3598ddd06a90526197831d005e) (ReplayFast.packedGroup 6 0xcbc1958325063a042470482870862011c2068006813f1954327850306560c2c120809f14c205dc02889f701d2376a051c64f0caa194c5d480a908c22d7422d8b9909be1a0c25d88df051e1b64350865117560b2c0c4864517fa03a407689f703320bac18981770482028c5308051177902a632786550ca62ea434184bb11be0a3c12d874f0ce606243d286450a060cc4195861b024202dc060810d03022e3c01980070582132440b8317015202ba18bc6550c9e0fe41fe82d116ba0d0420640a980661954327832f064a0c74120823d047229845588aed00a22d7410883fd062e02a403a822e8993012c02680c485830cc4195864f0caa194c5d486830976237c2818121016e04241478651175619143a786170db21a8416581890a0e0cbc09e8171173203a407689f703320bac0b7831300ea027c16041718e421a84328864f0caa2eac25581890ca62ea4322850706620cbc303819901ce27dc26384ef02e201d405082c18162205a090c64f0ca619545d4828f0c8a1d3c30b861b0d0612ec46f825b05821324090437f9732181c0cc41218ca2194c2fa83310656140c086803303021c84379864f0caa2eac25581890f4a2ea432284f7000e048419e8529085631dc269834116ba0314025881707fa13bc1bf843d06a2113c5cc44d38c9e19543d282d1069601ac0268816824336dc206852b0a460b4409082db18f51326328865304b6141c27e85f5050e1316218830d07a90b0629e864f0ca619545d4828f0ca22eac16584ab065e0cac5fc8bfd0582040c0cb8bbd03ea075c53044bb851e062423280bb01f912de3a386b6894719443278655175612ac251896f01922e3a25ac6530ca22852259c7530d0912c62838331065e022405944ad8db60c4a250c51f0ab5125e2908518891b14f430d40378caa193c2838037033d115e00086550c9e194c27b8331065e0cac18e802d005200bc0c181f303da27dc298852108ae156c5cc877101b62e1c03c8c308917090401e864f0ca619545d4829508ca062c28385030d0a1ad407f80d7090a0e6c29e81d9035611ca242c0010caa193c27b8331063a1dc40148b871782060c03c89f688f3062c08080af08eb1a143a9867488e71954327850309ee0cac18e845505062e6406e819888cf141c27e82871426148c22cc529079d115e32a864f0a0e0cc4197836700460d845c380b316ba205c01f80791781109e1118cfa884715c431b440d8caa193c28384fd06620cbc19283d1075a017c03083ab174a02c40ac8031170e205c4b789f700f2044c61a4409852a185c08084038eae1006394868887970dcc68984411a0d08ee11d85d68793339c10f8d2485fb150c17e43919a3e34c41ec8d4c85bf0b2c0a8429785be0a5c68183791a150c9e2ad80490ab90c1e3298326818b195432780c50a7e0c1a062c6550c9e03145ae420f865e0cac10742d58a820b521c6c6550ca20e1e291858a870b195432986510a36156c289858a84f713f4198832504f603321b6c6670ced0cfe329841f064f194429185f0863f1dbc34f4287850e1944329831984d617d218bc1e105990a1e21782d102f209ac143812105b605aa18ac12105b50b7e14b837b05bd0bb66908d430882354a16dc6550ca2193c16d82ed17550c3e329865104d617ca186c26b050d0c1e2a28a608603344c1df8d3c818b150452640c38ca6194406280c30be90bf60208be485f319443278653175a19545d585070a060e745b1853f007e2f9217bc6530ca2193c5d68607173d0bb62bb8ab485d32bcc2cd8b8c808b09c429580cb008a069a16dc6550c9e0b6a16fc3751a3d0b7632a8653010e193c5d488df14c22d742a2804317c90b6e2b9857915610b6632a86530a0e140c197832b03da0e5c299855a83d31954329853303d2157216bc66b0cf50b460bc82a1065e0c9410b82d085ab00f45f242d182f20a84327865116f219545ba8a950aea06ea166c52b034d0b1601280b28583062470342b78a0e140c197832b00923592158c02f03e50a9e2838331065e013c05a42a58a421954329853303c61572150c6550ca20cbc192812f053f05e410842878ca6194411fc5230be508ae34a87630d0504be2c9850f0b1d04861978325042d02462ba80691845021e2b1850d0ac101660cc80d9016e0a2432a86530ca2193c32284fd06620c9402c89fb13ee27e429f81f102b6240202cc0d703320364115836f01ba08fc05b828901f21954329850309ee0cc4197832b063a060c0bf812104aa17bc0bc8259025e0a1c20e8455005201645f7827d17a214e42ad81f50395016627b80d7063a0cc40c180290caa194c197832b064a084414f855b06d2024404381cd03de016214fc6550ca2144c29c858b1aa609f467b429797b22f541b98be4850f1954329864f0c8a140c27e84f70866114c19e8b99173a14fc114c61b07061d543a386f68243066406b82890242195432986510c9e191405e8b8f17262e4429f81f0824308a418e84f7066205fc32a86530ca2193c2f882590a4604846a5896f0a7e25c211fc64f0a0613dc19b833b08a21e8a115c6550c9e13dc198831d07f60ff41f989f7102e2e1c043818283bf0cbc1958db903e50666115864f0caa2c943298b2703be2c3c29f846107f61944594879b0c8a140c27e833106560c94143851d0be6066453d823f0aea))) (q (ReplayFast.packedGroup 6 0x194c5d480c311be0a542328059016e1e9432285070a060c341ea833d0a5210a41a687110736198c29e874f0c3501663278655066213f4192804512de0a1c0ad40458c9e19542838331065e0cac192831d013e035c02c80b51c12205c46f804505a201ac5de80fb050e2fe2050c12f05b6308a022c507008a13f41e883d30a4a15c432786530caa2ea4197831d064a0cac04f80d700b2382446f829508ca0cc405a88170ca22eac16584ab0312191428184f7096a18dc3b086630e421d3c30b8453173211142248c1d17c2029c2774059808a027c06b86510c9e19545d582cb09561e943298ba90c8a141c28184fd09ee0cac18e803301d22e3c08780a111be119414a80a302060b4423b83d307a22d742b8842b00b218dc0f88761018a198c3a7861708a60a0c5cc8021037e1114225836b1a35040e0c486510c9e19545d584ab059600cc0748b8f021e040c0a7832f064a01cc558813b02f2085a09dc3bb0541040e34d86690ed2040a096ccab07863002051c189025902860878045013e035c328864f0caa2eac16584ab0312194c5d486450a0e140c27e8331065e0cac1928109018e02dc57f814d0d2e1a6c33286690da61da40508637032e15c410b80a2821f011404f80d70caa193c28184fd09ee0cc4195831d021e05fc4fb8113174a125409d88df08ce0422074c045013e035c328864f0caa2eac16584ab0ca62ea4322850309fa13dc198832b063a11740b8810f02fe27dc0898ba5092a102c31a87650cca1c4c21280b7017a03a20b8c64f0ca619545d4845d0ca22eac022809f01ae0b2c25581890a0e140c27e8331065605c446f8109016e053434b86650e2610a419e83d1050d05c622e8189052a02f4096c10104560532022c64f0caa01140968493174904b604f80d70c9e195428184f706620c7409684bf098612f45c389f71732060c1f2845482df08442c5412d808a043c1cf86510c9e19545d582cb0956191424387170cda1d7c31a40e98212237a022c6510c9e01142b78628808b027c06b86510c9e19545d582cb0956062428183310656011409688df021202dc0a6869b0cd21da4074412d8c9e195432980450ca204ec5c780bd06323182022c64f0caa0c7427b809f01ae0cc40bf89f702c601145c7816f11be02f4096416f8caa193c0228b8f063a13dc04f80d7066205fc4fb81630a060cac08480b7025901163278655013e035c1988503065604ec46f8109008a0eb414340458c9e19543d28045000d04ee3278655063a13dc04f80d7066205fc4fb850301b62e6420a8452825b1944327865517560b2c25581890ca62ea4322850706620cbc22e86350ec21d943b486630cca19a434187210e261a6c277842905be0f1416883a9170e0fd41f9881716ba02d4153804d0066298446f82930201048612885f4820f0c9419782110caa1944168812f05b606ea022c64f0caa0c7427b809f01ae0cc40bf89f7020e027c0af80d70276140c195812117e604f4617812d008a376a096c09f02be2fcc09e8c2f027637aa090c0d70caa193c197832b064a0c7400e8029004e382423988de820f193c32a831d09ee027c06b833102fe27dc0af8507065e0cac19281030eca1994083801d004e02d470481ed102e237c530848b05b9041e5f980131871040e32786550ca22eac074c2cb0956191431a409f8ca2193c32a8bab059612ac322809f0cc61d8421181790caa193c197832b064a0c7410b8ab101d2040c1038e0e820703a43278655064a0cbc0bc821704122ac2074c64f0caa027c33187610ca22eac16584ab0c8a18da060c073184502a6296834c814b15c428384fd065e0c94030821501470f4c16d82d081430a3c130409f8ca2193c32a8bab059606243298ba90c8a141c2818331065e1a0c3a7809f15fe028446f8465052a03fc07e8033017a02d45c78817007a00fc5308b5d0146065c0cd8ab100d20294246839c814b08f419e834105a20fe425340a38c8a0cbc195848d03e902863278655013e2bfc281833106560284135810881431d3c32786530caa2ea4322850706620cbc0518b9908b6028440b80b50992040c025804d14c2021c1498c2118f2186409e81708143193c32986551752028c5cc845b013e2bfc39086a10ca22eac25581890c8a02a4074830905260a2c53081990182039c08189f7098e13bc0bb80a501422ef2074c74f0c9e195404f8aff0ca62ea40518b9908b602a436c865117560b2c0c486450626185c303819901ce27dc172825116850306198832b0a06043401981810c9e194c32a8ba908b61c843398651175612ac0c487a50c8a01445ae83fd09de041c05684c7174a01d44fb8031025a001a051c64f0caa027c57f874f0db219445d582cb0312194c5d486450a0e0cc419780e901da27dc0cc828b05d60c4c0518103018e02d45c7881708ba090411e861b14c22ac429e820e8147193c32a809f15fe1a840c486531752141c2818331065e0cac08680a30152205c02580b10992021c03a8c79184204f40b740a98caa193c120823d14c2383455840a38caa193c0268051102e0904530409f8db21a8434186510c9e19545d582cb0312194c5d486450a0e0cc4197828f0976237c05484df08b611742308b99171e2d7406080e901da27dc0cc82eb062605dc03a80b1102e027c05140c18caa193c3d285030662) (q (ReplayFast.packedGroup 6 0x195428384f7063a0e5c09d8451157e17c41a08b7907ee040c59482830a6615740db8af3047615c418a40e78ca60cac02781710caa0cbc043855b0a662afc0f6404f814e0cc427e832502b6029c328864f0ca62eb402283310a0e0cbc073818111c6013c1058b63016a0adc40d82d514cd013e328864f0ca62eb405380e70302238c14a800112e60114322833109ee0c740198023003e00740c189fb009e2d8c29f822918f23254627833d017a036c0af825b17262e7c65984150269013e2838503009e0e52105c64f0ca2029c0c088e304160cf43298bad052a011432283310a0e0cbc29f822918f200fc07d881b058a3252105c6510c9e0cc42838503065e0e7417c8b6310360a5c01480b281cf193c32885070a06039c105839d16c600c414b420b81ce193c3288653175a01142838503041614fc1068b62841719443278653175a082c2328295006625cc0c486450c361d5c394868901fe035c3a887530e46029c0738d0b18f2141c28184f7006230841ca8d1f028e2d8c1b884ef088e11545cf420b81ce141c281820b041b00c41ca420b8c9e1944019820d12e6194c5d680450c8a2d8c1fd853f08c20a1c53382430526186c3a887550ea61d1c3a186b70bae076c2b8826d156a082c61042878c9e19444718b010096206c328864f184238340348ab484b71944327850309fa10cc12d8b9281cf193c32889730312029c3298bad008a1914198850306560cf409d828716c60fec29f846118f23504147803304520e0c184831105160a4c14a86f10df21bd45948a6711c61dbc39487530096042434f87570cea206c06b80ed01ce184c0578b9f13f604f421e8172851f0114328864f0ca62eb429f83310a0e140c197832b021a2f94471803f016a206a143c64f0ca225cc2838503009e00c41cd404f8ca2193c3298bad009e0a4c14a8a6700a2238a027c38b006604ec05386510c9e194c5d680450c8a140c27b828f11c6119414f854114ce013c40d824507fe0a8430b844f173e0a9c5bc8341172602f463b828718e10a9e0c484a900d602bc33d86770dc61d1c395868709de112407f42a1808a0ffc12286510c9e194c5d6846503121d443ab87530e5219d434480af020201ac05e8b7906822e4a14fc6510c9e194c5d6828f11c611941c580330276062405380450c8a140c27b8c791a82186c05e87510eae2e4c3a9872906821c8c3448b7901fe0fdc25480d7087211445cf428f871600cc09d818902e219443278653175a0114322804d00a2206c533824507fe15046a08d1f050e18543a885f10ea60d0433a8b7900d602ba143c6510c9e140c27b8441089e2e7a114c3fb0a7e1184114420d82e2194c328820c82e314a405386510c9e0cc427e8325010605c40ad8ab516f20284039897284b731e468584211a81029e328864f0f4e0a1c12d830f0a1a143c053427b82062ca212dc083061d08ae32a86530a0e13dc1f783ed0a5e0d742ad420f840e33620f8c44d01e9028632a865101420b420d6c33707160d2a0b8c50709fa0f441ea8569071904ee29484b48207194432782f702062e7a097c18b052a119407e84030c35043e394869a8207037464e40a78a0e13f41c685190a520f52052c6550ca2143428985390a6214d42c580a4806300c419b8006814b33ec67985cf19ed027e04f896d129e045c480409f8206273c0898b4081070cbc192852b0a46085a018c32f064a0a7c01840598ca2193c2b3862a806300c427e83250662027c0ac80590a26159c02f83370a0e13f4198832f07a60b4406482db016a021469a8c2306d20f041c58d0e80b3017c02c84fd064a0cc40ac864f0a0e0e341e982d101920b6c0878085010624bc022864f014a35442cd8960806313f41928331013e056432a86510a0e0cbc18e80b1014e018c06483ad07560ebc052823300620e1c097403189fa0c941988159008a1944327803112e615d448f4031866200c4283832f01620114328864f027615d440d8af3171a01a403d8bf2827701143278a9d14ee266c556859b022632ea097c32f063a08cc28383310162193c6118c531aa2088c400892f00d229da064c6550ca20b4409782db0191043e65b8c23027a31ea081c115022227ca052c6550c9e14d42e0409f8a0e13f4198832f064a0294030805d016201640ad809f05a20a8406440e9835a33ca064c64f065e0c9461182150187030c3df80730fe1030e035806d123d027e27e80610a0e017432a865107a6148c04f84770186029c2c540c3866e141c27b85130aca0fbc1b440a7865e0c9414f409f89fa141c05340598a0e13f414383d307a210c418340458caa193c28384fd06620cbc19287a5008a25bc0ad815900b2030c143809f0046001c02e840d0162028e1c58054813f0c9427e83310c9e1954022896f02b60a1c0ac87a50a0e027c0038061081a0f4c218833f171d027e32786530caa2ea419284fd066201144b7815b016e030c46f818b00b200cc32284650812140c27b832b063a008400f828308aa0dfa02cc0590c9e1954022896f064a13f4198815b0ca2194c283809f098a17d204fc64f0caa01144b7832509fa0cc40ad80c300b21e9428380c9013e028c13d80a7860e0f4a051c64f0caa237c283832f066202d440b8457005a298416e803d0909027e32a864f064a13f4198804512de056c0648b8f0946) (ReplayFast.packedGroup 6 0x1d7456d8add0dce14fc1a940918446041c0ed8adb15be1fdc048892683b7165c3ff80791351041e538859714d9030e02c80750a261944327820d03b605c2055cc0b041233da031c13100c502963278a9d0a0e0e7c27e83d30caa2a2c54c8a6d0b320a9a031c05900ea0e7c031405981560164052805d00be030c28384f70a6e14e41f540a58156016428986510c9e076c623405987ae1454289850d0caa194428384fd09ee0e7c060805d020e0fac29c835b00b2162c1e9834b0c1a338c6058cf7014a0f041048a9080b3144c28686550ca20cbc1928203042a16241dd83a30e021c7436181ff05560162083c5130a1a1954328864f0a6e0a3c2c5860d0c5618a46058cf7055611ec1e18209053d030628384f7041a0fba055c5130a1a195432986510156030402e805f18320a3c2c58d350412041c69c860d19d614cc6988d3d0b9e079602285fd155d041e29b80c38c1a33aa060c0ab0a26143432a86510c9e0cc428384fd065e0c9418e81710466315c623806101622fcc0ac80c10b16314c10480c30c520eb406482291521030e32a864f018629d42ce85991531030619285130a1a1954328864f065e085412d85888157144c28686550ca2193c28384fd073e0a3c2c5828700ba0f4c13a860d0c5618a4155847b01560b441d287010e3a1b0c0ff8201016a16742cc8b64816b309c1048d50815713f4192833102b2143428986550ca2162c197831d054e02ac10c82311bc614e41ec8c1507863482055c50d0a261954328858b054e0e7c0f280ab016a378c53a8597184601cc49640b58caa16742cc86ed12be15e406040ab8a1a144c32a86510b16141c27e83d306620cbc05582db020e02d467b82b783c206920f2c65503fe1b0c38e8701074e07942cb859d14e10a9e61383c31aa10796327804505b6079453b427580ba143428986550ca2162c3278537033e0864306862b0c52302c67b82ab08f60f0c13a8200850f0a3c1cf832f063a08341198c570a1a144c32a86510b16314c1cf850709fa0a1c1e98bf3043e08241e18a6a8543173c1ec8b82851f0cbc192828f04210a7e13a81fe853716742cd8044851f143455f428b8fea203403e87c8850f141c27e850d0a261954328858b07a613dc5f98c47187a314c29b853907860fbc62b8c4307b208ea13dc26d0f9e01f43fe426d80f201ec4d341318a261944327862b026218a212ecb6f16da15d4547425b875a18a211dc2d10caa19445b282298b2e2a2c2ba8b66841b144c28384f702e214d41f6420b958a2d3c2cc8b4a83b70ec431441818246202a0b8c6550c9e0cbc18e819f0b8214dc117416d831202f4148810082b717a428c41518b460e8c55d873a82972af46e18ae4828f368c0fd412f880e12bc28540f98c9a1752076c0ed053603e208cc025012504260c6806b09520542081c33b1b3903e6236810881cf353410f8cf28157141c27e832f064a08541e980c8814f052c0d940a186920d3429283d280a31954329853107121282027c29303b501363948678809709141ff80aa806319443278653175a029c018818111c60a54027853d0c8a119430d87510ea619d40c580450662140c27e832b064a056c4b9804b103609141ff804d00a201d40148027015602b4034806b007e00f455a8b7916c6299c08c80d50be90146022864f0ca200c4025881b048a19143298bad014e06044718295009e14f4232861b0ea21d4c3a183ff0baa165428384f7065e0c7402880a1005a00ac1f8823505d10286050809d185e03ec61840a197f203ec5fe40518c9e1944018804b1036013402283ff064a029c27e833102b625cc3298bad0302238c14a804f0a7a1914232861b0eae1ca434487510ea61c8c0c584f7063a2f045de8bc501fe051c06b84ef030605b44fd404d808a091432286510c9e194c5d680a7006206044718295009e14f4232861b0ea21d4c3a183ff0baa165433a818b0662141c27b832f063a00cc0118021003e0074056818307e208d44fd8b8d00fa2bca025c3310a0e0cbc05a801d016100c6027853d02e2029c328864f0ca62eb432283310a0613f427b832b064a0c74018803303d2012c1c7815b12e6062402688e3052a119430d87570e521a2407f80d708aa0a0c13d404d8ca2193c19280a709fa0cc40ad89730312013c018804b072600cc29e81710ca62eb4197804d00a2206c5338293014201a455a8abf0421028602283ff048a191428384fd065e0c9405786790e521ae43a481db04ba065c2b8821707aa0282025c325014e013c01886550ca6021c0f586510c9e0cc427e832f02b625cc07388e30096206c10886510c9e2ad41c280691846081c60340e7809e00c432a8653010e07ac0b886510be6193c5b18033175a1e9c02286450662141c27e832f01f20a5402a822901620cf4003805f1c1a0f440838ab48063141c28180e7020600c41cb41038ca2193c3298bad06620cac0538503021a238c2328295009e14f4322861b0eae1ca4344818b0206035c07f80e70a0e13f41978325025e0d045bc815b016a25cc40d84bb007a01ac5808a671c1a0282097c6510c9e1914027853d06620cac0538503021a238c3298bad0206035c09784fd064a2e4c05e815b12e5040e01880e70ca2193c3298bad06620cac0538503021a238c14a804f0a7a1914232861b0ea21d4c3a18171008a))))) (q (q (q (ReplayFast.packedGroup 6 0xc740488075045e016428a8513018205c416282870a750306048807505aa030218acd250b9e3482186c5390a66016428a85070a060eba14fc655053e0c342a2854116950c3632a86531706150c5a640e981d204c216ac0c30a260b06328864f091e18a2074c60f05b9030e04880750a261944327832f063a030c29a8539046a03a421a82c505aa073c160814b19fe0c340d842c185aa030c29c853106560c74160828285ab024406185390a6a0b1403a831d065e08d429880590a2a0b541438d4e85ab0c5416a8091018614e429a82c501d201d418e832f046a194c327835b06fe17fc578437f8caa194c301859715d10d6e329864f15c2180c56e43158122030c29c8535058a03a421a8075063a0cbc11a85310a261944327835b05b633cc6a7814b04e606d4186c6ab0eba1af436282f7855618aa16ac091018614e429a82c500ea0c7419782350a62016428a8d4d050f0b6c1b1800681d3030c29c832f0a62016428a832b01d205be0f98023000d03a604880c30a7214d41628075063a0cbc11a853101d20d7c16d83151a9d03a604880750a720c741978535046a14c428986510c9e0ba417b8cf28187024403a850309ee0cbc18e80e90a6614dc227823301860dfc183828f044605bc1ef8d29029606fc16a82da82df0244074853701860a3c111853306fe0cbc18e8075046613dc28383f10a26143432a86530ca2140c1928adb15ba0a1c2e7854107360bb450581e102dd030e04880e90a6e13dc03a8503089e0cbc18e82330186070418640c380b2145427b8507012201d429b83f1018614cc1c6850302620ebe1cd8021000d030e29b85330caa194c3278b7b17022df40618d551a9a18142a08b13037e294a1c6cd1f07be35321a4c34917010a3e1478d54870b01ec03e87cc85b7194c16d429f8caa194c14f433f867e33fa1c1c6550ca22dec5bf8575152d0dfe68f8d4f088235021b8cce707be33ea184c38506fe3492074c5130ca2193c0748cff05ef0c2431542db85ee0be4508853f141103a628184f7089e024403a850d065e0c7411780e9058a052c13982db051e0cfc6e086ab0eba1af455f8370866319543288adb0aea2b7a16dc6530c9e2b9c2fe8ae4858b087421340e9812201d428184f7089e144c286852f02e20f5c19882db01d209cc16082c5067e08740da86ab0eba1af41b881a5012208746e443718a26143432a8651070e162c17681fd040e33542208ccc867f339c2208cee858b04c40488d1f19e60e0c0ac41318ca604c41b840e985b614bc197831d012201d4117814b058a0e0c16e833f01d10e0e10e8cf28663140c27b844f06560c741418259066214341558abf065e0c740488075045e052c289817107ae14bc28686550ca6194419581ef070e162c1c18a7916322c7458d8a2b0aea15046a5438381220e0c1c68357071f36c435e438d843a330c67b820703fd0e1e197832504210e161ee83df1a2d0e0e673827d19150a3e69284411a8904c6329828f14d204c21bfc3db1a710cfe32980c50c0a183c19f40e98ca6193c1bf80c501d229321bfc6050c1e2d521b8c28f16aa150452143198e961cda18bc57305a10bde32a865305ed0c2e6aa844b19310c1e18383191a510c1e18b830684eb2e2c56e85991705030e32a864f04ea2b5a048c0c30a6614dc29c830b01210d36329864f008a2e7429f8b5686932c4c3028b7c867f29a452d4331862e0c6668d844519150c5e220844b19210a3e32a828e862b17846a0430d8a2a0c32188cd310722378a185c515004e0c32048c64f0a261944314850709ee316c6278c5707e2310c0488c47091e178462540918c9e144c328862b0556195432983d90122314c2e780450bfa2e0a061c0590a2a0c2c0618029000d0c3602c80068187144c32786510c5618a423d80c306220aac15a860d19fe339c18a830d19d50c561ec8de301220e9c0bd87010e3a1b0c0ff820702f2330a188c30919f5030e32785130ca218ac15a860d018633fa186c48f0bc233ba061c52f0c9e144c328862b056a1834679853500b2145428686530186077c06285f304a2182c16e430b8c9e144c328862b187a0c2615a860c81931954329865101910c1e6a4844319390a3e52c8a6916a50316329864f008a0314147854316c10ba632a865305d10be62a08543159d0bde5748a0f0a8a2b32174cae5141a150457142df8ca619446e342dd8caa194c16e8c7f1616150458642dd8caa194c5178a310a7e289a16dc5350a5e0b5602c85150a0e140c6e5839a858b14dc29782c180b21454197832b1b9607ca14fca5514ae14fc51f428f8ca6193c0628a648297194c327814a850f19543298add15b614fc5624275970216645bd414b829609d43028603157109d63278653029606643038ae684b71d7439a41599bbe06d2098c53f14b5047e6a4813b1a2503265d38a5f0a8a2d6a061c0590a2a141c2818db907350246289850d0caa19442c4858b0776080c6de40639aa20f6469040598a26143432a86510c9e0cc428384fd09ee0cbc192831d00b201d406182330c5618a4098811f00c60ec41d680b102b2162410a80c901221944289864f0c52018c24780c3045335140edc5e11aa9018e098860d0c9e144c328862b05560cbc02c8075063a030c11980630caa194c0608d3919d6088c2998539040234c468b86bd07be) (q (ReplayFast.packedGroup 6 0x5241b583690a320f5c2b580c704020aac6e3862c818f1af4361825b15760e8c1df830502763442046c33706de0164063802f06d202340c641df8b1205aa0c6c0c7005e0dbc02c836b039a194c328864f0a0613dc140845305be11da063c08506de162467b860d066e14f4329832f063a031c1188d5102f6063417c8a5d0bb601740ef40c780b21954327856b018e17020c6c5890caa194c197831d046205ec574408582f202120a8c5fd08cd021629f80850a7a0cbc19581ef0a8a19541928589042606ec50240c780b21954327832f063a0fa42b5822f0b8502160a8853f008a092c26084610a8a0dbc29e858900b21954322832f06560c940178369010a05e40fa82130a860724502849d059212c43ef818d07fa02c6249841a810b031c1b78151066e00bc02c836900aa0cbc28380b1010a001a063c36f02a20cdc017805906d2031c299808d800e023428c41bb8376081c1048c06818f0dbc0a8802f00b20dac3298651018e17ca076c4fd064a0174110408d8a0e13dc2db808d07dd031e07686530ca2031c2f841518ca2092c23d864f0a7e011431485170ad617f40a842f186de0d2c2c941518a0e13dc1f5853f008a092c26084610caa19443228bb91a7a34a46aa8dbb06ee37545c283bb093a054439382f10ee6119a125c53f008a162428384fd0bfa092c69483731a260cd41e98dd488ef36cc316424b8a7e01142fe8d3d066e016429f8519008a17f430e836f049615ac6aa858b07ae0e9c38186610ca2193c23b862d05561b040ff458b8a7a016430d83690292162a23bc33700b2141c28184fd09ee0fbc014836b082a114c23b84948c3b16246a9461b80b20cbc19583690563008c158461986de16241b9834b1a1d177602c85dd04e9185e2c4850709fa0f4a307c6510c9e183a30ac1d30361184e14080f28c1f18a4315847b0556378a2a1c36f0ca6194406485430a7e298a2eec5df06d1162632786510ace18a4315858909fa13dc2ff856706761772303c62b0c5217fe15a8494899313241d142d585aa345a2fdcd4d06e634922f7c0590caa193c197831d046208bc1f385c08bd3016432a864f07c617022efc32f063a00a401782348bbb0164291851884eb167432a86530c9e09d22edc59d0ca6141c27b83ef0b8e2b722ebc59715d5175601781ec8b930f741ec8c428b8f088c10f8c3c871f0e3c0fe41078caa193c08345a384a206a22cec29b0caa194c3278ae90b2e2bc22cdc5670e19164e6988d1706e634122c8c59715a5041e2c7810714ed163e14d86550c9e2a642cc8a9c8b170b6c14d829e8b13148c19c85690381161e01381de8b0b149c28c45718ae22f940e98bd08ae307440eb8cf2876b15a41da456d8b7e0f922b1c05f000d15864f1811112b514ce01781cc8a4b0dbc2af451584ae095415582731b4d142e26986e88a033254649833289bb116c0e3832086330c645278dad07ba088c26e81fc89f714bc28c44f5867604a2279c53506d113c660e8c1b066513be6578cad066513a62f6862e89cf113c07a44df8a66137a272c6d108d9137e0f181c88993132438144dd874615dc2d142638726098a269cdad03fd132633081fc898b0f5c6e844bb843a06d225acda503f912a619a851f0a31129e15586c4894708740fe44a187b6373c1d14493838e116a246c28102f9122e19a8dd6890b08241e1857e88ef01746da44738716008c02a439987b60d5a137c2e704dd028619a80a0850f1654143424f866a093a0eec1dd073111be02c8dd882db117c0b6446d8c96186a0c4c64b0c31053e0c4814e829b06240a644678c8e18f222ec6470c7d062e3258616815f063405741018316040207ec18b01f903fe0c580fe88b7192431a44578dc61a72224c7290df1111e39486a2887b1c7434844398ec61c62214c75d0e5d109e3ad872c88471cac27744218e4a13ba20ec72309dd106e39084ee88331c7c27743138dbe0c4a206c6dd0625061e32a80590c9e17020b9c18702e505d60c38174815b06340564177830e05da025c18d009504ae016812a806f016401b40d588de0352131c33504c5102614d86ec8167065405941578322055a1a5c335069502c60ca80b0876b0ce41da4183831e060a0bfc18f02fd101e32a85dc880719542ed434f866a0d3a1fdc33b08310dae19b836a86d30cdc1b443f78676106a1f9c33b08390ece19c83b287730ce41dc410d832604321dbc339076d0f963278642878b194c30e40ed832603b21d7c7530d690e36319862e823b0c4c277811d0dc10abe18982af19061b5a1bfc6d706250d6e18986e30dc10b6615280590caa194c2ae81e905b1030627b850707e2355462b830901810d26060829b02950c363b786ce85ab34f42208d2c81830304329864f06910a1e18483d9188d083613982548383016428c41998a3a14620b8c5ef04a905be225835681d303a406240c382f207ba048c9b900f2200a02cc09100b2145406181c1000d030e04880590a2a0cbc19581710a6205ba060c6530c9e03046df81988183180c3078b148123030429c84f70a0e024403a853707e214cc28986510c9e0c34315862905aa0aac23d8309053e3534111831081830304061851302e214c40a98cf282e30b540488171058a030c28986510c9e0c24315862902a60aac23d8de319d505c6048807505aa0832060c53d065e) (ReplayFast.packedGroup 6 0x18c041865509fa163c54c85cf0ae608ec1e7851f0621046e294851d072a0e442c985cf1505018e2c4807f0106143c69a811b00c6183c2c480590432088c0bd8c53004e0722090c4150241046e2c48d530236162403f8d350a1e0164328864f0bc2350c0a986290c5633dc23d82ab005e0724071821907ae378a08dc5891aa6143c02c86530ca2193c314862b0bc2350c20a81530bea33dc128802f0395020e2c48d5100fe34e432a86530ca2141c27e832f064a14a42958d11079e0efc1688d550bfa2ddc5b8857504262a4a040c32f0656008c2ea407f81060b7c287807f0bd205ac0ed407f85be0a840b582750a1e016432a864f060a0b7c2c4815d00fe081c040852b19bd02062f082de80ff09d40b5822909ee140c13a850f089e08640b882df0b12016432a864f0b820f9c1eb824305da1104221843b086e316c0fe86bd0d861aec337843d04f201fc0408173008a15f41fc811a82e709d42c482ed05be193c2b983ff02360b441d484111559046e5dc816b0a1e1944327864505e61d143b984470e4e05cc255849d05ee046a121c64f0a1e016432a85c107ae0f9c2f7816b0ca22a841218573151a0ea431442438ca62a8c3278aa70caa2a8410c8589176e314c6a9860506ae29e437481b71b5e36b4501807f010207e4149854104860ffc17982bf0d0105c60b582750a1e016432a864f062a0a040b885c28503194428184f7089e0a3c55241718ca20c5416f82750a1e140c27b85ef089e2a94183840f050205c454f420f8b12083c6a543158b1214ac0dd43058b8608a217ccd53040e337a178cdb106a50b7e13a85290a56341c00d8cd485ab00c432a86510bae2b7a0f2c0450ae600c20b5c16b04ea07942f085290a560b26689801b19bd07962c486550ca60cbc1928d490a3a14ac6a0821319aa173c10381e482d7162413a816a858308544cd42b18aee15d459b42758a1e0b020efc589065e0c9410a80a5066208241118c26839b0cbc1928589042a0f7405a87e700f629aa062c2190c1d021604280c50276077a062c589010a343c0628a13003231ea062c6530ca2140c27e85f1061e10ca042c0850a7a162432a86510a0e140c27e80c5039a04ec1e7839504ea15dc2bc8b5a84eb19543288b450aea2d2212dcbf900162ef20e6c0c5040e05e466f85e119a903160c680850a7a0164283850309ee03141ca8335027614642b583eb0452173c02281cd03fa1af4214825b0a8e0c142fe8dba839b16241978325042a163a062c1cd0ca6021432885f3018a09d469441cd810a194c32885f3018a09d40c686550a0e13dc15882c9039a16541ec83eb1695073632a879f00b214640e68b4506960efc2b58d108593021432986510be603142c4832f064a173c2a082c9150e097c52542c984ea194c32885f30b120cbc1928573039a2a0412f8a3c839b162402c850709fa0f3c19a81cd0a310ac62c48653065e0c9410a8a8484eb162432a86530ca2141c28184fd09ee18242fe8b5516b22d7c227857302760f3c5a340c58b12193c1978325018a097c544418d9a7a1784696813b02f2341408fc01b19a102362bc81fc810b0ac4283808d09ee016408f833b0a3215ac1f58085031a10d41f986270922096430682751a4a33ec140830a84eb0dbc197831d04ea08c40db80c505920a7a158c507011a14f42c484fd07a60bc20c6c08d0a0e13dc02c811f067614642b583eb010a0dbc29e86550ca6140c1588b95170611546dd818d1a4a17ec16a418d8ca61954022832f063a09d40c682308563141c0468059023e0cec28c856b06de162427e831506e60ac42e783d30c310ac62c4850709fa0ac216ac5890a0e13f41ec82b18186344208fc08d010a0dbc2c486550ca61944283850309ee113c16e856b07d6047c5ca8b9b069a2df42cb8d511a7215cc158411f8a0e13dc1f5811f05a90b76328864f09fa13dc30342c98c1236ea158c4f7011a140c22780850b12016432a86530a0e13f415883cf0f422dc45b48519079615ac18a42b189ee0234281844f010a0dbc02c86550ca6141c19a85190ad60fac08f834d16fa2e542cb8228823f1624176811f1a360a862f08d28823f195432982a10451030e1e9834a811b031c0618229011a030c042836f00b2195432985070a0613dc2e785dd008a0fbc014836b0562047c2298d49031b0a043058b22823f0dbc042808d0186047c28384f70bba0fbc01482b100b20dac2e785e10caa194c28184fd09ee114c2468495031a32fa158c5cf0caa194c197831d04622ba410f85890caa194c197832502f2084c6618207155d06362418ba0823f030c69685e11a79031e02c8337181d030e0618d3d0816023419b808506de162402c86550ca6141c27e811f018e04ec1df818d079e0b445b885190b3207362b58d548187023404285890caa194c328850709fa0cbc19280c302f204ec1098cd1079e081c5498aaf0ae62aca061c08d010a0dbc29e832f0656031c0c682c905be0b74158836f00b20234063853d06d6030c0e686530ca2193c2f885f3082a094431640c3865e0cac06142dd80b20cac18e80c50c16182416e813106ce11340e4828285bf14f430d829e8593016432a864f07ae16741b4819f005200bc125c2c518ad063629e86550ca619445778ae905b615cc2ba861b07ae1322063c059066e194c328864f0432))) (q (ReplayFast.packedGroup 6 0x2d60188107065e0c741178037014a014421a8139067e0a3c143846e81030cbc1958325063a007c0f585011a3e112c6a74051806202040d281cf00a10206083808f0062016432a8653010202140628327041d02ae024855a81030cbc18e822f0caa193c01680230102031405580a5033e0d9c712813081570b6c1b082e8814b171c1254051820e0cbc18e822f011e0634018858900b21954329864f0a0e13f419581a5014a008c0f9855b00a208ac1b083cf033e011405a80ab043e2b42052c031034a041c197831d045e06342c48085006e02940f58c4f1a96347c0738a7509410296083832f063a08bc01b850709ee0fb401881a5065607cc09081490062195402c86530ab60dbc197831d045e00dc0c68589014a09cc0d980a70d5a348462183191a490296197831d045e00dc0c680c1043e02920a4c58919ee30f41b883828273023c2c483f30922183405541218a0e140c018865500b2194c0d2832f065607cc2ad839709ee04ec2274107811e00c40138029003a02140bc80c58062016432a8653065e0cac10781ed0ab902ce2c486fe814b00c432a864f029633fc694846f07ae067c6dd408f865e0c740528027016608c404780c88167029401480310caa01643298003000202cc0d285870ab60dbc0128027039e193c09080c50a0e13dc1f583c9020e33ec64c830b014e09f46aa41218a0e13dc0fe86bd1b4204841f58107036233ea090c64f00b2195406240a5806202cc0d2818d0b121954327850709fa0cbc19580a5005e052401181f300a208ac1e7819f020e315c16282a714d502ce01880590caa194c0598121014a30e40178149004602046618bcd0aba087466c81d513f9048601880590caa194c197832b004e00a400e808503da157466c40b38062016432a86530a0e140c197832b064a0c7405980270052009400e80851bb607b42ae839b0ae214045f289ff109a03ec14b8c79023f10c412740b38062016432a86530a0e13dc197831d014a00bc0168149004602040c180b30aba15c44ba87d513fa01dc0068bc0814b063401880590caa194c197832b064a0c7404280a5006e086411781b9027207f42ae85010d7a313c68f8d4f1b620f6c0b740a58a0e13dc1f6818d0b120cbc18e80870466315c18480a4823700c406340c98ad6061a062c56b0b8501fe59f811112d500c6018807f0a523414295811e808301045b840318a1e193c02c8655006217041eb8089818a170a041c1131325015e32a865104b90116197832b064a0c7402283c309120efc022c5891a1e0f046114031806201140ce8386808b14ac03f85890a0e13f422c858900fe015c69a8d390a3a34c42e7804501063062043c50709ee0cbc18e83ef0466041a041c58900fe34d41e385291a09015e28e85890a5214ac02b8cdb00c7006c68740578a5614a402b8cdd0036344202bc0630b9e015a031c52b0a52336400d8d0a80af0cbc195852b0a0e01fc27e85890a520f3c1c38325063a05cc022c5890caa06ec54840418ca619445bb8575152500c603180c90062020c2e7816b077e14742948d0a8063020c02280310192018c2e781530236194c328804100ae2d9c5bb835916d6180c28e8d4e80af01fc2c4850709fa0d0c1e74041808a00c404180c90b32054c08d807f0caa194c328850709ee021c0208b8914c62bbc5af83ef0bbe022402b82fd10310106022807f0b12194428384fd008211645a440418106018c06485cf008a00c42cc85d102a6046c1a8807f08c2010422487570a5201fc2c486510a0e13f41e78a51052611b2020c5890ca2141c27e84f706fa0e0419e83cf16ce2b5452883ef0112010440840c98a0e01fc3288655008a054c5c28653174e00c4031858909fa14a428e83cf16e60c043018b970242366c1df80c91a1501160b5850700fe13f42c48529079e054c0318083008a15d42b982d102f716642644045808a141c03f84fd0b1214a41e780630a561954329832f064a05ec2bc83010bfa084c557417b808a19543298b710bfa0b220b5c07f1a7a0486041806300fe147469885cf008a143c32a86530ca2193c314862b0bc2182c30485fd1a5a2c8c0908b9482a714a4041807f0b121954328850709fa0f3c0a982d102d6165c5b9415382a6018c197832b064a0c740b9c3bf078612220b5c08300c6141c03f84fd0b120f3c0b580450a5619543298b7102e617f466f41738a0e01fc27e8589079e195419783250426081c54841718da210720a9c08305360f5c08d852b00fe016432a865119a2054c01882d50b2e177c52f836902e2006c682417180fe147c1c58d3103ae2f720a9c52900c6020c03f85890a0e13f41e7815302d7165c18b4153808a01fc28384fd0b120f3c03186550ca605ac2bc815316e105ae2958589065e0c9410980450caa194c557815380fe17f469e411b80c614ac2c4807f0106143c32a86510c9e141c281832f064a084c314862b08f60aac0a9829b02ba081c0fd86c31576046c1ec83a5077e14a4681415d99a20f6466641538a560c941978589042601fc28384f707d6018c04186550ca213f40a98a9b170a173c2bb8b67079e147c10741538a560c941978589042601fc28384f707d6018c04184fd02a615e411d83cf0686147c14f820e82a7193c328850f0c560aac314847b0a560c941978589042601fc28384f707d6) (q (ReplayFast.packedGroup 6 0xa0c0db81c3038a038c2f08060811306440c980cc80c30ca406b831b0506349c1ed8d3b1a4e110c0458195031e06440c9808f01122fb401e80fb0f9a32040af8cbd019601841288132811706540c7819311961ebc03c8840811306540c9802100a5021e29c8368810b15bc1db408388d60f12040c56b0a5e0662031c4e309d613b417384dc80b3026c04b84d701de0bfc02e817e80af0f341da40518b02169c20140458546100c2a6856b0331010629785d90b8900c6018812e806f0ccc018c0370ade0ce401881c0806f185c020806300a20cdc01b818d0062162427e84f7065e0cac192831d000e020c02e821501020f0c0968045035a0d3c02c849509e2120c02b405980a200dc02c850306561134095842d0116043407a40818062014419b8059006e001c041805d0a3203a419783250b12085407680630c2e0204020818d0caa021c0958da90116189c0908c0119760824042408780a200dc19b800701060174074832f064a162410a80630c2e02040c6865509fa13dc195831d092a015c6d58085041202cc2f084f0810b046c548408380a200c4063832f063a08cc031818d0b120c943538215010e0f0c53a82a704462fca020c0830c2e0102041c08500c606341e18bfc8083018c04084f7063a0224062817f0b12195432984fd065e0c9410a822101060102062c08500c606342c4850709fa13dc1978325063a01741e98bfd042a060c3538c3107860312042c0630b1219543298651065e0c9404280e7024e2e9c2bb82151565049e03180e7010a162432a8653065e0c942b98579042a2aba08dc59702f5039e0bc808500c6162432a86530a0e13f4197832507a6085c0204085810a0222064c8f701b220a205ac95713be0444599408580a2035c04280b501ce020c02e86a7006203240638087865e0c942c4821500c6141c27b831d07de08cc08d8bf318ae0824043411b8b12141c27e83d300c606340e681de81930cbc1928589042a141c27e83d300c601440c684f7063a0f0c5f9811b07de08cc0ef80c9054d020e19783250b12085428384fd07a6018c0c680310ca2193c27b80830c5a12540988121008a049c1a741218caa1944090813905622cd209cc6550ca215842ba89e102222562090ca7d123604444c94083865e0c942c482150a0e13f41e9806300a20cdc01880590a0613dc15585190c4e015c090845307ee020c098c5fd197d020e19783250b12085428384fd07a604c40938082826316240bc81ba824f162428384fd07a6018c028818d00620f0c02281ad085a096a041c0831235048619783250b120854031850709fa0f4c02b8051006e063402c80e307e60f5c0908483025a30041048dbc824317f46a4410791ce265408a898e81d3046c02840e7806213f427b83250112039c093815714261252064c29b14ea0322073c0310ca2193c27e83250c5a049418781568193195414d8590818b08244c987e7018701e403b84c8816b035c27b831d02fe02d40c140a5829e012c1b686988113014419b8037000d021628384fd0b12018c1e9808080c716246a985e11a8605e466d813b00c502060f282d080af19543288057151e2aac2b98aa880af080c32a86511746015a028c0c30112063428384f707da0324040808503560cbc18e822f0062162432a8651014a11bc56d8adf1a4215d40284085831a17241848c56810302240d5832f063a08bc28384f707da00c4042818d0b12352c1c880e706620202061c0890c1a02d602e8037000e13d428b82dc8113063402c86550c9e141c27b80b507ae0fac2b58088816b00c404280b519e6031407480c3020d02066a685891a960cbc18e8c4f0466088c04041078b1200c40428d4b031a141c27e832f064a0f3c68583bf042a2a2a061c0e9018a162401880851a961954328850709fa0cbc19280c304262a6c54c857307a62a2a074c031010a347c0c686550c9e0e441ed819f045a313a061c0310b120cbc19280c3042a0ada061c0310b12141c28184fd0736030a062c031010a05e410740b5816a05e4018865500b2194c2ad855d065e0cac66181ed0726006c67140b581920a9401881e9031a02d4062815d07b200345ec40c5806207a415280c4816b00c40f482a5016a03165f5800d19b902d60c6803103d20a942c480b519b600345f340b580620b6419e82a503d202d437480c517b2003466640c58062195402c86530ab603061b78352816b19443278dad149e0e8c1d383c3077a11ec05a82ab0c5902d610081ff046e10241038e2a8157112c13e80a6811f261c52980790fb900de19783250b12085401b40818caa194456f8051899215cc56d40378062162428384f7011e041c028802f010a0fb404081a5054a06e46278d4b006e0c246a68223066102060188051005e02140158107011e016432a86530a0613dc107855d037a06e422a80370a0e13dc1f680b506920302028c107011e00c402c86550ca6193c197832b063a08bc0288435010202ac2ae820f010a00b414180b5029603a4052835d033d02d62c482f8815700c402c86550ca60cbc19581ed015607ba040c051086a041c197831d045e023c01886550c9e0cac0d28081005a008c0f982830456067c052814b0165020601881a500a2041c197831d045e023c2c4850709ee0cac04283ed006e029404081f3016a348462183090661) (ReplayFast.packedGroup 6 0x11e401e825f1475035e3ce819311620654404818f138e0644179816502c20bbc175809f01fe2b0458181fb006600f40778a3a816302c41ff8245023a0c4c0a08145009a1004025815f01f902c6122816902ce058c189804d0802076a03fc10d009e1e740c988b103220654404818f138e054406b8291051a28ec57b81c503762cec04f83ff099a064c4588191128e063c4e381850bce179459c807f094a117c058410d809e1e740c789c703221424196864d0c8e192459d809f00fe187c20182a30b52066206bc04f0386054406b8193116206444a381951012063c4e3818506260c8420081c7027a28ec01e816d021a2ce209ec04f0386054406b81951012071409e83ff1675070e3ce818f138e0644179805082a306440278947031e271c16182cb15ee179403f413d832622c40c88947031e271c0c28313064210040e3810d1672129422f80bd023a058c07e410d8bc601fc255845a81af06544048241048a28ec0e28b3a809f06540c781850396035c08882bd0f9e013c27584e308be118c23289eb13ae27bc086813d03860d6c1208245131205444f641c3831e0a342f389b4827b063c3b585e303e104360c7879303220b9c028c1bb013d013e0c780d7022206543e78793057a072c0c88051131200f41208291021a027c0e189ed07fe06ec4f78541009e02bc2728674809f0a44120803d031e0644191832d00d204f40838101042e1a1c0cb84b7009d070e0ca818f0f9e0614284832d080616b405a89e70132269c1fa826d05c62ebc0e1410d83960a440ca818f02221f3c120803d057a0614284832d0c8e0b9c086835b062604f43ba804d015e13841ff845d13da16542014051831e035c08881cb00a20a5414689ef136a063c08887930376179431641bb8a0a13e4194831b01cf06ec1e2405181ae04440c787930322014417182e105ce269c4dd809f036e039c0e685b50c5d0736196831b0461039e27c831b0c3e07ec11483e4816b142419685af0805014606b8111032a063c3e781910a120cb405a823d0472091408389a713da014420185af0c6102d606b8111031e02d44da81cb032a1f3c0c280e7057a12b4259835b0ed607342f6820f13d502d60c280d70222039c15e84ad0966072c05d80b50201083e05e80350201073606b82bd0222063c0e681f188b627c20a8c509065a155c151410f807e0ff4084c101027a02ba073c18f0c9a192c4f681c513dd02d60c780d7022206543e7879303961424196803f13ae02d4326804513d902d606b818f0222072c0ca87cf007e275c01980bb0f260af428281850322142427f835b06261c540878109016a039c4f58341073a0f3c2a8854f027315bc28c40e78a1213fc252828481af072c1948195031e06140c8832d032623e43de82e503e225ac06b85e50bc624cc067896305720a3405f845f1762043448781c512ce091425684b31c0604041308033007e065c0738952821b00f412081390201035e191819103e225ac0c788f905ca072c284832d12d20a54232820f0546259c0a8861f01ae0aec15c891d126609a410b40d7832206543de83ff048a119414a864b030a0d6c1bf83130eb20c7c186804d08da038c29f854112a6035c0c881950f7a063c47c85050a12132c263816712ba2594056835900660e6a06bc4f906360f942ca8191121e06543de8245031e23e43c483290c0224e4114892b021a01dc11380d703560a0a114c329065a16ec0db870d03dd05460c881950f7a0cb428481cb12d20a54232820f0546259c122864b031e23e41728185013e1334156835b0eea0542107c19112d2192c191818f11f20b940ca87bd0f120614284832d0a7a020428e846d08061d644b3824506b60aec15c891d126607ec318851304be15720fdc4f9063606ea0f8c6330c5a18cc27c831b07ca07a62b5862e831706140c541e5832a063c3e28245139107860c781911396044c4a541df831e06440c98823022620da0c5c7270eae062a0edc04b027a03f20e6c111095627c20e5c18f0322064c421811110550626325829508ca05c40c441c58a120cb42aa82a2838702b41b6840c838332a40decbff078632d20ddc08107c906e61e683b6835b159c31c862e834b12bc1e941a18b561014203403785ea06a401b82cc81530cd4054418d805202520c3c5310712147c2af41838a0a13e40c7819309cd05fe13482cc82f706540c7832d0636026404a8027046105e607980f7005a113a0bbc5e1185105ce2f08c5882df009404a416b8882110c64d415d8a1213fc25485190a360f520abc195031e1aa20a9cbdf06f234fa0a7c1950326014a0a5c36f00a905260c7819303e104ee194832d03ea00840f74139896612b2098c2cb08b504be0ca8193039e00f402d8bba81370dec1b98bd681330264000809a825b1f3406c87ae8257146c27d4127834e09fc0d04121848a0ffc07c40ff852a119407f84750159043603b82ef02ed03be14c8249036e07ca071c2950315021e29c802f010e038c234839c81d30c0c0744031899e00c2043c02f010d03b601780e281d313642b640e78ab207d2063c4d109aa0fca018c469006103161ee83a6806f0a6412682cf006d02ce6428bc7012306540c980210121025e0c781930c2502460f08052811f06440c98dea80c30654409818f0f9a01f43fd808b01b2024406b83290636)))) (q (q (ReplayFast.packedGroup 6 0x23b45d9818503f6240417384c100a223ac2f285ed11fa23d423285fd04dd014615c828d055d012e0c88195031e1ec40198137008a23fc073804b0b7616e4474809911e6013e03d8c32809715ac0c8818f0f02064c40e807f02b623ac47a80cf017e317a022c63303d100ce02580e7009616540288191009e00cc08b8195031e04543d8804511f60ffc3268781030a018c04f80ad02421d24393849d093223fc47a861f02b502b60278033022e045402580510322063c02288fb0a7a027c0c8818f0f02064c40e850506520f142b588fd052a14fc2a088ef11ca02b4071849d093223fc0ad88f481c7018c0c88195031e1ec41ff82450c9a064c40e8185083a1084259836d0202004405740ad8322063c3c0850506521424196813e813f06440ca818f0f620ffc1228193103a1414194852f0a6a14dc2dd85b9078a23a404c88f311fa01ec62c8c41189a30ec29f8541015600d407f404b89f20c6c1f2804b0a2618c2031c191031e1e040c9881d08ca06ec47e404b80a206440278033022e06540c781150f62011447d83ff048a19343c08193103a061402588ff093a0afc22d87690e4e117c23288f511fa179c0dd88eb013e0a34031404b80a206440278033022e06540c781150f62011447d83ff048a19343c08193103a061402585e50bda17ac47e88f50a320a5423284990c3e1c9c04f82e7055a0c4a025c4ff064601440c8804f0066045c0ca818f022a1ec402288fb048a19340c9881d030a1424196831b11d60ae414680fd013e18c4173856f06260d6c026877508ba1664474823300ea012c1e9821511e201b40834051809e06440c784f90636130404f83e50322013c0198115022e063c25f88f30982027c3c085b900a20afc15c88ff11d601fe2f58c0e80a300cc0278117022a063c0c884c1013e12fc47985bf11d20b8c2dc85b30b2a064c40e8781097a23dc0dd88fd052a06543d8804511f60ffc12281850d0214fc477835902790116019818f009e045c08a81910f0202b2019c195031e1424196807f0f1a1f1401983ff07fa272402289bc8067063c03f804f03be0644476805103c2119408e849f030a00cc04f84c10e4e1d5c2fe80e2806713e418d83e5023a013c0ef805103c211940c7819100fe23b424f8185021a1c9c3ab82950a120cb401982a30a7a11b2019c18f00fe05044e08595023a013c0ef805103c211940c888ed093e0614086842303ce0b5c20c86570e4e1d2414a81950f8a1e3428283290a120cb44e481e501de03e408781090a8226f4019897d03ea0e741cd852d06a214d41f0807b133e16d428c41418b2a047402781df00a20784232818f032201fc476849f030a043421181e705ae1c9c3a48295032a1f143c685050652142419680d70b6616e44e481e501de03e40878541137a25f4084813f806607d421f839c8213079c16b8108821b013c02881e1031e01fc3c684bd090212fc4e289c101ae272408680fd0b6616e409e818f06b20f8c4de853f1a5d04f628284f9089e18bc098c15b07ed043627c831b07ca03be03f818f0f1a020206bc509065a16b42014051823a063c03f878d009e064408680ef01ae1304028411d831e01fc3c681910a120cb432686471392027c0fd82a281df063c03f81910f1a013c0ef85050652117c23189c3137a06ec04f811d078a03bc0f2818f139204340ca87c5065a0c6c29e855912fa00f414880af0cea01341d7874903b203e40d585950b3208c44cf411d831e06543e2819111da142427f806b04ce26fa077c509065a03ba086c18f032a1f14284832d07fe0ff44e489bd01df154c15140d7809e063c0c8807f11da127c0c2872708461da40f3804f031e064403f88ed093e077c0c781950f8a06444768131139a178c2f289c3135e0a34107407f809e077c0ca818f030a06440c9811309861edc03f809f0c8e035c4a483ff021a18c42b780ef03c2178c2f289431262033c24c845f017e106c6398e2d09061092077c4ff00fe18c42b7850f0a2606540c8804f02261edc06b894907fe063c04f86470986077c284829508ca04f409f853f127a04740c8804f0226035c4a4818f00fe027c2fe80ee827f0614697846d08fe05c209ec611032a06443db894907fe061428484ff0a7a156c23687570e4e047624d8499127e37144a1410d80fe18b2073c56b0c61035e0c8804f02261e14056c509065a02c203fc191009e044c3c28509065a01fc058894880ff064402781130f0a141427c8329063601fc07e80ad01ce0782056c1950322044c3db892100ee0ffc122864d0986077c0c2846501ae108c16b80350159035e0c887850a0a06540c78509093a126423e894d1286020430f80d70a6a16e404c8c4d189214fc2158395127903f627c831b07c901fe02784f9063601fc1f240ef809e077c2328295032a064408987b707fe1934261818a80ff06540c881130f6e1e1426181df0b2a16d42dd85bf128201e406b807f0376078203fc46500fd035e0c88785093a12644a6815b128501fe0ca81910f6e0ffc122864d0a0a061428487270832108c3a4865705ae03e41f080ad0a7a14fc1a88033073624f2027c04f0f3a1424196807f167602c62018081054501fe0c9804f116201fc59e8465052a04340c88947032a20240c789c7030a0c8c196824507fe035c05882c3058e04fc0a18af714fe) (q (ReplayFast.packedGroup 6 0x2c61640c58b36085203ac15b06460cb42c28214809705bc27c85090b2a01d41f7832d063608c4101818f032600b404080f304e6031412b82ab02e2012c15a822302e6051c0da417399d233b42418ca282e313e427f85fe818b09cc111820303fa1af43618da1157609446e0803319d211ec062416f8636056c0b6c3290506379a0b4c18f03260d7c1b180f482cf06540c9887d0fee00f4505404b832a063c13d804a82cb0f641ee8c4082c7159c071416187ae055a0adc323065a08420a8c329065a14bc0f7814e829b06540c7816e8293075c0ea8cc0828b006c5e5414389f21424298852f07e105060b98c48827f2f3c04f8be8827b0ce42c241378636013c0918c3b189a07545df4123832a063c091412b825604da08ec339023904e61f38230826f006400a8bf482570cb4191808f0421026e04d8be306ea3472091c12302561fcc03e87c6825706540c78180804f13e40ca818f0a12009c0498095045a0faa090c12118aa30ec10f83d9099104861ed80510992087467c411d803a158a08dc6230be5045e0df825481070f14041847107f5045600f80f2821f0ce413b40eb81d6001a086c21f03610426134852b0345041e12c8d9f04ad04062e5819f0a5e0a8a07fc4b9044100de1348255006e095a018c3fb0a5203841a7803107ed02fe19c8138812f005405f402b8056025a07ec1930322033463340ef9b6236841a980ef036103e60d381a9039e080c0a381b081df073c29240e38c72038c0d640ed84e603da073c1cf02fd038e31482fb07c9035e00a8d7281970f6c6e840c7817e35c205ac015016902fe00980111b0d02ee2f08d7c816b00646ac40b1839e014a056c44306a902960c981910195028e06383ec813f087c28a40378a5600da046c569037101062b28040810b08240fe4081805a052203fc53901d9018e296834a809f091c1174033835a00ca025c195031e279c40a807715b101162b2812a8067012c019818f032204dc65a81950646142427f832d17fe0854104804507a607043f34045831e064409b803300960cb41918215196a2ffc10481950fca1fbc3d982bd093e011426181930f560e7c2b784870e36115c0a680bb017a1f8c27487ea809700cc0c78191026e011465a81950326012c0de8ca900c6000402f804f17fe30cc5e48209078e01dc03c8055194a07f41b780a30d7a0bc4653406387760212027c05f17fe0274619404b831e064409b8033196a01fc28484ff00960f4c191832d042a063c0c8813700662ffc031804f00ca245a031cbff0322019448e404f808a130c172839f031e064409b8033196a013c61981750d4210e403181af00be06540c782190132024c1f380271972087c6514063893a121a027c033031e064409b8045196a01dc0fe86bb04f215fc2b7838c809700cc0c78191026e0c8c1968bff042a019448d40458066063c0c88137008a012c0278063067203f430f8cb5010201fc2828329078a0ce40ca818f06460cb4046870d0a6e16ec2dc8ca3013230cc10a821d131902366588329031e0c8c1968c9f042626642a0897503de14dc245801b1949018e0c78191026e00cc65a807f0382018a03fc20917fd018e0c783230a1213fc19683d3042a264a028c3dd04461322027c1e901fa012e022804b0066063c0c8813701ce18c43168cb90ade013c4e7859900c6267a027c18f032204dc0198cb5008a039c65c85cf19620c8c318856f0c5a012c0ca832d06360af4027849f00a21f4c03f823300ea029403482c080ff063c191832d135a088c10f81f71866328c4cd802709be084a028c49f196a32e42e785d30ba22ecc0c7818503260b9c260859900c620c4028899d0bca26ac2fe818880c732e42cb8ca9032a063c03f87cb17fe0704031407f865a0c6c1188cb51972173c658850f0a26173427c850907d601fc1c481870ab606dc2f2825280ff32a465a8195031e142427f8ca5079e0efc3e48bff00c701a408d404f996a32e46548633031e27cc2cb83a70df609e42428bfe808b012c0c78191026e00cc65a804f00c618ec0228219016a27a42df8cb9015a18cc2d2862f0e761cf42b78abb0cc232a404683a2808b018c027818f008a268c06b89a8808b018c027804b0066063c0c881370326027c2b58045016221143ca89e913ea16e403f40b1831e142419682a30b5a1e44040409f831e0c8c284832d0806027c4e440ad996a32e40c781950a120cb420187d10c76167c39982790af601ac5ff4063809e00cc0c78191026e18c4316856f0c66018a04fc1f7042a265a031cca9196a07041d18cc90df5013e0258033031e064409b850909fe0cb404f804f01ce18c4201856f00c627b2027c3d7032a063c284832d009e100c15180b5013230cc0ca818f015a01ec3bb8080815b1e2c040404f87ae06540c787d113ea187c05689a90132013a056c18f13ea06543e8879513da064c422863b196a064410c80ad197216ec03fc07f02b626dc06780bb18bd02b61eb85a10e6609e42bd83bb00d60e841d98d6e813f00cc0c78191026e142427f832d0c66011420189ed0c5e15bc031cca907420f4c4f0404b831e0644284832d0f02012c05888fa8097063c0c88137006632d428484ff009623fc2b988f10c5e15bc1e9404b831e064409b8033196a012c65c85cf196206543d883ff048a1e040c9881d11f2) (ReplayFast.packedGroup 6 0x3452001c00f0006056c28284f9005600bc030400f801e13e40c7819109fe009c24a805d02a9009e001815b005e003c001815b09f20c8c1968027000a08540148162805f0c8c19683370a720312007c15b0006141427c83230a120cb4015800f066e00bc229807f07de00a410a402f8006003c29c802f066e056c191832d063601440e4810d04650146001800f0a7200bc19b815b012213e4284819d03c6001c02c805107ee0fbc2158086801f000c015815b011e065c00780b300163172007c15b011e000c015809b0a0a13e422a850907da0244045800f17da17845ef400f813e023c0058c2d001e31d204fc4430896351a045cbd71882349c6378d1901f61114045409b8a0a000c01584f900c3115403083f280eb13e428483ed032a063c196831b0466027c4f2881300ee2b5a02cc33b0006056c0cd805880c30cec001815b0a5605fc134805984ae045c31385188083036c04d8d00805314dc058400f801e0182011cd2f0a0a13e4284835106f20fb41cd81228007056c04780230182008c00180010082064c0ca802900a6060c02a836f039e01646478ced0156351a02cc02902b6000c0c98001032a014c0f58041011e008c0cd818304ae0aac02a836f0406016403a8c5d00222fea03ac443041a01d202ccc870a1602b2014c15b0006023c0148329065a05fc0f9852f00a101060ad808f008231cc0088c16808301040ad808f005214bc194850d0006008c191832d063605b4139805918d2004460440598652023c000818f0636064c14180f500b203060608c6e80b310d428281950a12064c03a81a700a609441cd803308f6105405480db014e0d5437486ef149e37841d381b507ae086402c813681b7026c684837917a501d61948195065a064c0e781f30296029a014c0030046080c0008029031e064c06d80f500ea10d46748cf919ca0e64111838e81b706540c784f90a120fac196831b046202640008029013e039c06d821d044633e206dc001032a063c0c981fd10fa1fdc4d186bd1b620d4c1ab836f007e036c02a8bc681cf0cb418d82310322064c691822318de249c05c887c813f024c68a81651a45024e1ed83df1a6d01d60c7819301e609cc25180639b4612ea014c195031e13e428483eb065a0c6c1188099005230ea020c15b1bce056c001805100820ca418d80030002064c0c780f5050500a60148c5480a30014191832d0219010621a82730082143c00180010046056c10184f9032a0c8c284832d06360fac1188059042a160c2c08093013e039c00180010046056c10181950326029c03a836f0556015403182570336157c04d8051187d027e27c850907d633a40908cf8812713e428483eb1a2a048469140758366134c356405183661ab46d684a2809f315404f8c3a8083056c00180050e19000e011850509f206540c7819300a201040018025023205342db85bd01ea013c227400380060c6c191832d0652056c0478c69004633940208203190e33f42258075055607fc35e8db100160d5c0b08bce80eb0c6c083400380460104028815b000615ac0478c6f032a063c005801917ae340400e8157066a024c2de80748183004460940038182010400e800300a2056c194832d0ad601d429780dd83e605fa060c04100a2056c1018195031e024c04a82190b7a16c41eb85b7018200cc15580750a220cec0fc80f90d7a066c6d880ef029e0d5c1a9816b02a5030627c84ff0182013c24a40c1831e06440998171009f0cec03a404d831e064c6d88da106ae06d421a80ec808301346228ce9043a080c0fe804d188a33a410e80231a2a13e428483ed0636013c0288323065a1af46d88da1097606c40e780c117b607546978041042903060ca818f0326016c029836f003e0d5464680dd01be20c2026c15b00460c6c02784f90a120fb4026815b011e02be616801117e101361018195031e064402683db19ca128c10e86c3157602bc3e187b501820e9423d8113026a329a060c071182502be10e83db031e06440c981dd00f223a405c808f18dd0136101812f02de03046de84c90746030c15e82e3043a086c37e8ce51b6201940c7819303ba0d4c5da8195031e06140c9836f007e0ff45e780af00b601340cd8313051a26ca060c16f0326063c0ee820300d6302460984a3043a1af46d88da1018105be0c78191124e01dc479412f840606540c781910fee1f2c3dc821d025e01c4604412f831e06446de82ab022204cc65140d9803e0152028c4f90a12008c1f5817b065a0c6c1188203032a064406c80510242348c67c8c55184a0f6c10e812e82430144196831b046206540c88165024230ec5f8821f025f249c03587f682430cb418d8231032a06440c9822303fa249c43e87f70d7a01ac6d88da11812304c060c1b1018204ba06cc4f90a120fac68a8ce91a6e31141ef82250f320362028c1211882014469140d9832a063c0c98d1519d231141ef822510fa1fdc4d184b5006a03645ed8dcb1919008e191832d042a056c0118337011e166c29a8c7d002230920b6cde702b5043610a80b18aca1612025c195031e0fa40c6402382b6012c0478023016206540c7832d063616541188099064608540b68337031e064c07a83650b3502c6101804b02b6023c0118c3b005330b410f81fd0d7a36840ca8193001604340588bbe8047008c0148147977e))) (q (ReplayFast.packedGroup 6 0x8c19c800f0066063c0c980f304e60944052856f000e0ecc01f804f00b2050c0cc405980660aac02c8057028d01661968323042215bc1d98523017e06842c64057865a0c8c108832903da065402b8cf5179e33046788c09040e052404e87d480af016402284db0365013e1948323065a013c0f98126809f050c24b403f801e15bc00383b3031e064c07a83390a0a13e40ca850900c2014c1ac8417089e37bc1ca4007801e063c0c980f500560ce428284f906520654284832d00ae001c030805303de00fc227839506820fda01fc1950a1213fc0c9816908e6166c1ea4007801e064c0c780f5000e015c1d5850509f2013c1b7803f09e6113c6f7804080b32eec0098bca807f0ca4015832d001e064c0c780f5006603cc003825100ae07cc027836f075615bc139802306720aac02c808106d214340d3832d063608bc02e8c3b007e312202ec329065a07cc09f80ab032a063c022805d043a1f5c03c897680bb06540c781670fb601dc4c140598a0a13e4227853b00820fdc1a3851880af15bc19c850509f20574298852f089e0fdc27c850909fe038c21583d4809f001c1d5800f00660c6c2b7818f032603cc12880f5065a008c015822f0672141427c805702ba14c4297844f009e0fdc06a812280af15bc019850506520f1402b80590c7208fa02cc50909fe0cb41ea81010a5218842f940578a0a13e428484ff06360f94071805907aa0e6c0b4848a800f0ce4003404583a2075466b4023832a063c196831b004a017c08c809507ce00ac118400f832a063c196831b0056003c011802500be046409c80948047003c247802b031e064c011843501ea00b40228ced19fa110467240458326063c011843501ea007c00080f704e600ac0228193031e10d407a801f005a015c5f680091851015e2208c1300122f5a022c32d063608bc6248bdf043a12ec3568dad00ae01141004057831e0644253813280a3027410287e0808b0ca40ca818f03220c8c196831b189213c4277821d013a1ed408887c2807f17840318c588047141427c818f0326008c139817880470cb418d802b045e008c0a0800f06460cb410a8569042200ac28284f90652063c0c9803f008a03d4227813d02d214c403080dc808b000400f8057025630340048bd2807f064c28284f9031e05e4007833900560f5c1d880071b9600b40788051007e08740ac403f832a026a011c1930a0a13e40c78179065a0c6c015822f001e0ce40ca8191004630ec604803f07520ec40038dcb01e22f3c04e87bb0fda01cc407403f867200ac0ca818f004e0eb40038dcb01e22f3c02e809d070a204a011c0230326141427c818f02f20cb418d802b045e003c19c803f000e0eb41d880450bc23122022c07f004f06540c78191004e0a2c0228a6b00d22492022c07700f6277201fc32d063600ac117802d003e03c401ec195008a31045f88bbf00ba00f43f681f7040a08244038c3700de314201ec193010a21c401f803d014d02160c881f7040a08240348c3718a22514037c5270b4501760ca819112521fec0348a6e808b06540c78191043a24a44d287fb14de01e403481591825008e0c9850509f2063c0bc832d063600ac117800f032a33f462c8c29043a008c00f80f101162fb2011c21d0672064400383ad0762009c25a806f1249003e01584f9031e064427f8003001e12540aa817d00ba09cc022802280ff178460d4045808a014667685e119f90116196831b045e050423d84bb0d622aec1d283a707ae009c014c1771835008e69585e11a75003e015818f032602040118d1519d2003c01280f501e610d41398051182e00245ed400f831e00ac04080231a2a33a419d80030a120cb418d8193014608bc622821d005210d403f80f304e612ec0ac86b10d5a024c3478dad06aa0dbc0308c45001e01146998085182d01fe001833b0102008c28480a3065a0c6c015822f19d2311410e8029082a10d468a847b032a06440c9801f01122f6c60b807f013a1eb43da80bd0ff100a66228d15032a063c284819301ea007c5ed800f182e027401487f7034a011404940238102008c609818f0102008c0c98087004a03d420a8089002231ba011c09f031e064c043802501e609cc07a8415086a020419d802b08f606540288023098a0262011c50909fe0cb418d8219046206d435886ad0d1e2aec6d68355074a0dbc0508023008202141e080451a19027e0158c09031e064c043802501ea1054015801101f9021e040818f000600ac23d8509065a0c6c0c980a3045e027c0438ce5019610d407a801f179e02ae0048c08810f020423d821d0156021c37e87031b42198425d8c050d8902ae23d83db074e013437e409f813e30fc5f88011185a023c00d8c36813f01f4057406380c61b1204dcc1317ae0874045c09d0ff5021e1d28027182501fe0658c7280db01b45e1407d8322064c21680cc80db00245fa4061832a064c06c40598a120cb4203832903e60c6c11a8123187631545df8c4d041607545238597149901460ca819300a601540e7836f014d00be0058011177500a60ca818f004e02741454027832a063c0138029005e01cc3e0807d0fc100be0ca818f03221ed403e87b08053063c0c8806d00f201ac4734027804e01ac0b74027832a06443f480730f71008e1948323065a0c6c5dd8c1306ea1222007cbdb0046) (q (ReplayFast.packedGroup 6 0x17846cc400988620022005c0b7002e006406340078c4a001a004c5290bee17e419a811f01a2095c12a80d305520b4c07f8125020a03ac023810a800710ac0014007882a17e2000c001006d000e01880018002009c001800b0022004c0048c63000e2f2a005c003004e300c00b800d17ea2eec003c43104c5000e001808f005e01b2001c027032a064c1c981eb00b5000601380010a0a13e40ca8193000e000c00580110012023c5e1847308aa00440048bc30326009c0ca847318de008c007801d0896320200ec01100122f0c048800106520c6c1418195032224dc0328802801f008c0ca818f0322064c06f80c900ca04b2005c007001e304c0c98027032a11cc5dd800b0041003e0038197004a001c0058bbb012230241a880230002141427c832903220c6c0c9828318521154225827d126e02e44514003800e009c0ca8193000602a400f800f00222eec239842b0039003e00f8029001e009c054842b0326009c0ca84730046000428284f908a200ac0198027086202a2014c027032a064c5fa8bbb00fa11cc00e401f831e064c00f8035007220e200ec31b06520c8c19684f10046000428284f908a2304c221801c8007001c0cb8029000600940168027004606540c9800b177611cc60984430856306a016c435004e008c0ca8193005a002c5dd84731826110c1fd8c1a805b009c011832906460cb418d8bf500fa13c42228c288007009c0088009005a0d04001403398de110c63a4003886a065c0138023032a064c04783fb1786000c239844318dd00b60ca818f032200b43d8806711e100b60ca818f00e201943e44029800e009c000850509f206540c9802d00220024015808f00522f0a016c007003a009c000850509f206540c9802100162eec014c47308a900860cb8024803b065c0c78191032623dc42080b90049001e01380230002141427c8329032a063c191832d0636064c0198013002e003460f8bf5177601f4239802909e21144003836f088602b437286eb084e1ce400e87cd01ca2104144802d039e074c0298021181100b62a4854b07fe09142328478803b064c01381950066004c0068bbb08e6001c18d832906460cb400b8bf500fa13c460f802300520dbc05686ef1bc21bac38784430a0a13e40008451066a00740a781ef007604a45ff831b06520c8c196802700fa13c40c88193019a047420f802d182d00ee18d832906460cb4013807d09e2008c00384430a0a13e40c9800108a20cd40c88bf102be2ffc08780cd068a37a403a401d832a0124010801d18122fc40e9861500ee1f72019c02706520644191832d0636064c70780110566318a016c483082500ae0ca818f03221f3403288f6805306540c9805b02760152013c02700523032013c015004d00a6008801318d6023c66240278032006c012cbf5011e300a011c00117f600040c88193002a004c0088c89190a31741388431019d007e0ca818f03261f1c01d87a8801f023c5e140079826004c6654005885e0fea001ccd3011e31d2000c003000a003c019818f032600040798251014a2fd418d8323065a0ca4001802d002e383a002c02b0006001c00780330556141427c818f032600146098c09182e008c5f880250079001600180810051000e016800f0a0a13e40ca818f065a0c6c0c98003004a03d4015801f000a053408c80e9046205442b5804b0c52113c19d8130800b003c01980030056007c0c78193004a03cc128802d06520654196800500c2014c0f784170ab2154408d401f805a004c0048bca8007007c0018009177d000e196802d0652007c01581ed063608bc01f8027000e000c0078033055606540c9804119822f2c011821d013a332c3eb87ad008601141c487f2808306540c78191040a00245e7821d0fc2263448a806b0185007e013802d065206541968193003e01840298393005607ba01fc02d000e004c6674027805a001c001800f00660aac0ca850909fe0cb418d83d1005608bc01f8041004e0f5c028804d19d22f6c0278cce809b0f040264051832a33845e98cc5009f0874028404d832a01346608bcb043a02743fa404d840a36f2020c32d065207b427f850907a2000c5df8c371876311461f820503a20f04500403f805a00fc61b801b187d00fe0c9818f000e007c07a832d063600ac11784ff0a120f4400184f9004e0fb41ac8060805b00ac0038003001e00cc0c78193005a04541288264807b03d435f844e805b001c0018329065a09a401681f3021100b600380030a4206a2011c3db043a1b1402686bc800f003c194832d0672008c01580070002007c2b783b7077200fc0f9817f0a0a001c0168509003e0ce40118001001e0c6c0c78191026a15bc1db83b9007e0e6c194802b065a07cc117803d011a010402b804f008a0524678404f831e06444bf8909148a013c0898c3280af05145e9404f832a063c504897f00ee1f6201ec0070002003c18d856f076e056c282802d0a12007c19c8023077213e41f8803f07360cb4015822f09fe0f54027850d0b72038431485ed08560954227827300ae30ec62c8c491882110401e4057801e00cc00380010ade1424011802d09f20ee41f8804f0b7218a427f83b707aa141400f8339007e0e6c28680e10bda0954139802b0556015a027c509000e0004007856f076e13fc24583d4807f050c0ae40078056) (ReplayFast.packedGroup 3 0x7000a000c000833d0026000400c4005800e00140018001001900160038003000a00040048010800b0004007400380060014000800a8027178400a40118bc2362c0088d768017025c0058d5d003602d2007c007001e00646cb400f803e001e003801b0026005c0028020800f001c00d8013002e358c0048d7a800f007400b80130bc200246b44005820600140078ded04d6001a010c0031ab900566cc80151aed007e6b980110012362200ec01b002602ea007c26b085e003a00cc01b01ad003e1fb851d04ae1894007400984d60022007c2550bea0a74041400d9b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26136 : (runProg 6 (evenMask 217) (s26136,get4 s26136 0) p26136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h70 h73 h89 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26136 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5318,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2058 112),(R Z6044 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4973,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1400 89),Z5464,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2310,(R Z6226 u123 123),Z2310,Z2310⟩,Z3427⟩,⟨⟨Z591,Z5072,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z6534,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3668⟩,⟨⟨Z774,Z5199,Z774,Z774⟩,⟨Z1843,Z5827,Z1843,Z1843⟩,⟨Z2764,(R (R Z7020 u70 70) u123 123),Z2764,Z2764⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4907,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1162 21),Z5347,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2145,(R Z6080 u70 70),Z2145,Z2145⟩,(R u125 Z3135 125)⟩,⟨⟨Z357,Z4995,Z357,Z357⟩,⟨(R u96 Z1451 96),Z5495,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),Z6296,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3462⟩,⟨⟨Z647,Z5104,Z647,Z647⟩,⟨(R u96 Z1649 96),Z5701,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2552 113),Z6584,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5225,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1873,Z5863,Z1873,Z1873⟩,(R (R Z2809 u51 51) u53 53),Z4612⟩⟩,⟨⟨⟨Z160,Z4931,Z160,Z160⟩,⟨(R u32 Z1218 32),Z5375,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,Z3236⟩,⟨⟨Z478,Z5018,Z478,Z478⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),Z6350,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3522⟩,⟨⟨Z678,Z5140,Z678,Z678⟩,⟨Z1749,Z5746,Z1749,Z1749⟩,⟨Z2646,Z6632,Z2646,Z2646⟩,Z3827⟩,⟨⟨Z972,Z5260,Z972,Z972⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,Z2834,Z4769⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4947,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1333 u58 58),Z5414,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2259 48),Z6176,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3328⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5055,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5565,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),Z6410,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3619⟩,⟨⟨Z736,Z5171,Z736,Z736⟩,⟨Z1800,Z5787,Z1800,Z1800⟩,⟨Z2679,(R Z6909 u70 70),Z2679,Z2679⟩,Z3874⟩,⟨⟨Z1018,Z5281,Z1018,Z1018⟩,⟨Z2002,Z6004,Z2002,Z2002⟩,(R u57 (R u49 Z2907 49) 57),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4854,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u21 Z1105 21),Z5330,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2073 112),(R Z6050 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z3011 57)⟩,⟨⟨Z336,Z4977,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5472,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2330,Z6254,Z2330,Z2330⟩,Z3437⟩,⟨⟨Z614,Z5078,Z614,Z614⟩,⟨(R u32 Z1628 32),Z5667,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),Z6546,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5203,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,Z5835,Z1847,Z1847⟩,⟨Z2781,Z7208,Z2781,Z2781⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4915,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5356,Z1181,Z1181⟩,⟨(R Z2162 u58 58),(R (R Z6094 u70 70) u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u125 (R Z3152 u121 121) 125)⟩,⟨⟨Z375,Z5001,Z375,Z375⟩,⟨(R u96 Z1458 96),Z5499,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),Z6318,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨Z654,Z5109,Z654,Z654⟩,⟨(R u96 Z1653 96),Z5707,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6596 u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3763⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5231,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1899,Z5870,Z1899,Z1899⟩,Z2818,Z4734⟩⟩,⟨⟨⟨Z177,Z4935,Z177,Z177⟩,⟨(R u96 Z1232 96),Z5379,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2208,Z6142,Z2208,Z2208⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z504,Z5029,Z504,Z504⟩,⟨(R u32 Z1534 32),Z5545,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),Z6364,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3530⟩,⟨⟨Z692,Z5144,Z692,Z692⟩,⟨(R Z1760 u66 66),Z5759,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6648 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3831⟩,⟨⟨(R Z985 u81 81),Z5264,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1946,Z5970,Z1946,Z1946⟩,Z2838,Z4775⟩⟩,⟨⟨⟨Z261,Z4951,Z261,Z261⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5419,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2273 112),Z6184,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337⟩,⟨⟨Z545,Z5059,Z545,Z545⟩,⟨(R u32 Z1577 32),Z5581,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2465 48),Z6418,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3645⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨Z1814,Z5804,Z1814,Z1814⟩,⟨(R u113 Z2713 113),(R (R Z6915 u70 70) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩,⟨⟨Z1025,Z5288,Z1025,Z1025⟩,⟨Z2022,Z6014,Z2022,Z2022⟩,(R u122 Z2989 122),Z4805⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4874,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5337,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u57 Z2095 57),(R Z6064 u70 70),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3052⟩,⟨⟨Z346,Z4982,Z346,Z346⟩,⟨(R u32 Z1430 32),Z5477,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u125 Z2340 125),Z6268,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3447⟩,⟨⟨Z621,Z5085,Z621,Z621⟩,⟨(R u32 Z1636 32),Z5679,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5212,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z5851,Z1856,Z1856⟩,⟨Z2785,Z7401,Z2785,Z2785⟩,Z4224⟩⟩,⟨⟨⟨Z139,Z4923,Z139,Z139⟩,⟨(R Z1196 u85 85),Z5360,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u122 Z2182 122),Z6108,(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u125 (R Z3157 u121 121) 125)⟩,⟨⟨(R Z403 u70 70),Z5007,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1504 89),Z5505,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2378 112),Z6326,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3505⟩,⟨⟨Z664,Z5116,Z664,Z664⟩,⟨(R u96 Z1657 96),Z5714,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2604 113),Z6608,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3810⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5237,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1912,Z5887,Z1912,Z1912⟩,Z2823,Z4751⟩⟩,⟨⟨⟨Z187,Z4939,Z187,Z187⟩,⟨(R u89 Z1281 89),Z5388,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5033,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5553,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z6372,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3564⟩,⟨⟨Z697,Z5151,Z697,Z697⟩,⟨Z1765,Z5771,Z1765,Z1765⟩,⟨Z2670,Z6676,Z2670,Z2670⟩,Z3860⟩,⟨⟨Z992,Z5269,Z992,Z992⟩,⟨(R Z1972 u70 70),Z5980,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2843,Z4780⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4960,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u122 Z1353 122),Z5427,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2280 112),Z6200,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3385⟩,⟨⟨Z558,Z5064,Z558,Z558⟩,⟨(R u32 Z1581 32),Z5585,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),Z6426,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3652⟩,⟨⟨Z746,Z5191,Z746,Z746⟩,⟨Z1819,Z5811,Z1819,Z1819⟩,⟨Z2734,(R Z6949 u70 70),Z2734,Z2734⟩,Z3883⟩,⟨⟨Z1039,Z5305,Z1039,Z1039⟩,⟨Z2028,(R Z6030 u70 70),Z2028,Z2028⟩,(R u122 (R Z2993 u121 121) 122),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4901,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1148,Z5342,Z1148,Z1148⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6072 u70 70),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3077⟩,⟨⟨Z350,Z4991,Z350,Z350⟩,⟨(R u96 Z1444 96),Z5484,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z6280,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5092,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z5694,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6574,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3735⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5219,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1867,Z5859,Z1867,Z1867⟩,⟨Z2796,(R Z7529 u123 123),Z2796,Z2796⟩,Z4392⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4927,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1209 32),Z5367,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2193,Z6116,Z2193,Z2193⟩,(R u125 (R u122 Z3189 122) 125)⟩,⟨⟨(R u2 Z470 2),Z5014,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),Z6334,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3514⟩,⟨⟨(R Z669 u73 73),Z5133,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3823⟩,⟨⟨Z968,Z5252,Z968,Z968⟩,⟨Z1923,(R Z5946 u123 123),Z1923,Z1923⟩,Z2830,Z4760⟩⟩,⟨⟨⟨Z192,Z4943,Z192,Z192⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5404,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2243 48),(R Z6162 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3320⟩,⟨⟨Z518,Z5042,Z518,Z518⟩,⟨(R u96 Z1559 96),Z5561,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),Z6380,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R Z721 u70 70),Z5161,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1796,Z5783,Z1796,Z1796⟩,⟨Z2674,(R Z6903 u70 70),Z2674,Z2674⟩,Z3864⟩,⟨⟨Z1014,Z5274,Z1014,Z1014⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,Z2867,Z4789⟩⟩,⟨⟨⟨Z309,Z4969,Z309,Z309⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨(R u112 Z2287 112),Z6212,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5610,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),Z6434,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3658⟩,⟨⟨Z766,Z5195,Z766,Z766⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨Z2754,(R Z6961 u70 70),Z2754,Z2754⟩,Z4056⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5311,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u48 Z2045 48),(R Z6036 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u122 (R Z2997 u121 121) 122),Z4819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5321,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z6046 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3005⟩,⟨⟨Z329,Z4974,Z329,Z329⟩,⟨(R Z1411 u123 123),Z5469,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2313,(R Z6228 u123 123),Z2313,Z2313⟩,Z3433⟩,⟨⟨Z593,Z5074,Z593,Z593⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z6536,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3670⟩,⟨⟨Z775,Z5200,Z775,Z775⟩,⟨Z1844,Z5832,Z1844,Z1844⟩,⟨Z2770,Z7188,Z2770,Z2770⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4910,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),Z5349,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2158,(R Z6084 u70 70),Z2158,Z2158⟩,(R u125 Z3140 125)⟩,⟨⟨Z359,Z4996,Z359,Z359⟩,⟨(R u96 Z1452 96),Z5496,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),Z6298,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3465⟩,⟨⟨Z648,Z5105,Z648,Z648⟩,⟨(R u96 Z1650 96),Z5702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6586,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3760⟩,⟨⟨(R Z931 u81 81),Z5227,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5864,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53),Z4692⟩⟩,⟨⟨⟨Z161,Z4932,Z161,Z161⟩,⟨(R u32 Z1219 32),Z5376,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,(R Z3262 u123 123)⟩,⟨⟨Z497,Z5019,Z497,Z497⟩,⟨(R u32 Z1531 32),Z5542,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z6352,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3524⟩,⟨⟨Z679,Z5141,Z679,Z679⟩,⟨Z1750,Z5749,Z1750,Z1750⟩,⟨Z2647,Z6636,Z2647,Z2647⟩,Z3828⟩,⟨⟨Z979,Z5261,Z979,Z979⟩,⟨Z1934,Z5962,Z1934,Z1934⟩,Z2835,Z4770⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4948,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 Z1338 89),Z5415,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2260 48),Z6178,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3331⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5056,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z5573,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),Z6412,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨Z1801,Z5788,Z1801,Z1801⟩,⟨Z2680,(R Z6910 u70 70),Z2680,Z2680⟩,Z3875⟩,⟨⟨Z1019,Z5283,Z1019,Z1019⟩,⟨Z2015,Z6006,Z2015,Z2015⟩,(R u122 Z2984 122),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4860,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1114,Z5332,Z1114,Z1114⟩,⟨Z2083,(R Z6052 u70 70),Z2083,Z2083⟩,(R u57 Z3012 57)⟩,⟨⟨Z341,Z4978,Z341,Z341⟩,⟨(R u32 Z1420 32),Z5473,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,Z3439⟩,⟨⟨Z616,Z5080,Z616,Z616⟩,⟨(R u32 Z1629 32),Z5668,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),Z6548,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5205,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z5836,Z1848,Z1848⟩,⟨Z2782,(R Z7213 u123 123),Z2782,Z2782⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4916,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,Z5357,Z1192,Z1192⟩,⟨(R u122 Z2170 122),(R (R Z6096 u70 70) u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u125 (R Z3153 u121 121) 125)⟩,⟨⟨Z377,Z5002,Z377,Z377⟩,⟨Z1466,Z5501,Z1466,Z1466⟩,⟨(R u48 Z2364 48),Z6320,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨Z658,Z5110,Z658,Z658⟩,⟨(R u96 Z1654 96),Z5710,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6602,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3764⟩,⟨⟨Z936,Z5232,Z936,Z936⟩,⟨Z1901,Z5871,Z1901,Z1901⟩,Z2819,Z4736⟩⟩,⟨⟨⟨Z184,Z4936,Z184,Z184⟩,⟨(R u96 Z1236 96),Z5380,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,Z6144,Z2209,Z2209⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5030,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5546,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),Z6366,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3531⟩,⟨⟨Z693,Z5145,Z693,Z693⟩,⟨(R Z1761 u66 66),Z5764,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6656,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3854⟩,⟨⟨(R Z986 u81 81),Z5265,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,Z2839,Z4776⟩⟩,⟨⟨⟨Z262,Z4952,Z262,Z262⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5422,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2274 112),Z6194,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339⟩,⟨⟨Z546,Z5060,Z546,Z546⟩,⟨(R u32 Z1578 32),Z5582,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2466 48),Z6420,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3647⟩,⟨⟨Z741,Z5185,Z741,Z741⟩,⟨Z1815,Z5805,Z1815,Z1815⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6932 u70 70),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3879⟩,⟨⟨Z1031,Z5293,Z1031,Z1031⟩,⟨Z2024,Z6016,Z2024,Z2024⟩,(R u122 Z2990 122),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4877,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1143 u85 85),Z5338,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6066 u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3073 u58 58)⟩,⟨⟨Z347,Z4983,Z347,Z347⟩,⟨(R u32 Z1431 32),Z5478,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u125 Z2341 125),Z6270,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3451⟩,⟨⟨Z622,Z5087,Z622,Z622⟩,⟨(R u32 Z1642 32),Z5681,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2511 113),(R Z6564 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5213,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,Z5852,Z1860,Z1860⟩,⟨Z2786,(R Z7451 u123 123),Z2786,Z2786⟩,Z4236⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨(R Z1198 u85 85),Z5362,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2184,Z6110,Z2184,Z2184⟩,Z3158⟩,⟨⟨Z404,Z5010,Z404,Z404⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5506,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u112 Z2385 112),Z6328,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506⟩,⟨⟨(R Z665 u73 73),Z5122,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2605 113),Z6610,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3818⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5239,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1918,Z5895,Z1918,Z1918⟩,Z2827,Z4753⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4940,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5391,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2238 u123 123),Z6152,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5034,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),Z5555,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),Z6374,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3566⟩,⟨⟨Z703,Z5152,Z703,Z703⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5775,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2671,(R Z6684 u123 123),Z2671,Z2671⟩,Z3861⟩,⟨⟨Z993,Z5270,Z993,Z993⟩,⟨(R Z1974 u70 70),Z5990,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2844,Z4783⟩⟩,⟨⟨⟨Z267,Z4966,Z267,Z267⟩,⟨Z1360,Z5428,Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z6202,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3393⟩,⟨⟨(R Z559 u73 73),Z5065,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1582 32),Z5586,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),Z6428,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3653⟩,⟨⟨Z747,Z5192,Z747,Z747⟩,⟨Z1821,Z5812,Z1821,Z1821⟩,⟨Z2748,(R Z6952 u70 70),Z2748,Z2748⟩,Z3885⟩,⟨⟨Z1040,Z5306,Z1040,Z1040⟩,⟨(R u48 Z2035 48),(R Z6032 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u122 (R Z2994 u121 121) 122),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4903,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1151 21),Z5344,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6074 u70 70),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R Z3078 u58 58)⟩,⟨⟨Z351,Z4992,Z351,Z351⟩,⟨(R u96 Z1445 96),Z5486,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),(R Z6286 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3456⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5093,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z5695,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨Z920,Z5221,Z920,Z920⟩,⟨Z1869,Z5860,Z1869,Z1869⟩,Z2797,Z4512⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4928,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,Z3211⟩,⟨⟨Z471,Z5015,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5528,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,Z6336,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z671,Z5137,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2626 u123 123),(R Z6622 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3824⟩,⟨⟨Z969,Z5253,Z969,Z969⟩,⟨Z1924,(R Z5954 u70 70),Z1924,Z1924⟩,Z2831,Z4762⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4944,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R Z6164 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3322⟩,⟨⟨Z519,Z5044,Z519,Z519⟩,⟨(R u96 Z1560 96),Z5562,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),Z6384,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨(R Z723 u70 70),Z5163,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1797,Z5784,Z1797,Z1797⟩,⟨Z2675,(R Z6904 u70 70),Z2675,Z2675⟩,Z3866⟩,⟨⟨Z1015,Z5275,Z1015,Z1015⟩,⟨Z1990,Z5998,Z1990,Z1990⟩,Z2890,Z4791⟩⟩,⟨⟨⟨Z310,Z4970,Z310,Z310⟩,⟨Z1379,Z5453,Z1379,Z1379⟩,⟨Z2295,Z6216,Z2295,Z2295⟩,Z3399⟩,⟨⟨Z567,Z5069,Z567,Z567⟩,⟨(R u96 Z1602 96),Z5611,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z6436,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3661⟩,⟨⟨Z771,Z5196,Z771,Z771⟩,⟨Z1834,Z5824,Z1834,Z1834⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6994 u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4060⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5312,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2047 48),(R Z6038 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u122 Z2998 122),Z4820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1101 21),Z5323,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2064 112),(R Z6047 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3006⟩,⟨⟨Z330,Z4975,Z330,Z330⟩,⟨Z1413,Z5470,Z1413,Z1413⟩,⟨(R Z2318 u61 61),Z6238,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3434⟩,⟨⟨Z612,Z5075,Z612,Z612⟩,⟨(R u96 Z1608 96),Z5665,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),Z6540,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3671⟩,⟨⟨Z777,Z5201,Z777,Z777⟩,⟨Z1845,Z5833,Z1845,Z1845⟩,⟨Z2777,Z7192,Z2777,Z2777⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4911,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z5351,Z1167,Z1167⟩,⟨(R Z2159 u58 58),(R Z6086 u70 70),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u125 Z3141 125)⟩,⟨⟨Z360,Z4997,Z360,Z360⟩,⟨(R u96 Z1456 96),Z5497,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),Z6310,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3488⟩,⟨⟨Z652,Z5106,Z652,Z652⟩,⟨(R u96 Z1651 96),Z5704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2554 113),Z6588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5229,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5865,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2811 u53 53),Z4720⟩⟩,⟨⟨⟨Z175,Z4933,Z175,Z175⟩,⟨(R u32 Z1221 32),Z5377,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,Z3264⟩,⟨⟨Z498,Z5020,Z498,Z498⟩,⟨(R u32 Z1532 32),Z5543,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),Z6362,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3525⟩,⟨⟨Z680,Z5142,Z680,Z680⟩,⟨Z1752,Z5757,Z1752,Z1752⟩,⟨Z2648,Z6640,Z2648,Z2648⟩,Z3829⟩,⟨⟨Z980,Z5262,Z980,Z980⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,Z2836,Z4773⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4949,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u89 Z1339 89),Z5416,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2261 48),Z6180,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5057,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5574,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),Z6414,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3642⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨Z1808,Z5792,Z1808,Z1808⟩,⟨(R u113 Z2708 113),(R Z6912 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨Z1022,Z5286,Z1022,Z1022⟩,⟨Z2016,Z6008,Z2016,Z2016⟩,(R u122 Z2985 122),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4868,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1121,Z5334,Z1121,Z1121⟩,⟨Z2084,(R Z6062 u70 70),Z2084,Z2084⟩,(R u57 Z3015 57)⟩,⟨⟨Z342,Z4979,Z342,Z342⟩,⟨(R u32 Z1425 32),Z5475,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z617,Z5082,Z617,Z617⟩,⟨(R u32 Z1632 32),Z5669,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5208,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1852,Z5837,Z1852,Z1852⟩,⟨Z2783,Z7217,Z2783,Z2783⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4921,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,(R u125 (R Z3154 u121 121) 125)⟩,⟨⟨Z378,Z5004,Z378,Z378⟩,⟨(R u21 Z1474 21),Z5502,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2375 112),Z6322,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨Z659,Z5111,Z659,Z659⟩,⟨(R u96 Z1655 96),Z5711,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2558 113),Z6604,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩,⟨⟨Z941,Z5234,Z941,Z941⟩,⟨Z1906,Z5872,Z1906,Z1906⟩,Z2821,Z4737⟩⟩,⟨⟨⟨Z185,Z4937,Z185,Z185⟩,⟨(R u96 Z1238 96),Z5381,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2230,Z6146,Z2230,Z2230⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5031,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),Z6368,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3533⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R Z1762 u66 66),Z5765,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2660,Z6660,Z2660,Z2660⟩,Z3858⟩,⟨⟨(R Z988 u81 81),Z5266,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,Z2840,Z4778⟩⟩,⟨⟨⟨Z263,Z4956,Z263,Z263⟩,⟨Z1350,Z5423,Z1350,Z1350⟩,⟨(R u112 Z2275 112),Z6196,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3341⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R u32 Z1579 32),Z5583,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2467 48),Z6422,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3649⟩,⟨⟨Z742,Z5186,Z742,Z742⟩,⟨Z1817,Z5807,Z1817,Z1817⟩,⟨(R u113 Z2719 113),(R Z6936 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3880⟩,⟨⟨Z1036,Z5303,Z1036,Z1036⟩,⟨Z2025,(R Z6022 u123 123),Z2025,Z2025⟩,(R u122 Z2991 122),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4878,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5339,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2110,(R Z6068 u70 70),Z2110,Z2110⟩,(R Z3074 u58 58)⟩,⟨⟨Z348,Z4985,Z348,Z348⟩,⟨(R u32 Z1432 32),Z5480,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2343,Z6272,Z2343,Z2343⟩,Z3452⟩,⟨⟨Z628,Z5088,Z628,Z628⟩,⟨(R u96 Z1643 96),Z5684,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2513 113),Z6570,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1865,Z5857,Z1865,Z1865⟩,⟨Z2787,Z7522,Z2787,Z2787⟩,Z4240⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4925,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1199,Z5363,Z1199,Z1199⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R Z405 u70 70),Z5012,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5508,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2387 112),Z6330,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3510⟩,⟨⟨(R Z666 u73 73),Z5128,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6612,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3820⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5242,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1920,Z5903,Z1920,Z1920⟩,Z2828,Z4754⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4941,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5393,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2240 u123 123),Z6154,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z511 u66 66),Z5035,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1556 96),Z5557,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),Z6376,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3589⟩,⟨⟨Z704,Z5154,Z704,Z704⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5776,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R Z6696 u123 123),Z2672,Z2672⟩,Z3862⟩,⟨⟨Z999,Z5271,Z999,Z999⟩,⟨(R Z1976 u70 70),Z5992,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2865,Z4784⟩⟩,⟨⟨⟨Z300,Z4967,Z300,Z300⟩,⟨Z1368,Z5429,Z1368,Z1368⟩,⟨(R u112 Z2285 112),Z6206,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨(R Z560 u73 73),Z5066,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1599 96),Z5597,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z6430,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3654⟩,⟨⟨Z748,Z5193,Z748,Z748⟩,⟨Z1822,Z5813,Z1822,Z1822⟩,⟨Z2749,(R Z6954 u70 70),Z2749,Z2749⟩,Z3886⟩,⟨⟨Z1041,Z5308,Z1041,Z1041⟩,⟨(R u48 Z2039 48),(R Z6034 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 (R Z2995 u121 121) 122),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4904,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1160 21),Z5345,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6076 u70 70),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3103 u123 123)⟩,⟨⟨Z354,Z4993,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5487,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),(R Z6288 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3458⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z5696,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6578,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3756⟩,⟨⟨Z922,Z5222,Z922,Z922⟩,⟨Z1870,Z5861,Z1870,Z1870⟩,Z2807,Z4536⟩⟩,⟨⟨⟨Z158,Z4929,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5373,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2201,Z6120,Z2201,Z2201⟩,(R Z3234 u61 61)⟩,⟨⟨Z472,Z5016,Z472,Z472⟩,⟨(R u32 Z1522 32),Z5529,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),(R Z6342 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3519⟩,⟨⟨Z676,Z5138,Z676,Z676⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨Z2628,(R Z6624 u123 123),Z2628,Z2628⟩,Z3825⟩,⟨⟨Z970,Z5258,Z970,Z970⟩,⟨Z1927,(R Z5956 u70 70),Z1927,Z1927⟩,Z2832,Z4763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4945,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1328 u25 25),Z5412,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2254 48),Z6170,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3324⟩,⟨⟨Z522,Z5046,Z522,Z522⟩,⟨(R u96 Z1561 96),Z5563,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),Z6388,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨Z724,Z5167,Z724,Z724⟩,⟨Z1798,Z5785,Z1798,Z1798⟩,⟨Z2676,(R Z6907 u70 70),Z2676,Z2676⟩,Z3868⟩,⟨⟨Z1016,Z5277,Z1016,Z1016⟩,⟨Z1993,Z6000,Z1993,Z1993⟩,Z2891,Z4793⟩⟩,⟨⟨⟨Z320,Z4971,Z320,Z320⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨Z2302,Z6218,Z2302,Z2302⟩,Z3424⟩,⟨⟨Z588,Z5070,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5612,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R Z6442 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3663⟩,⟨⟨Z772,Z5197,Z772,Z772⟩,⟨Z1839,Z5825,Z1839,Z1839⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6999 u70 70) u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4068⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5313,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2048 48),(R Z6040 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z3000 57),Z4821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z4853,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u21 Z1102 21),Z5327,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2067 112),(R Z6048 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3009⟩,⟨⟨Z335,Z4976,Z335,Z335⟩,⟨(R u32 Z1414 32),Z5471,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2319 u61 61),Z6242,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3436⟩,⟨⟨Z613,Z5076,Z613,Z613⟩,⟨(R u32 Z1627 32),Z5666,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),Z6544,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5202,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z5834,Z1846,Z1846⟩,⟨Z2779,Z7205,Z2779,Z2779⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4913,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,Z5353,Z1173,Z1173⟩,⟨(R Z2161 u58 58),(R Z6088 u70 70),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u125 Z3151 125)⟩,⟨⟨Z366,Z4999,Z366,Z366⟩,⟨(R u96 Z1457 96),Z5498,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),Z6314,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491⟩,⟨⟨Z653,Z5107,Z653,Z653⟩,⟨(R u96 Z1652 96),Z5706,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2555 113),(R Z6594 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5230,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5869,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2817,Z4732⟩⟩,⟨⟨⟨Z176,Z4934,Z176,Z176⟩,⟨(R u96 Z1229 96),Z5378,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2207,Z6140,Z2207,Z2207⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z501,Z5021,Z501,Z501⟩,⟨(R u32 Z1533 32),Z5544,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),Z6363,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3528⟩,⟨⟨Z689,Z5143,Z689,Z689⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6646 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3830⟩,⟨⟨(R Z984 u81 81),Z5263,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1943,Z5966,Z1943,Z1943⟩,Z2837,Z4774⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4950,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u89 Z1341 89),Z5417,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2269 112),Z6182,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335⟩,⟨⟨Z544,Z5058,Z544,Z544⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2463 48),Z6416,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨Z1809,Z5794,Z1809,Z1809⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z6913 u70 70),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3877⟩,⟨⟨Z1024,Z5287,Z1024,Z1024⟩,⟨Z2019,Z6012,Z2019,Z2019⟩,(R u122 Z2988 122),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4870,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1139,Z5336,Z1139,Z1139⟩,⟨(R u57 Z2086 57),(R Z6063 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018⟩,⟨⟨Z345,Z4981,Z345,Z345⟩,⟨(R u32 Z1426 32),Z5476,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u125 Z2338 125),Z6266,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3446⟩,⟨⟨Z618,Z5083,Z618,Z618⟩,⟨(R u32 Z1635 32),Z5671,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5211,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,Z5849,Z1854,Z1854⟩,⟨Z2784,(R Z7255 u123 123),Z2784,Z2784⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4922,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),Z5359,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u122 Z2172 122),Z6104,(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z379,Z5006,Z379,Z379⟩,⟨(R (R Z1489 u25 25) u61 61),Z5503,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2376 112),Z6324,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨Z660,Z5114,Z660,Z660⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2602 113),Z6606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5236,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1907,Z5883,Z1907,Z1907⟩,Z2822,Z4745⟩⟩,⟨⟨⟨Z186,Z4938,Z186,Z186⟩,⟨(R u96 Z1245 96),Z5386,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2236 u123 123),Z6148,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z508 u73 73),Z5032,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z6370,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3536⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨(R Z1763 u66 66),Z5767,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2664,(R Z6668 u123 123),Z2664,Z2664⟩,Z3859⟩,⟨⟨Z989,Z5267,Z989,Z989⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,Z2841,Z4779⟩⟩,⟨⟨⟨(R u2 Z264 2),Z4958,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u122 Z1351 122),Z5425,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2279 112),Z6198,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3384⟩,⟨⟨Z557,Z5063,Z557,Z557⟩,⟨(R u32 Z1580 32),Z5584,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),Z6424,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩,⟨⟨Z745,Z5189,Z745,Z745⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6938 u70 70),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3881⟩,⟨⟨Z1037,Z5304,Z1037,Z1037⟩,⟨Z2027,(R Z6024 u123 123),Z2027,Z2027⟩,(R u122 Z2992 122),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4900,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1147 u70 70),Z5340,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2131 u73 73),(R Z6070 u70 70),(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R Z3075 u58 58)⟩,⟨⟨Z349,Z4986,Z349,Z349⟩,⟨(R u96 Z1440 96),Z5482,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2348,Z6276,Z2348,Z2348⟩,Z3454⟩,⟨⟨Z634,Z5091,Z634,Z634⟩,⟨(R u96 Z1644 96),Z5692,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨Z883,Z5218,Z883,Z883⟩,⟨Z1866,Z5858,Z1866,Z1866⟩,⟨Z2795,Z7524,Z2795,Z2795⟩,Z4384⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4926,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1203 32),Z5366,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,Z6114,Z2191,Z2191⟩,(R Z3184 u58 58)⟩,⟨⟨Z459,Z5013,Z459,Z459⟩,⟨Z1519,Z5511,Z1519,Z1519⟩,⟨(R u112 Z2389 112),Z6332,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3512⟩,⟨⟨(R Z667 u73 73),Z5132,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5723,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z6614,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3821⟩,⟨⟨Z967,Z5243,Z967,Z967⟩,⟨Z1922,Z5934,Z1922,Z1922⟩,Z2829,Z4757⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4942,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5394,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z512,Z5036,Z512,Z512⟩,⟨(R u96 Z1557 96),Z5560,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),Z6378,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨Z720,Z5160,Z720,Z720⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5778,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2673,(R Z6902 u70 70),Z2673,Z2673⟩,Z3863⟩,⟨⟨Z1005,Z5272,Z1005,Z1005⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,Z2866,Z4785⟩⟩,⟨⟨⟨Z308,Z4968,Z308,Z308⟩,⟨Z1370,Z5430,Z1370,Z1370⟩,⟨(R u112 Z2286 112),Z6208,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨(R Z561 u73 73),Z5067,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1600 96),Z5603,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z6432,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3656⟩,⟨⟨Z749,Z5194,Z749,Z749⟩,⟨Z1824,Z5814,Z1824,Z1824⟩,⟨Z2750,(R (R Z6957 u70 70) u123 123),Z2750,Z2750⟩,Z3984⟩,⟨⟨(R u21 Z1044 21),Z5309,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2044 48),(R Z6035 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 (R Z2996 u121 121) 122),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4905,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1161 21),Z5346,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2136,(R Z6078 u70 70),Z2136,Z2136⟩,(R u125 Z3133 125)⟩,⟨⟨Z356,Z4994,Z356,Z356⟩,⟨(R u96 Z1450 96),Z5492,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),Z6294,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3460⟩,⟨⟨Z646,Z5101,Z646,Z646⟩,⟨(R u96 Z1648 96),Z5697,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨Z924,Z5224,Z924,Z924⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,(R (R Z2808 u51 51) u53 53),Z4576⟩⟩,⟨⟨⟨Z159,Z4930,Z159,Z159⟩,⟨(R u32 Z1216 32),Z5374,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2202,Z6130,Z2202,Z2202⟩,(R Z3235 u61 61)⟩,⟨⟨Z475,Z5017,Z475,Z475⟩,⟨(R u32 Z1523 32),Z5531,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R Z6344 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3521⟩,⟨⟨Z677,Z5139,Z677,Z677⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨Z2645,Z6630,Z2645,Z2645⟩,Z3826⟩,⟨⟨Z971,Z5259,Z971,Z971⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,Z2833,Z4767⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4946,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1332 u25 25) u58 58),Z5413,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨(R u48 Z2255 48),Z6174,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨Z531,Z5053,Z531,Z531⟩,⟨Z1572,Z5564,Z1572,Z1572⟩,⟨(R u48 Z2457 48),(R Z6396 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨Z735,Z5168,Z735,Z735⟩,⟨Z1799,Z5786,Z1799,Z1799⟩,⟨Z2677,(R Z6908 u70 70),Z2677,Z2677⟩,Z3873⟩,⟨⟨Z1017,Z5280,Z1017,Z1017⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,Z2892,Z4795⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4972,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1397 89),Z5459,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2304,Z6220,Z2304,Z2304⟩,Z3425⟩,⟨⟨Z590,Z5071,Z590,Z590⟩,⟨(R u96 Z1604 96),Z5649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R Z6444 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3665⟩,⟨⟨Z773,Z5198,Z773,Z773⟩,⟨Z1840,Z5826,Z1840,Z1840⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7007 u70 70) u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4084⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5317,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),(R Z6042 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3002 57),Z4822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26136 ok26136)
