import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s23158 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371720695450234617886) (lf 90117) (lf 90117)) (node (lf 12416639129) (lf 909818394999078950) (lf 12416639129) (lf 12416639129)) (node (lf 761937) (lf 91266713534502) (lf 761937) (lf 761937)) (lf 3457327)) (node (node (lf 9731956877) (lf 9298275998224501112872) (lf 9731956877) (lf 9731956877)) (node (lf 2105521) (lf 1157562559563251828) (lf 2105521) (lf 2105521)) (node (lf 17114734767) (lf 1099005860212703314) (lf 17114734767) (lf 17114734767)) (lf 3178861)) (node (node (lf 1319057) (lf 9298140900131284402234) (lf 1319057) (lf 1319057)) (node (lf 114912724082885) (lf 9002893891570336563214) (lf 114912724082885) (lf 114912724082885)) (lf 113643749955258445950812216) (lf 954873077803057219)) (node (node (lf 1450159) (lf 141296640294924) (lf 1450159) (lf 1450159)) (node (lf 5973401625) (lf 134148204101658) (lf 5973401625) (lf 5973401625)) (lf 3162371) (lf 9297969744653746339864))) (node (node (node (lf 13423149208) (lf 8855256897381701435422) (lf 13423149208) (lf 13423149208)) (node (lf 16845889723) (lf 10805411890) (lf 16845889723) (lf 16845889723)) (node (lf 1712289) (lf 1107993268392067122) (lf 1712289) (lf 1712289)) (lf 3506497)) (node (node (lf 5838921753) (lf 9371909854331165917228) (lf 5838921753) (lf 5838921753)) (node (lf 125908377247941) (lf 882782497342373900) (lf 125908377247941) (lf 125908377247941)) (lf 16577896691) (lf 3342711)) (node (node (lf 125356406538405) (lf 8855419052257054507084) (lf 125356406538405) (lf 125356406538405)) (node (lf 14966972619) (lf 9076897040647423164430) (lf 14966972619) (lf 14966972619)) (lf 13946306041455445885018) (lf 1117024657037197379)) (node (node (lf 7583703081) (lf 141296774512654) (lf 7583703081) (lf 7583703081)) (node (lf 52232909905947) (lf 90165456814116) (lf 52232909905947) (lf 52232909905947)) (lf 3547567) (lf 8043492070646436053020))) (node (node (node (lf 95118293082253) (lf 9371846796239801221150) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 141300800831562) (lf 12684992669) (lf 12684992669)) (node (lf 62129453998121) (lf 137447141638194) (lf 62129453998121) (lf 62129453998121)) (lf 3260747)) (node (node (lf 50031738707979) (lf 9298086853637220974644) (lf 50031738707979) (lf 50031738707979)) (node (lf 1646789) (lf 738668406630465550) (lf 1646789) (lf 1646789)) (lf 139104933028021) (lf 3441021)) (node (node (lf 10920724719606218145828) (lf 9372026971011221946454) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027432137) (lf 91266713174042) (lf 14027432137) (lf 14027432137)) (lf 68727732019293) (lf 6862900443329807499280)) (node (node (lf 64325255864371) (lf 111061479538714) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369947) (lf 9224281854147646013476) (lf 8389369947) (lf 8389369947)) (lf 3408153) (lf 7896026204447548293148))) (node (node (node (lf 25840603750411) (lf 9372026940224896368670) (lf 25840603750411) (lf 25840603750411)) (node (lf 516153) (lf 141303753916498) (lf 516153) (lf 516153)) (node (lf 1117024664621220008) (lf 1107993268392394820) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408225)) (node (node (lf 6375596047) (lf 9371927874227233570870) (lf 6375596047) (lf 6375596047)) (node (lf 99740291233317385788735498) (lf 7453232281387094294542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1684412239320891446) (lf 1134986279256350736)) (node (node (lf 1523886) (lf 141302814277665) (lf 1523886) (lf 1523886)) (node (lf 12544308438262711230532) (lf 1098986069003108378) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 14093889002893577273406) (lf 9371909838938003128336)) (node (node (lf 7986405427) (lf 141298250432548) (lf 7986405427) (lf 7986405427)) (node (lf 8523604055) (lf 1098969576328544294) (lf 8523604055) (lf 8523604055)) (lf 3178789) (lf 8043708243428550230044)))) (node (node (node (node (lf 548875) (lf 8855220868584682405918) (lf 548875) (lf 548875)) (node (lf 16711622825) (lf 141298384912422) (lf 16711622825) (lf 16711622825)) (node (lf 1827037) (lf 1044926380263669798) (lf 1827037) (lf 1827037)) (lf 3277107)) (node (node (lf 1482905) (lf 9371765739143089799212) (lf 1482905) (lf 1482905)) (node (lf 614467) (lf 639588120148426764) (lf 614467) (lf 614467)) (node (lf 17047617710) (lf 1099005860212736104) (lf 17047617710) (lf 17047617710)) (lf 3285391)) (node (node (lf 1351717) (lf 9298276008120105762874) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 9002920913168100835342) (lf 121509793849485) (lf 121509793849485)) (lf 136905775554745) (lf 1080976068271767587)) (node (node (lf 1433767) (lf 88520215707662) (lf 1433767) (lf 1433767)) (node (lf 5973286937) (lf 1126034055449444378) (lf 5973286937) (lf 5973286937)) (lf 3227907) (lf 9371927857734559154200))) (node (node (node (lf 5033271307) (lf 7379535385880762466334) (lf 5033271307) (lf 5033271307)) (node (lf 4094124061) (lf 141303753916466) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 1098989367538040882) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 152837888065560) (lf 9298276000423524368428) (lf 152837888065560) (lf 152837888065560)) (node (lf 125358554316997) (lf 1098955282677383180) (lf 125358554316997) (lf 125358554316997)) (lf 68727597867093) (lf 3449251)) (node (node (lf 1324083581899038754) (lf 9150666036628746534988) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1827023) (lf 909817289648668698) (lf 1827023) (lf 1827023)) (lf 140204713140467) (lf 1135043453861691427)) (node (node (lf 16174686383) (lf 1157560353694859278) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694811) (lf 1125990074983792676) (lf 67626072694811) (lf 67626072694811)) (lf 3211535) (lf 9371657643955939688476))) (node (node (node (lf 94568470151309) (lf 8855364983772758523934) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228341791) (lf 1098989370558283850) (lf 4228341791) (lf 4228341791)) (node (lf 1621361843598065704) (lf 9002920942854914785348) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162451)) (node (node (lf 1286173) (lf 9372080995515052818484) (lf 1286173) (lf 1286173)) (node (lf 1908937) (lf 78072573542414) (lf 1908937) (lf 1908937)) (lf 9298276040563618513108) (lf 3359103)) (node (node (lf 101716168335525) (lf 9298239996915272777818) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399313) (lf 107756703334426) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658419772) (lf 9150296708473952649232)) (node (node (lf 11363716799950966136882) (lf 17247649818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369885) (lf 1107975676206137380) (lf 8389369885) (lf 8389369885)) (lf 3522841) (lf 7822257242551085383708))) (node (node (node (lf 9961593105863934074890) (lf 8855256902879259574312) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1056825) (lf 1157560359734657128) (lf 1056825) (lf 1056825)) (node (lf 68727060930667) (lf 1044946171204354122) (lf 68727060930667) (lf 68727060930667)) (lf 3514795)) (node (node (lf 122056529404046) (lf 9372062982216054931510) (lf 122056529404046) (lf 122056529404046)) (node (lf 14631420107) (lf 9002758783581515202574) (lf 14631420107) (lf 14631420107)) (lf 136905775308983) (lf 1134993975838007326)) (node (node (lf 11879686309) (lf 141304022384673) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269854716100) (lf 1044946171204288538) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 17114816703) (lf 6862891440528599253016)) (node (node (lf 1107989974287311014) (lf 90170758676516) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8523603999) (lf 8560172046994641551398) (lf 8523603999) (lf 8523603999)) (lf 3326245) (lf 8855419025868775440412)))) (node (node (node (node (lf 4630814725) (lf 7527082316872943042590) (lf 4630814725) (lf 4630814725)) (node (lf 67624059232283) (lf 1157560355305472038) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810649) (lf 1125991174495895590) (lf 1810649) (lf 1810649)) (lf 3424565)) (node (node (lf 1745077) (lf 9371846803936382615596) (lf 1745077) (lf 1745077)) (node (lf 42336097181701) (lf 738667310205927436) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129722695761) (lf 1126035154961088620) (lf 62129722695761) (lf 62129722695761)) (lf 3506545)) (node (node (lf 10773096719422698307588) (lf 9150666034429723279432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 936861435992506508) (lf 78072574001166) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445854496202495295672) (lf 1144026463994478627)) (node (node (lf 12819226791) (lf 882794047180668942) (lf 12819226791) (lf 12819226791)) (node (lf 16711885015) (lf 7453232293481722200100) (lf 16711885015) (lf 16711885015)) (lf 3293443) (lf 6346391615862070296604))) (node (node (node (lf 1155085) (lf 7896044219945569435678) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 107762944720964) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 7248429106) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 1515673) (lf 9297996778346138517550) (lf 1515673) (lf 1515673)) (node (lf 1753288) (lf 9002920912068589207564) (lf 1753288) (lf 1753288)) (lf 1675407239156768852) (lf 3162491)) (node (node (lf 100067236446375) (lf 9372081008709192351820) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436448841) (lf 1098968476816801818) (lf 5436448841) (lf 5436448841)) (lf 1144052860663513274) (lf 5829873768000938803216)) (node (node (lf 16174686377) (lf 141298250317850) (lf 16174686377) (lf 16174686377)) (node (lf 138003676356811) (lf 882795694166409252) (lf 138003676356811) (lf 138003676356811)) (lf 3440913) (lf 8043555121041219354652))) (node (node (node (lf 112161730035853) (lf 9371900839435329765406) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228243487) (lf 1126010968322555978) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803273) (lf 107759387951172) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 10478164998020239958028) (lf 8855337975369133785142) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 50033081294923) (lf 738668407570071566) (lf 50033081294923) (lf 50033081294923)) (lf 9298276040562678857908) (lf 3473791)) (node (node (lf 15637749927) (lf 9298276037806919712880) (lf 15637749927) (lf 15637749927)) (node (lf 1522263958689046594) (lf 7248166938) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1153060609606975708) (lf 9371720687753653223440)) (node (node (lf 16443154597) (lf 17247862810) (lf 16443154597) (lf 16443154597)) (node (lf 14832804045) (lf 1098968476817391652) (lf 14832804045) (lf 14832804045)) (lf 3293467) (lf 9297996768450533867548))) (node (node (node (lf 113261375783055) (lf 9297996775047603634216) (lf 113261375783055) (lf 113261375783055)) (node (lf 2105535) (lf 134149076582508) (lf 2105535) (lf 2105535)) (node (lf 59930564993069) (lf 1126010965704982602) (lf 59930564993069) (lf 59930564993069)) (lf 3228003)) (node (node (lf 1318945) (lf 9150503897146556252218) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 909805195020877838) (lf 59928551710789) (lf 59928551710789)) (lf 1144050661371822262) (lf 1080958476085461027)) (node (node (lf 12684992653) (lf 141296639623180) (lf 12684992653) (lf 12684992653)) (node (lf 6376054867) (lf 1126010965704917018) (lf 6376054867) (lf 6376054867)) (lf 1056895) (lf 6862900447727854010392)) (node (node (lf 3825655833) (lf 1157560355171254308) (lf 3825655833) (lf 3825655833)) (node (lf 14967038159) (lf 9224254833649393369126) (lf 14967038159) (lf 14967038159)) (lf 3309863) (lf 9372026939125384740892)))) (node (node (node (node (lf 13490266265) (lf 7379517371482252951582) (lf 13490266265) (lf 13490266265)) (node (lf 67623924949019) (lf 141300800766002) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777873) (lf 107757643006002) (lf 1777873) (lf 1777873)) (lf 3375425)) (node (node (lf 14295670941) (lf 9371864818334892130348) (lf 14295670941) (lf 14295670941)) (node (lf 11953868501719538221060) (lf 747674509460684812) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13577380161131920359472) (lf 3309941)) (node (node (lf 125905692598437) (lf 9372081006510169096264) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 1044913186124136462) (lf 1695823) (lf 1695823)) (lf 68727731871803) (lf 1080980466318344259)) (node (node (lf 3288719377) (lf 141296774299662) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 9076545771971115532324) (lf 1794139) (lf 1794139)) (lf 3416479) (lf 7379409283991684235292))) (node (node (node (lf 42333143965709) (lf 9297996769550045495326) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107373) (lf 1157559257807093828) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867796758692) (lf 127550597431346) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539273)) (node (node (lf 32437539397643) (lf 9371765743541136310324) (lf 32437539397643) (lf 32437539397643)) (node (lf 12101532535098593321028) (lf 76973062373388) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 139104664576181) (lf 3277179)) (node (node (lf 1384489) (lf 9372026969911710318676) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 882796790993436698) (lf 7583965201) (lf 7583965201)) (lf 2072701) (lf 8043483056850111528976)) (node (node (lf 1378133375302656034) (lf 17247387674) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1126021967399051466) (lf 8560199067492894195748) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211543) (lf 6862999529118679597084))) (node (node (node (lf 43431850270731) (lf 9298140884738121613342) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819325103) (lf 10805411922) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664621449416) (lf 1044942872938086468) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359067)) (node (node (lf 4228112411) (lf 9371864823832450269238) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607051) (lf 738668411462385678) (lf 58829979607051) (lf 58829979607051)) (lf 66528440148023) (lf 918813493921341456)) (node (node (lf 8560118009301034123428) (lf 88520216551438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933972369477) (lf 909834881834975258) (lf 48933972369477) (lf 48933972369477)) (lf 2089087) (lf 8043618164838932889616)) (node (node (lf 3825655847) (lf 141303753916442) (lf 3825655847) (lf 3825655847)) (node (lf 6376087639) (lf 882796790993535014) (lf 6376087639) (lf 6376087639)) (lf 3440925) (lf 8043699236229295472668))) (node (node (node (lf 44531361898509) (lf 9298140890235679752232) (lf 44531361898509) (lf 44531361898509)) (node (lf 2105533) (lf 137449758998636) (lf 2105533) (lf 2105533)) (node (lf 68726792233005) (lf 9076897073632771997770) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)) (node (node (lf 270353) (lf 8043735281518988918842) (lf 270353) (lf 270353)) (node (lf 59928820162629) (lf 7453367389375915655182) (lf 59928820162629) (lf 59928820162629)) (lf 66528440393817) (lf 1135006070465912884)) (node (node (lf 34637770711055) (lf 1157532865769537548) (lf 34637770711055) (lf 34637770711055)) (node (lf 135254830153943) (lf 135247849734170) (lf 135254830153943) (lf 135254830153943)) (lf 2105599) (lf 9150296712871999160344)) (node (node (lf 8120639529) (lf 141298384650278) (lf 8120639529) (lf 8120639529)) (node (lf 14966972575) (lf 9002920926362240368678) (lf 14966972575) (lf 14966972575)) (lf 3506473) (lf 8043537107742221467678))))) (node (node (node (node (node (lf 286725) (lf 6862972508620426952734) (lf 286725) (lf 286725)) (node (lf 16711622839) (lf 909818392851595302) (lf 16711622839) (lf 16711622839)) (node (lf 729169) (lf 1098969576328806438) (lf 729169) (lf 729169)) (lf 3162419)) (node (node (lf 14026940557) (lf 9372080988917983051816) (lf 14026940557) (lf 14026940557)) (node (lf 2105505) (lf 1157562559697469558) (lf 2105505) (lf 2105505)) (node (lf 16174932143) (lf 1108013059601662034) (lf 16174932143) (lf 16174932143)) (lf 3195245)) (node (node (lf 303139) (lf 9371927876426256826426) (lf 303139) (lf 303139)) (node (lf 114912724082829) (lf 909805195557945358) (lf 114912724082829) (lf 114912724082829)) (lf 113643749955258445145505848) (lf 1135017065582231619)) (node (node (lf 11879702695) (lf 1098966829160628236) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 135247849947162) (lf 8120901717) (lf 8120901717)) (lf 3187075) (lf 9371765728147973521432))) (node (node (node (lf 109962438312080) (lf 9150404802561591132190) (lf 109962438312080) (lf 109962438312080)) (node (lf 137451705696443) (lf 17247862834) (lf 137451705696443) (lf 137451705696443)) (node (lf 9445732885817342951584) (lf 111056177938482) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522881)) (node (node (lf 5838921759) (lf 8855419034664868462636) (lf 5838921759) (lf 5838921759)) (node (lf 116561924391109) (lf 909804095509250060) (lf 116561924391109) (lf 116561924391109)) (lf 16846332147) (lf 3375481)) (node (node (lf 125356406571173) (lf 9150566957436944203852) (lf 125356406571173) (lf 125356406571173)) (node (lf 1695947) (lf 747687700647411738) (lf 1695947) (lf 1695947)) (lf 13946306041455445884986) (lf 1135039055815114787)) (node (node (lf 7583703057) (lf 1098966829294845966) (lf 7583703057) (lf 7583703057)) (node (lf 67626341195803) (lf 1044925280483164196) (lf 67626341195803) (lf 67626341195803)) (lf 3383707) (lf 8855148809891132719132))) (node (node (node (lf 112710479126669) (lf 8043699237328807100446) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091053) (lf 1044946175029739594) (lf 16980091053) (lf 16980091053)) (node (lf 66527500509225) (lf 909834882371895364) (lf 66527500509225) (lf 66527500509225)) (lf 3293515)) (node (node (lf 10404224882845128286218) (lf 8855419039062914973748) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 15638077641) (lf 747675606019424270) (lf 15638077641) (lf 15638077641)) (lf 136905641074869) (lf 3473789)) (node (node (lf 10920940896786848227366) (lf 9298276023513268551766) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16174948557) (lf 1098969576328445978) (lf 16174948557) (lf 16174948557)) (lf 68727732019261) (lf 7600770206279531741200)) (node (node (lf 33538661834789) (lf 111059332055066) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869853) (lf 1044925280483426340) (lf 6241869853) (lf 6241869853)) (lf 3424537) (lf 8043600157037493141532))) (node (node (node (lf 43433863536651) (lf 9298275992726942973982) (lf 43433863536651) (lf 43433863536651)) (node (lf 516145) (lf 141304022384722) (lf 516145) (lf 516145)) (node (lf 8255283307) (lf 1126007667170312260) (lf 8255283307) (lf 8255283307)) (lf 3440993)) (node (node (lf 6375858207) (lf 9150666024534118629430) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 747675608972312590) (lf 120410416455883) (lf 120410416455883)) (lf 1684415537855774774) (lf 1134990677302861848)) (node (node (lf 1417261) (lf 17247862817) (lf 1417261) (lf 1417261)) (node (lf 14564368581) (lf 1107993268392067098) (lf 14564368581) (lf 14564368581)) (lf 14093889002893308837950) (lf 9372026932528314974224)) (node (node (lf 7986405415) (lf 882795697723179044) (lf 7986405415) (lf 7986405415)) (node (lf 6376054815) (lf 1125991174495420454) (lf 6376054815) (lf 6376054815)) (lf 3195173) (lf 8043735265026314502172)))) (node (node (node (node (lf 1161964990027087876) (lf 9150368773764572102686) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 16711622809) (lf 91270270517286) (lf 16711622809) (lf 16711622809)) (node (lf 1827025) (lf 9076843010646034153510) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 1745049) (lf 8043618180232095678508) (lf 1745049) (lf 1745049)) (node (lf 680003) (lf 9002650696090946486284) (lf 680003) (lf 680003)) (node (lf 16107815086) (lf 9076897090125446414440) (lf 16107815086) (lf 16107815086)) (lf 3441009)) (node (node (lf 24741763391493) (lf 9372062984415078187066) (lf 24741763391493) (lf 24741763391493)) (node (lf 121509793800333) (lf 9076707889463073259534) (lf 121509793800333) (lf 121509793800333)) (lf 9445854497302812360920) (lf 1080976068271767619)) (node (node (lf 12819226767) (lf 738678859104550926) (lf 12819226767) (lf 12819226767)) (node (lf 8120901657) (lf 1126035154961088538) (lf 8120901657) (lf 8120901657)) (lf 3252619) (lf 9372026936926361485336))) (node (node (node (lf 1812062219) (lf 7527109338470707314718) (lf 1812062219) (lf 1812062219)) (node (lf 8389107771) (lf 141304022384690) (lf 8389107771) (lf 8389107771)) (node (lf 1982692) (lf 1107996566926999602) (lf 1982692) (lf 1982692)) (lf 3227973)) (node (node (lf 152837888065566) (lf 9372062976718496792620) (lf 152837888065566) (lf 152837888065566)) (node (lf 14430101705) (lf 882782498282045452) (lf 14430101705) (lf 14430101705)) (lf 68727597867061) (lf 3473785)) (node (node (lf 1324087979945549858) (lf 9372026965513663807564) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1695887) (lf 90165456699418) (lf 1695887) (lf 1695887)) (lf 140204578857147) (lf 1135043453861691459)) (node (node (lf 11879686313) (lf 1125988427059118094) (lf 11879686313) (lf 11879686313)) (node (lf 67626072629275) (lf 7453367401470543560740) (lf 67626072629275) (lf 67626072629275)) (lf 3244303) (lf 8043537106642709839900))) (node (node (node (lf 112160656195725) (lf 9150512888952648220702) (lf 112160656195725) (lf 112160656195725)) (node (lf 8523341883) (lf 1157559258209747018) (lf 8523341883) (lf 8523341883)) (node (lf 132506789388489) (lf 9076707919149887209540) (lf 132506789388489) (lf 132506789388489)) (lf 3195219)) (node (node (lf 51129237069837) (lf 8043618185729653817398) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270277) (lf 1098956382188814350) (lf 14564270277) (lf 14564270277)) (lf 9298276040563618513076) (lf 3383707)) (node (node (lf 11342766245) (lf 9372026973210245202010) (lf 11342766245) (lf 11342766245)) (node (lf 16174948497) (lf 111055640870938) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672658288700) (lf 9297870661063897497616)) (node (node (lf 11363716799950966136868) (lf 127554154201114) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832853205) (lf 1125990074984054820) (lf 14832853205) (lf 14832853205)) (lf 3195163) (lf 8043618171436002656284))) (node (node (node (lf 9961593105864873598986) (lf 9150404808059149271080) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 96718788214909369626001440) (lf 1126027460996972648) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129722712109) (lf 111057922834506) (lf 62129722712109) (lf 62129722712109)) (lf 3539297)) (node (node (lf 122058542678175) (lf 9372080996614564446262) (lf 122058542678175) (lf 122058542678175)) (node (lf 1679437) (lf 9076545759876487626766) (lf 1679437) (lf 1679437)) (lf 140204310421687) (lf 918828887084204067)) (node (node (lf 11879686285) (lf 137449759055994) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 111057922768922) (lf 1761367) (lf 1761367)) (lf 17114783935) (lf 8043483061248158040088)) (node (node (lf 135252682408119) (lf 90170758889508) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967070935) (lf 882796793678037030) (lf 14967070935) (lf 14967070935)) (lf 3162407) (lf 9150566931048665137180)))) (node (node (node (node (lf 11342651537) (lf 7822230222052832739358) (lf 11342651537) (lf 11342651537)) (node (lf 34638576115739) (lf 1157562554328760358) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810641) (lf 9076897053841562697766) (lf 1810641) (lf 1810641)) (lf 3359035)) (node (node (lf 12147990681) (lf 8043699245025388494892) (lf 12147990681) (lf 12147990681)) (node (lf 46734412128261) (lf 747674507313201164) (lf 46734412128261) (lf 46734412128261)) (lf 62129722695729) (lf 3539313)) (node (node (lf 10773132748219717271556) (lf 9298239987019668127816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 990906280989769868) (lf 1098956382189273102) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056315) (lf 1144026463994478659)) (node (node (lf 11745419407) (lf 1157532865903755278) (lf 11745419407) (lf 11745419407)) (node (lf 14564368585) (lf 747687703600218148) (lf 14564368585) (lf 14564368585)) (lf 3318163) (lf 6420178592157042720796))) (node (node (node (lf 15944059559941) (lf 8043618172535514284062) (lf 15944059559941) (lf 15944059559941)) (node (lf 8389107757) (lf 1157552660737228868) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 134148203888690) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 1777817) (lf 9371783754641110941742) (lf 1777817) (lf 1777817)) (node (lf 1753294) (lf 9076707888363561631756) (lf 1753294) (lf 1753294)) (lf 1675407239156768820) (lf 3187075)) (node (node (lf 11678318759) (lf 9372026966613175435342) (lf 11678318759) (lf 11678318759)) (node (lf 7583965261) (lf 1107975676205760538) (lf 7583965261) (lf 7583965261)) (lf 1144052860663316666) (lf 6715317483540607893520)) (node (node (lf 32439284441139) (lf 91270269943834) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126021967399051466) (lf 9076680879959936892964) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3457297) (lf 9371720694350722990108))) (node (node (node (lf 918828892453732493) (lf 8043744273325080887326) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341871) (lf 1157562556744679498) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 1098986069003223108) (lf 136905372803241) (lf 136905372803241)) (lf 3342675)) (node (node (lf 12684861581) (lf 9150485880549023481910) (lf 12684861581) (lf 12684861581)) (node (lf 58829979623499) (lf 7231862345302922264590) (lf 58829979623499) (lf 58829979623499)) (lf 2023543) (lf 3506559)) (node (node (lf 11879653541) (lf 9372063014101892137072) (lf 11879653541) (lf 11879653541)) (node (lf 1522266157712302146) (lf 134148203626522) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1153060609606975676) (lf 9297969740255699828752)) (node (node (lf 1098981675520925860) (lf 134151224066074) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16980353237) (lf 1107975676206350372) (lf 16980353237) (lf 16980353237)) (lf 3326235) (lf 9371783744745506291740))) (node (node (node (lf 927837191354318991) (lf 9371783751342576058408) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548473) (lf 141303619682412) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 1044946171472969802) (lf 68727060930637) (lf 68727060930637)) (lf 3260771)) (node (node (lf 270367) (lf 9298077849736501100602) (lf 270367) (lf 270367)) (node (lf 42336231399437) (lf 78070828908558) (lf 42336231399437) (lf 42336231399437)) (lf 1144050661371592886) (lf 1116987273641484332)) (node (node (lf 846773498580074636) (lf 738678858970333196) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7986667603) (lf 127550328815642) (lf 7986667603) (lf 7986667603)) (lf 1056893) (lf 7600770210677578252312)) (node (node (lf 3825639449) (lf 1125990077601628196) (lf 3825639449) (lf 3825639449)) (node (lf 17114587351) (lf 909818389697478694) (lf 17114587351) (lf 17114587351)) (lf 3326247) (lf 9372062967922403770396)))) (node (node (node (node (lf 11275534480) (lf 7527091324072197799966) (lf 11275534480) (lf 11275534480)) (node (lf 11585104751533025091634) (lf 10805198898) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 2105561) (lf 1044942872669356082) (lf 2105561) (lf 2105561)) (lf 3408193)) (node (node (lf 116560313417880) (lf 9371873825534146887724) (lf 116560313417880) (lf 116560313417880)) (node (lf 11953868503918561476612) (lf 8560036924712169029644) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 111225898279994892218925104) (lf 3211639)) (node (node (lf 125906229502117) (lf 8043735291414593568844) (lf 125906229502117) (lf 125906229502117)) (node (lf 1504253957957607438) (lf 1098956382189486094) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 69827243630683) (lf 1135023662652096579)) (node (node (lf 3288703017) (lf 1044923633766301710) (lf 3288703017) (lf 3288703017)) (node (lf 67626206978075) (lf 9224119724561060380708) (lf 67626206978075) (lf 67626206978075)) (lf 3449251) (lf 7600770212876601507868))) (node (node (node (lf 42334217707533) (lf 9371783745845017919518) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107357) (lf 1157560357318737988) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 1108013059601662002) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 50031738724379) (lf 8043618184630142189620) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399365) (lf 1098955282677645324) (lf 14027399365) (lf 14027399365)) (lf 134706483601589) (lf 3309947)) (node (node (lf 26940786663461) (lf 9372081013107238862932) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448525) (lf 909818389160312858) (lf 14027448525) (lf 14027448525)) (lf 68727732084845) (lf 9371648630159615164432)) (node (node (lf 1378133375436873762) (lf 107756703195162) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 137453719216330) (lf 909817291930681380) (lf 137453719216330) (lf 137453719216330)) (lf 3277079) (lf 8043591149838238384156))) (node (node (node (lf 25840603766799) (lf 9371927861033094037534) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325087) (lf 17247862866) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621449384) (lf 9003056050843736145988) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391835)) (node (node (lf 6375596059) (lf 9371900852629469298742) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918146) (lf 9002749776382260445198) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 69826975031351) (lf 927820693310300176)) (node (node (lf 12550791341) (lf 10805583898) (lf 12550791341) (lf 12550791341)) (node (lf 51132995625029) (lf 107757643005978) (lf 51132995625029) (lf 51132995625029)) (lf 14093889002893577470046) (lf 8043699229632225706000)) (node (node (lf 4228309043) (lf 137449758998554) (lf 4228309043) (lf 4228309043)) (node (lf 6376087631) (lf 909818389160411174) (lf 6376087631) (lf 6376087631)) (lf 3473693) (lf 9150503880653881835548))) (node (node (node (lf 82209907429036952849072140) (lf 9371927866530652176424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 141304022384748) (lf 1515681) (lf 1515681)) (node (lf 13429734148749316948012) (lf 9224471026222716846154) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3211625)) (node (node (lf 1319071) (lf 8043744288718243676218) (lf 1319071) (lf 1319071)) (node (lf 44535388872717) (lf 882783597793673230) (lf 44535388872717) (lf 44535388872717)) (lf 66528440393785) (lf 837769590745808950)) (node (node (lf 1360121175547961358) (lf 1157536164304470028) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5973401685) (lf 127550597431322) (lf 5973401685) (lf 5973401685)) (lf 2105597) (lf 9297870665461944008728)) (node (node (lf 8120639513) (lf 882796790993436705) (lf 8120639513) (lf 8120639513)) (node (lf 778329) (lf 9076707902657212792870) (lf 778329) (lf 778329)) (lf 3391789) (lf 6862963501421172195358))))) (node (node (node (node (node (lf 548869) (lf 7600842271570151194654) (lf 548869) (lf 548869)) (node (lf 12416622761) (lf 1157536166049300518) (lf 12416622761) (lf 12416622761)) (node (lf 1056857) (lf 1107976775717765158) (lf 1056857) (lf 1056857)) (lf 3195187)) (node (node (lf 7674638256168252850316) (lf 9371756731943835041836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9445588753034933305504) (lf 6124958620587021942796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114456239) (lf 134148204101714) (lf 17114456239) (lf 17114456239)) (lf 3260781)) (node (node (lf 319523) (lf 9298239979323086733370) (lf 319523) (lf 319523)) (node (lf 121509793849541) (lf 8560199055398266290190) (lf 121509793849541) (lf 121509793849541)) (lf 113643749955257345633878072) (lf 927853678659469347)) (node (node (lf 12819226791) (lf 1157559254048997388) (lf 12819226791) (lf 12819226791)) (node (lf 5973385241) (lf 137447141638170) (lf 5973385241) (lf 5973385241)) (lf 3195139) (lf 8043618169236979400728))) (node (node (node (lf 1006739467) (lf 9297978755151535980574) (lf 1006739467) (lf 1006739467)) (node (lf 1548349) (lf 134151224066098) (lf 1548349) (lf 1548349)) (node (lf 876579) (lf 1044946171204288562) (lf 876579) (lf 876579)) (lf 3547567)) (node (node (lf 152835740385304) (lf 9371927868729675431980) (lf 152835740385304) (lf 152835740385304)) (node (lf 125358017413317) (lf 76971317280780) (lf 125358017413317) (lf 125358017413317)) (lf 16846348531) (lf 3408249)) (node (node (lf 1368103) (lf 9298140910026889052236) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 90163309215770) (lf 13893197967) (lf 13893197967)) (lf 13946297033705294348346) (lf 1135039055815114819)) (node (node (lf 11879702701) (lf 1157559254183215118) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694859) (lf 90167201644580) (lf 67626072694859) (lf 67626072694859)) (lf 3178765) (lf 9150296715071022415900))) (node (node (node (lf 112711552868493) (lf 9371864810638310735902) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341815) (lf 111061479817290) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098088) (lf 8560199085085080240196) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342667)) (node (node (lf 10404368998033204142090) (lf 9298140896832749518900) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15638143177) (lf 78068681228302) (lf 15638143177) (lf 15638143177)) (lf 139104664461525) (lf 3506557)) (node (node (lf 10920940896786848227364) (lf 9372081014206750490710) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027432081) (lf 1107976775717404698) (lf 14027432081) (lf 14027432081)) (lf 68727329366109) (lf 8043492064049366286352)) (node (node (lf 64325524299827) (lf 141300800765978) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369941) (lf 90167201906724) (lf 8389369941) (lf 8389369941)) (lf 3473689) (lf 9371765730346996776988))) (node (node (node (lf 9961448981879765196810) (lf 9372080983420424912926) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1056831) (lf 141302814310504) (lf 1056831) (lf 1056831)) (node (lf 7315742795) (lf 9076897070334237114436) (lf 7315742795) (lf 7315742795)) (lf 3473761)) (node (node (lf 86441664369572614550798350) (lf 9372026953419035902006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13826097355) (lf 8560036925811680657422) (lf 13826097355) (lf 13826097355)) (lf 140204444672215) (lf 1080949679992365084)) (node (node (lf 59926403915789) (lf 141303619682337) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804037) (lf 1126007667169984538) (lf 14832804037) (lf 14832804037)) (lf 17114816759) (lf 9372080975723843518480)) (node (node (lf 135802505322663) (lf 909817295487451172) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604047) (lf 7453367402570055188518) (lf 8523604047) (lf 8523604047)) (lf 3260709) (lf 9371900838335818137628)))) (node (node (node (node (lf 2483134469) (lf 9297942726354516951070) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 141298385125414) (lf 1531963) (lf 1531963)) (node (lf 2105567) (lf 1098969576329019430) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 1482909) (lf 9371783753541599313964) (lf 1482909) (lf 1482909)) (node (lf 1613893) (lf 882782497342177292) (lf 1613893) (lf 1613893)) (node (lf 17047339182) (lf 1108019656671527020) (lf 17047339182) (lf 17047339182)) (lf 3457393)) (node (node (lf 29139809902597) (lf 9150503904843137646664) (lf 29139809902597) (lf 29139809902597)) (node (lf 990906280989769924) (lf 9224281842053018107918) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854497302812229816) (lf 1117004865827602499)) (node (node (lf 1564847) (lf 1157516373229092878) (lf 1564847) (lf 1564847)) (node (lf 14564384981) (lf 747687701452734500) (lf 14564384981) (lf 14564384981)) (lf 3260675) (lf 9372080980121890029592))) (node (node (node (lf 5033287691) (lf 7600896314765679738910) (lf 5033287691) (lf 5033287691)) (node (lf 4094074909) (lf 909834887673495620) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 1126010965704917042) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 1253401) (lf 9372080991117006307372) (lf 1253401) (lf 1253401)) (node (lf 14362984648) (lf 909804096046317580) (lf 14362984648) (lf 14362984648)) (lf 66528305913909) (lf 3506553)) (node (node (lf 1324087980348203042) (lf 9298276018015710412876) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436465225) (lf 1044925280483049498) (lf 5436465225) (lf 5436465225)) (lf 140204578660539) (lf 1144050653250650147)) (node (node (lf 11879686289) (lf 1157562552718147598) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 882795692421578788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293455) (lf 9371702679952213475356))) (node (node (node (lf 112161729937549) (lf 9298086841542593069086) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228309023) (lf 1107996569813041226) (lf 4228309023) (lf 4228309023)) (node (lf 136904835899561) (lf 9224281871739832057924) (lf 136904835899561) (lf 136904835899561)) (lf 3227987)) (node (node (lf 10478164998020239958042) (lf 9297996782744185028662) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15638012101) (lf 1107963581577773070) (lf 15638012101) (lf 15638012101)) (lf 9298276040563618382004) (lf 3408255)) (node (node (lf 128104447402149) (lf 9298276025712291807322) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 5503336474) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672121417788) (lf 9371657637358869921808)) (node (node (lf 12416622757) (lf 141302814277658) (lf 12416622757) (lf 12416622757)) (node (lf 14832853197) (lf 1044925280752042020) (lf 14832853197) (lf 14832853197)) (lf 3244315) (lf 8855274910680699322396))) (node (node (node (lf 95668115996815) (lf 9371765736944066543656) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 1157562558757945448) (lf 1564857) (lf 1564857)) (node (lf 68726792478797) (lf 1098989367538106442) (lf 68726792478797) (lf 68726792478797)) (lf 3162467)) (node (node (lf 999903581619609742) (lf 8043681238323460374586) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 44535388921925) (lf 9224119712466432475150) (lf 44535388921925) (lf 44535388921925)) (lf 135805995245751) (lf 927836086473162787)) (node (node (lf 12684992677) (lf 725157614727577612) (lf 12684992677) (lf 12684992677)) (node (lf 5973401683) (lf 1098989367538040858) (lf 5973401683) (lf 5973401683)) (lf 9445881521099733975230) (lf 9371648634557661675544)) (node (node (lf 135252279746726) (lf 141298250907684) (lf 135252279746726) (lf 135252279746726)) (node (lf 14967070927) (lf 9002893904764476096550) (lf 14967070927) (lf 14967070927)) (lf 3211559) (lf 9298140883638609985564)))) (node (node (node (node (lf 13490135185) (lf 8043591150937750011934) (lf 13490135185) (lf 13490135185)) (node (lf 67624193450035) (lf 107762944606258) (lf 67624193450035) (lf 67624193450035)) (node (lf 2105565) (lf 9224480013630762303526) (lf 2105565) (lf 2105565)) (lf 3506491)) (node (node (lf 14295474329) (lf 9150503889449974857772) (lf 14295474329) (lf 14295474329)) (node (lf 11953868503918762827842) (lf 7231871351402665394188) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 62129722499121) (lf 3178869)) (node (node (lf 10773132750418740527108) (lf 9372026963314640552008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 990904631520952460) (lf 1107963581578231822) (lf 990904631520952460) (lf 990904631520952460)) (lf 69827377979483) (lf 1080977167783411747)) (node (node (lf 3288719405) (lf 909815644944941070) (lf 3288719405) (lf 3288719405)) (node (lf 16711885001) (lf 747687705345048612) (lf 16711885001) (lf 16711885001)) (lf 3326211) (lf 6641539521041959993372))) (node (node (node (lf 42332338626565) (lf 8855274911780210950174) (lf 42332338626565) (lf 42332338626565)) (node (lf 8389107741) (lf 107762944933956) (lf 8389107741) (lf 8389107741)) (node (lf 16443547813) (lf 135247849734194) (lf 16443547813) (lf 16443547813)) (lf 3457353)) (node (node (lf 32437673631771) (lf 9372026949020989390894) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 9224281840953506480140) (lf 1646665) (lf 1646665)) (lf 1675407238955171892) (lf 3219847)) (node (node (lf 12215189671) (lf 9372081009808703979598) (lf 12215189671) (lf 12215189671)) (node (lf 7583965257) (lf 1125990074983677978) (lf 7583965257) (lf 7583965257)) (lf 1135045111048782010) (lf 6862891436130552741904)) (node (node (lf 11289668611578937106466) (lf 141298384551962) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 122060556427466) (lf 9224254832549881741348) (lf 122060556427466) (lf 122060556427466)) (lf 3490065) (lf 6862972507520915324956))) (node (node (node (lf 1171471) (lf 8855419026968287068190) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 127554154201170) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 1107993268392181828) (lf 132506789159081) (lf 132506789159081)) (lf 3391829)) (node (node (lf 990895282853224588) (lf 9371846809433940754486) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 50032947060747) (lf 7453223274187839537166) (lf 50032947060747) (lf 50032947060747)) (lf 69827109511255) (lf 3539327)) (node (node (lf 12416524453) (lf 9372081028500401651824) (lf 12416524453) (lf 12416524453)) (node (lf 1522266157846519874) (lf 135247849472026) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1153060609606779068) (lf 9371765723749927010320)) (node (node (lf 1499191) (lf 141303619682330) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 1125990074984267812) (lf 16980353229) (lf 16980353229)) (lf 3375389) (lf 8043681221830785957916))) (node (node (node (lf 113261375897743) (lf 9371864816135868874792) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548465) (lf 135250735710316) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 9003056054142271029322) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 270365) (lf 9371864826031473524794) (lf 270365) (lf 270365)) (node (lf 59929625469003) (lf 78072573739022) (lf 59929625469003) (lf 59929625469003)) (lf 1144050111280234678) (lf 1135001672419213347)) (node (node (lf 1433647) (lf 1157515273583230988) (lf 1433647) (lf 1433647)) (node (lf 16577667287) (lf 7248429082) (lf 16577667287) (lf 16577667287)) (lf 1056889) (lf 8043492068447412797464)) (node (node (lf 8120639541) (lf 1157562554194542628) (lf 8120639541) (lf 8120639541)) (node (lf 14967038111) (lf 8560199068592405823526) (lf 14967038111) (lf 14967038111)) (lf 3424553) (lf 9372080982320913285148)))) (node (node (node (node (lf 13423018128) (lf 7896026205547059920926) (lf 13423018128) (lf 13423018128)) (node (lf 11585104751533025091610) (lf 17247649842) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777825) (lf 107759387836466) (lf 1777825) (lf 1777825)) (lf 3440961)) (node (node (lf 3691241497) (lf 8043735273822407524396) (lf 3691241497) (lf 3691241497)) (node (lf 117111747322053) (lf 747674511205515276) (lf 117111747322053) (lf 117111747322053)) (lf 16174948529) (lf 3252619)) (node (node (lf 98967590600869) (lf 9371900864724097204300) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027448523) (lf 1107963581578444814) (lf 14027448523) (lf 14027448523)) (lf 69827243499579) (lf 1080983764853276707)) (node (node (lf 7583703085) (lf 1157552657113350158) (lf 7583703085) (lf 7583703085)) (node (lf 52232909905995) (lf 882795691481907236) (lf 52232909905995) (lf 52232909905995)) (lf 3482023) (lf 7822131141761518780444))) (node (node (node (lf 42333143932933) (lf 7822320294045380313118) (lf 42333143932933) (lf 42333143932933)) (node (lf 16980091067) (lf 1157562556342026308) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 134148204101682) (lf 66528037642313) (lf 66528037642313)) (lf 3195211)) (node (node (lf 50029859659787) (lf 9297996781644673400884) (lf 50029859659787) (lf 50029859659787)) (node (lf 14564270277) (lf 1098955282677858316) (lf 14564270277) (lf 14564270277)) (lf 139104933028069) (lf 3391869)) (node (node (lf 57727112241189) (lf 8855419057754612645974) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 91264968343578) (lf 14027448521) (lf 14027448521)) (lf 68727732084829) (lf 6346391609265000529936)) (node (node (lf 1482805) (lf 107762944606234) (lf 1482805) (lf 1482805)) (node (lf 137453853434058) (lf 9002920925262728740900) (lf 137453853434058) (lf 137453853434058)) (lf 3293463) (lf 9297969746852769595420))) (node (node (node (lf 43432789811215) (lf 9150666011339979096094) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325179) (lf 134151224066130) (lf 17114325179) (lf 17114325179)) (node (lf 1080992018976014504) (lf 9076843027138708570180) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3318163)) (node (node (lf 52228882915343) (lf 8043744286519220420662) (lf 52228882915343) (lf 52228882915343)) (node (lf 99740291179273090748661770) (lf 747675606824828942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1684415537923154006) (lf 981863889644052496)) (node (node (lf 1425580) (lf 141300800765985) (lf 1425580) (lf 1425580)) (node (lf 64327135158341) (lf 1044942872669356058) (lf 64327135158341) (lf 64327135158341)) (lf 14093889002893577470014) (lf 9298077826646756917264)) (node (node (lf 3691405351) (lf 141304022384666) (lf 3691405351) (lf 3691405351)) (node (lf 8523604059) (lf 91264968441894) (lf 8523604059) (lf 8523604059)) (lf 3490077) (lf 9298077833243826683932))) (node (node (node (lf 10035389090458612408334) (lf 9298239969427482083368) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 2105529) (lf 1108019659557224564) (lf 2105529) (lf 2105529)) (node (lf 13429788191944845393964) (lf 9224480033421971603530) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3309929)) (node (node (lf 1319069) (lf 8855419042361449857082) (lf 1319069) (lf 1319069)) (node (lf 59929625468997) (lf 8560172033800502018062) (lf 59929625468997) (lf 59929625468997)) (lf 66528305946681) (lf 1135007169977434147)) (node (node (lf 11879702695) (lf 1157552656979132428) (lf 11879702695) (lf 11879702695)) (node (lf 5973401673) (lf 1099005860212703258) (lf 5973401673) (lf 5973401673)) (lf 2105593) (lf 9371657641756916432920)) (node (node (lf 12416639157) (lf 882796797234806822) (lf 12416639157) (lf 12416639157)) (node (lf 778321) (lf 9224281855247157641254) (lf 778321) (lf 778321)) (lf 3359023) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 286731) (lf 8043564129339985739806) (lf 286731) (lf 286731)) (node (lf 16711622837) (lf 91270270304294) (lf 16711622837) (lf 16711622837)) (node (lf 106390194915959185433296928) (lf 1125991174495682598) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227955)) (node (node (lf 1286297) (lf 9150404810258172526636) (lf 1286297) (lf 1286297)) (node (lf 565315) (lf 7453124193896525578252) (lf 565315) (lf 565315)) (node (lf 17047617742) (lf 137447141638226) (lf 17047617742) (lf 17047617742)) (lf 3309933)) (node (node (lf 417827) (lf 9372026955618059157562) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 909805197302775822) (lf 112713566560397) (lf 112713566560397)) (lf 136905775554793) (lf 981896874993221667)) (node (node (lf 11745419407) (lf 1157562552583929868) (lf 11745419407) (lf 11745419407)) (node (lf 8120901705) (lf 1108019656671526938) (lf 8120901705) (lf 8120901705)) (lf 3219847) (lf 9371864807339775852568))) (node (node (node (lf 1812045835) (lf 9371765731446508404766) (lf 1812045835) (lf 1812045835)) (node (lf 4094124085) (lf 141303619682354) (lf 4094124085) (lf 4094124085)) (node (lf 194620672196642) (lf 111057922768946) (lf 194620672196642) (lf 194620672196642)) (lf 3178821)) (node (node (lf 152837887868952) (lf 9372026947921477763116) (lf 152837887868952) (lf 152837887868952)) (node (lf 125358554284229) (lf 76973062111244) (lf 125358554284229) (lf 125358554284229)) (lf 2007157) (lf 3424633)) (node (node (lf 10846928735012546469922) (lf 9371927886321861476428) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13893197967) (lf 882795691481792538) (lf 13893197967) (lf 13893197967)) (lf 13946306040904549089338) (lf 1144046255204073507)) (node (node (lf 11879702697) (lf 1107974028549603342) (lf 11879702697) (lf 11879702697)) (node (lf 50033349713947) (lf 1098968476816916516) (lf 50033349713947) (lf 50033349713947)) (lf 3162383) (lf 9297870667660967264284))) (node (node (node (lf 112711552966797) (lf 8043708244528061857822) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341807) (lf 141300801044554) (lf 4228341807) (lf 4228341807)) (node (lf 1621357445551554600) (lf 909834884116725828) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359055)) (node (node (lf 10404369013426501148682) (lf 9372026952319524274228) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1777865) (lf 78070828711950) (lf 1777865) (lf 1777865)) (lf 139104664461493) (lf 3539325)) (node (node (lf 97318121824421) (lf 9150666044325327929434) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948553) (lf 1125991174495322138) (lf 16174948553) (lf 16174948553)) (lf 68727329366077) (lf 8855148803294062952464)) (node (node (lf 64324987412517) (lf 10805198874) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 1098968476817178660) (lf 6241820701) (lf 6241820701)) (lf 3490073) (lf 7600896313666168111132))) (node (node (node (lf 9961593097067841052682) (lf 7379517376979811090472) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 466993) (lf 1157559260223012968) (lf 466993) (lf 466993)) (node (lf 8255266891) (lf 9224471022924181962820) (lf 8255266891) (lf 8255266891)) (lf 3490145)) (node (node (lf 104464343359630) (lf 9298276005921082507318) (lf 104464343359630) (lf 104464343359630)) (node (lf 14631403723) (lf 747675610717143054) (lf 14631403723) (lf 14631403723)) (lf 140204444672183) (lf 1134992876326117404)) (node (node (lf 11068316686594672459788) (lf 141303753916449) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16443416773) (lf 111056177938458) (lf 16443416773) (lf 16443416773)) (lf 17114816735) (lf 5829873772398985314328)) (node (node (lf 104465954168998) (lf 1157536165915082788) (lf 104465954168998) (lf 104465954168998)) (node (lf 6375989279) (lf 882796791933206566) (lf 6375989279) (lf 6375989279)) (lf 3309861) (lf 8043744272225569259548)))) (node (node (node (node (lf 4630618117) (lf 6862999530218191224862) (lf 4630618117) (lf 4630618117)) (node (lf 33539064487963) (lf 1157559255793827878) (lf 33539064487963) (lf 33539064487963)) (node (lf 1826977) (lf 1107976775717978150) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 1745053) (lf 9150485875051465343020) (lf 1745053) (lf 1745053)) (node (lf 46734412161093) (lf 76973061914636) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974385) (lf 1126034055449444460) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 10773132750418941878306) (lf 9371864833728054919240) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8117504253868195217548) (lf 1044913185855520782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445854497302006923448) (lf 1135019264605519907)) (node (node (lf 1433743) (lf 141296774037518) (lf 1433743) (lf 1433743)) (node (lf 14564384969) (lf 7231871364596804927524) (lf 14564384969) (lf 14564384969)) (lf 3285391) (lf 6198817663272125448220))) (node (node (node (lf 5033385995) (lf 7822257243650597011486) (lf 5033385995) (lf 5033385995)) (node (lf 8389107765) (lf 1157536168062566468) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 127550328815666) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 1261056277933719577) (lf 8043618181331607306286) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1687752) (lf 909804097791148044) (lf 1687752) (lf 1687752)) (lf 68727329169461) (lf 3539321)) (node (node (lf 100617059377319) (lf 9372062994310682837068) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 90167201529882) (lf 5436465169) (lf 5436465169)) (lf 1144052860663513306) (lf 9371630615761105649680)) (node (node (lf 16174686381) (lf 90170758299674) (lf 16174686381) (lf 16174686381)) (node (lf 138003542139083) (lf 8560172045895129923620) (lf 138003542139083) (lf 138003542139083)) (lf 3408145) (lf 7527046286976412385308))) (node (node (node (lf 918828892453732493) (lf 8043735266125826129950) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341879) (lf 1157560357721391178) (lf 8523341879) (lf 8523341879)) (node (lf 128108474212521) (lf 1044942872669470788) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 85837127663781805736280076) (lf 9371783759039157452854) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 6125057700878335901710) (lf 1663051) (lf 1663051)) (lf 9298262528114529304756) (lf 3441023)) (node (node (lf 128105521160359) (lf 9372063002007264231514) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470404365078758056002) (lf 127550328553498) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 114852675792886373586534460) (lf 9297915697060171284496)) (node (node (lf 12685058213) (lf 10805411866) (lf 12685058213) (lf 12685058213)) (node (lf 16980353243) (lf 9003056033251550101540) (lf 16980353243) (lf 16980353243)) (lf 3277083) (lf 9150422815860589019164))) (node (node (node (lf 113260302041231) (lf 8043618178033072422952) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564833) (lf 134151224066156) (lf 1564833) (lf 1564833)) (node (lf 68726792478765) (lf 1107996566927065162) (lf 68726792478765) (lf 68726792478765)) (lf 3195235)) (node (node (lf 999903581619609742) (lf 8043699252721969889338) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928820162635) (lf 882783596854001678) (lf 59928820162635) (lf 59928820162635)) (lf 1144050661371822294) (lf 981879282806915107)) (node (node (lf 11611185293) (lf 88520081489932) (lf 11611185293) (lf 11611185293)) (node (lf 7986683991) (lf 1107996566926999578) (lf 7986683991) (lf 7986683991)) (lf 2105473) (lf 6420178589958019465240)) (node (node (lf 135252682399910) (lf 1157559255659610148) (lf 135252682399910) (lf 135252682399910)) (node (lf 14967070879) (lf 9076680881059448520742) (lf 14967070879) (lf 14967070879)) (lf 3260711) (lf 9371927859933582409756)))) (node (node (node (node (lf 13490266257) (lf 6863008537417445982238) (lf 13490266257) (lf 13490266257)) (node (lf 67624193450011) (lf 111061479538738) (lf 67624193450011) (lf 67624193450011)) (node (lf 1810593) (lf 909834881834975282) (lf 1810593) (lf 1810593)) (lf 3350935)) (node (node (lf 14295670937) (lf 9298077842039919706156) (lf 14295670937) (lf 14295670937)) (node (lf 11953832472922519257092) (lf 7453232280287582666764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13577380161132188794928) (lf 3277173)) (node (node (lf 99517413531813) (lf 9298276015816687157320) (lf 99517413531813) (lf 99517413531813)) (node (lf 990906280989720716) (lf 1125977980356149262) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827377979451) (lf 1135020364117164067)) (node (node (lf 3288719401) (lf 88520216166414) (lf 3288719401) (lf 3288719401)) (node (lf 16711884953) (lf 9002758795676143108132) (lf 16711884953) (lf 16711884953)) (lf 3350935) (lf 6862900449926877265948))) (node (node (node (lf 24740957921293) (lf 9150422816960100646942) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107381) (lf 141300398391364) (lf 12685107381) (lf 12685107381)) (node (lf 15369543845) (lf 137447141425202) (lf 15369543845) (lf 15369543845)) (lf 3490121)) (node (node (lf 50029859676187) (lf 9372080992216517935150) (lf 50029859676187) (lf 50029859676187)) (node (lf 1477237858288402505) (lf 1044912086343893004) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 139104664576213) (lf 3244411)) (node (node (lf 12215238823) (lf 9371927890719907987540) (lf 12215238823) (lf 12215238823)) (node (lf 5436416017) (lf 91262820859930) (lf 5436416017) (lf 5436416017)) (lf 1144052310303523002) (lf 7526974222785304559632)) (node (node (lf 1378131176279400482) (lf 10804936730) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 137453853442267) (lf 909817290185850916) (lf 137453853442267) (lf 137453853442267)) (lf 3522833) (lf 8043564128240474112028))) (node (node (node (lf 25839664226315) (lf 9150566932148176764958) (lf 25839664226315) (lf 25839664226315)) (node (lf 12819325111) (lf 141302814277714) (lf 12819325111) (lf 12819325111)) (node (lf 136904835670185) (lf 1126007667170099268) (lf 136904835670185) (lf 136904835670185)) (lf 3424597)) (node (node (lf 2080595983) (lf 9150503894947532996662) (lf 2080595983) (lf 2080595983)) (node (lf 58829040082955) (lf 738668409717555214) (lf 58829040082955) (lf 58829040082955)) (lf 69827109511223) (lf 711647908310794256)) (node (node (lf 15637749925) (lf 9372081032898448162936) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 137447141163034) (lf 1744981) (lf 1744981)) (lf 1153060609204125884) (lf 7527109330774125920272)) (node (node (lf 3825655859) (lf 135250735710234) (lf 3825655859) (lf 3825655859)) (node (lf 14832738461) (lf 9076897052742051069988) (lf 14832738461) (lf 14832738461)) (lf 3391773) (lf 9371846795140289593372))) (node (node (node (lf 1187857) (lf 9298086847040151207976) (lf 1187857) (lf 1187857)) (node (lf 1548449) (lf 141303753916524) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 1098989367538319434) (lf 62129722466349) (lf 62129722466349)) (lf 3342691)) (node (node (lf 270361) (lf 8043708259921224646714) (lf 270361) (lf 270361)) (node (lf 59928551710733) (lf 1098956382189010958) (lf 59928551710733) (lf 59928551710733)) (lf 66528440393833) (lf 1144008871808172067)) (node (node (lf 26941189316623) (lf 882794047046451212) (lf 26941189316623) (lf 26941189316623)) (node (lf 16577716439) (lf 134148203888666) (lf 16577716439) (lf 16577716439)) (lf 1056881) (lf 8855148807692109463576)) (node (node (lf 3825541145) (lf 91270270042150) (lf 3825541145) (lf 3825541145)) (node (lf 17114587343) (lf 909818391442309158) (lf 17114587343) (lf 17114587343)) (lf 3457321) (lf 6862945487022662680606)))) (node (node (node (node (lf 13423149200) (lf 8043600158137004769310) (lf 13423149200) (lf 13423149200)) (node (lf 16845873339) (lf 141302814277682) (lf 16845873339) (lf 16845873339)) (node (lf 2105553) (lf 1098986069003108402) (lf 2105553) (lf 2105553)) (lf 3473729)) (node (node (lf 5838725145) (lf 9371900847131911159852) (lf 5838725145) (lf 5838725145)) (node (lf 125907840344261) (lf 9002758782482003574796) (lf 125907840344261) (lf 125907840344261)) (lf 1153054011328954544) (lf 3277175)) (node (node (lf 125355869667493) (lf 9371909871923351961676) (lf 125355869667493) (lf 125355869667493)) (node (lf 1712335) (lf 1125977980356362254) (lf 1712335) (lf 1712335)) (lf 67627146502203) (lf 1117012562409111587)) (node (node (lf 3288670225) (lf 88520216379406) (lf 3288670225) (lf 3288670225)) (node (lf 67626341195859) (lf 909817289648783396) (lf 67626341195859) (lf 67626341195859)) (lf 3514795) (lf 7895918118056491204636))) (node (node (node (lf 81000834017453136196747268) (lf 8043681222930297585694) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685058221) (lf 111061479604298) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 135247849947186) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 50031738740763) (lf 9371864822732938641460) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638012101) (lf 1125976880844734476) (lf 15638012101) (lf 15638012101)) (lf 139104933028053) (lf 3416479)) (node (node (lf 57727649128487) (lf 9150666042126304673878) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948559) (lf 1044926379994693658) (lf 16174948559) (lf 16174948559)) (lf 68727732084797) (lf 6420178585559972954128)) (node (node (lf 31339638579237) (lf 111055640731674) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241869909) (lf 9076707901557701165092) (lf 6241869909) (lf 6241869909)) (lf 3326231) (lf 6863008536317934354460))) (node (node (node (lf 43433863553039) (lf 9298239963929923944478) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 141303619682386) (lf 12819292335) (lf 12819292335)) (node (lf 1117020815994978472) (lf 9224416979728653418564) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375457)) (node (node (lf 4228112399) (lf 9298140897932261146678) (lf 4228112399) (lf 4228112399)) (node (lf 99740291233316286277107722) (lf 7231871352502177021966) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1684415537923153974) (lf 1080943082922598416)) (node (node (lf 1523884) (lf 17247649825) (lf 1523884) (lf 1523884)) (node (lf 12544308438262711230546) (lf 107759387836442) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 115457138711704186634616894) (lf 9371864802941729341456)) (node (node (lf 65424633258023) (lf 90170758414372) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087583) (lf 91266713272358) (lf 6376087583) (lf 6376087583)) (lf 3490079) (lf 9371864809538799108124))) (node (node (node (lf 10035389090458612408332) (lf 9372026945722454507560) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1450145) (lf 1157560360539963508) (lf 1450145) (lf 1450145)) (node (lf 17114734799) (lf 127550597431378) (lf 17114734799) (lf 17114734799)) (lf 3342697)) (node (node (lf 1319065) (lf 9150566947541339553850) (lf 1319065) (lf 1319065)) (node (lf 59928551661581) (lf 882783599538503694) (lf 59928551661581) (lf 59928551661581)) (lf 113643749955258445950943288) (lf 1135007169977540662)) (node (node (lf 11879702671) (lf 88520082161676) (lf 11879702671) (lf 11879702671)) (node (lf 8120901719) (lf 1126027458379579418) (lf 8120901719) (lf 8120901719)) (lf 2105585) (lf 9371720692151699734552)) (node (node (lf 12416639145) (lf 882796795087323174) (lf 12416639145) (lf 12416639145)) (node (lf 761945) (lf 1044926379995054118) (lf 761945) (lf 761945)) (lf 3440943) (lf 8043555122140730982430))))))
set_option maxRecDepth 524288 in
private def p23158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c46c8317006215f4474843d14ca11d44448045008e1d543e28d3b03f607d43c180891171358e2bf857d1ac310b422c428f88e60a3c51b4d5d88660aa206ec57b0af223ac11a83c90afe239419c81a301f215f4474856f0506037269dc57b0af223ac11a83c90afe239419c81a301f215f4474856f050612a41c180dd8a0a1a9435385990b36175c2d88663019e01ec20380dd00aa34ec4134d15831204da467c5790afe23942be88e91aba10fc436857b11d615bc6b08019002e1e0c3aa80f70672233c46c84731a2a00c403f85b50b3e1a4424b4d158af215fc472857b11d611cc4c080391ad5233e2bc857f11ca15f44748d5d087e21b400b875500321e0c6b18d61083e10546b48317053a0a7c68a88cf111200dc6b5ccdf0f89233e2bc857f11ca15f4474843f10da15ec140827902e6233c08b84d09a2b15ec2bc88eb0afa23a446d84a90afe239414082791302261423a84d11a2a22226b4c5790afe239419c857d11d20e2c07b80311acf01fc6b2c5b11abf166c2e180ae9abb15e42bf88e50af623ac20f84151aca11d4239888911b235a46b38d5f062e00c402280470eaa1f1407c81a3079208d46ae85af0b32175c0684d698af215f46b188e89acf15e42be88e911b60e0c2bd88eb095215bc28286ab0b3a17dc353859b0b6215fc4728d6508e6236423a8889083e105414082791ac2357418b8173053e0b340848a67028a134408b886c9abb00c4022875501f235726b2c2c914c9358e0fc81fb10da00643c14d618342068c43680170ea9357e2bc857f11ca15ec475829d11b211cc1668a649abb0ce403f4d5b875629026acc235079214142a78d578d4a355635f86bc9aa7179c6a8c65d0c5d233e2bd857911d615f447488db0952233a2e4c5a10b91353e0e884ca9a9b14644ee4d4b879203426a4c4270c4e1acc3364cdf882a0a0c13c80d4919f15e420a828304f2233c06a87c4919f15e4206828304e2352446789d5016a337a6a4c579081a0a0c13889d51a8e03ac507882701ae04dc0c389a49a8f09e4138858b04453516144802d05b9248e2bf857d124611cc4a34d4386aa3506005864f0d12163269fcd230c3934f62fd80d09a7709c420680ec9a73101c2af86c90cbd34de30781ca9a6b10dc0904d2f88620482695c3ed1a5e34aa24fc57f068e127a699c97712f20a12698c57f093d34be1e583cd055134b630d826a9a570cf415e84229a4334841354d29894a13ba693c5a10cd5349609781e69a47166c35345fb880e175c35f866082cf09ac0b3861b0d7e17ea1ebc0fd07ae011c06a46558d7e1952333c59f0cce101a690c6190d931b2c3644d1f85c60ed22dcc6b50b7134765e583a71781346e1ca850e8d3b031c32685cd8d3a173268cc42f054d345e1b381d29a2b045c0b9497588ae14424b9c97512e60a12689c44f0855344614e83689a1f27cc4fa82849a1b03440e585d90d521842685c4a508553426216842a9a0f128c2154d05822e08fc0e94d03886e0c32680c3d50aad15a62b4848899ff07340a4812099d733ac2dc40e781f6096c0734cfd99d2193235dc001018e14942e8865d0d7533ee11a8cf499f31a742d546138d96184a67bc32305d113d62b284f48ac715c42b14cf58ae60f2413580d10c36338635f85d6999b15dc24c826b0d1a1a3c30f4ccb8c9a1ade34e86b694ff05bc0244699886a10aa323c6cb0c8d194632884b50b261a62340c6b30d0127c60e8812293b317b4094466f8cde109a4d4c5ef0b771a242dd45898b12002a4c7ccb10b9917ce00585918b2616422cbc5970be5162e092858b094a33322c5c57f0af615e42c58429090e12242978531063205d41cc820d031e26a466589b9131e172e01580d7018e01ac2e585a98d6a16a24d4c58b145215ec2bc84290a6208342bf84890c7f05d42c3458b8afe15e42c584868c0f08342c3c1dd025b04142c3812c8b173384082857f0af615e418c8cf50a6614bc10684a3091205d40ad818f199629844ec89a914ee29fc14583230056293c1d3846505c218fc2c58607037232f40de812313e1332e08281df1996331a67ac32319e133ce25184c899e3105420683b499df15fc2be84410886238a670cce1143933b62bf8579090d33ae35a864a99c30a2c4dc81050afe15e424384890632063c4c78a2300560c8c6708a1908ca32ba674c69d0c7d339e0138ce58536338e31385830b0316040054cc7820a331a670ca19074e26e266fc0eb104d163e2c78cc48bd3165c2f44cdd85160d4a66dcca70c91328e0058ca30229336632e86508ce7109c1a9867319af1a2432745ed884e17b435a866e99ab0a2c1aa81bb19a7194432e860a99a304f40954ccf820a077c65cc427197206ea666c57d0af209f413881e709e1161e2f685870c0a06ea0dac105036a332e0968cc999361812663c1df0375331633984269987180c660c6b30bc132fe65e8cb9084d32f60e381b88b4b1acc2d24c9d993a18fa65dc1b9197319cc65bc6890c1132d616f8cb3801618fc658c69d0b1101c60408070995f328417046438cba190a656c28905e20b7a655c2df1943328431f4ca98c76329e3598626994b0a242134ca38bc21acc2c04ca18b16327e3388426993b1a743384c9b8d6a17b264cc57f0af206242444c97820a04b264ac107036d0d3e145834e99270a0413e812f02b1) (ReplayFast.packedGroup 6 0xdac08d8353885e0afc152411b8afa15e4497857b1262014413e827903a622fc2558a5f06a604e44b289ef03ea08bc2bf892b023611d4020843b0e221c4c2b7841b082a28e41b48011123a04441c183c50bc2179c28285830b261a9435386490c5e16642cd8355052e1af433183350a960e7c20343538af2014413e827903a622fc2be892f0af624c425589ef10ea04342bf804108c20ad4389892b0236116c2178a39052e189c2c1866d08d21c44213411b80a215f42bc892f0af624c413e82790236074c3048a728237046c09c80410afe15f4216845a823701444f680410af21c44389857d125e15ec4988353123a12a453980dd1aba358c0de8a37056a004408d829686a7288c02889ed008215e438887130afa24bc2bd893106ae1a3451b80110536186c31381bd0956160c53986030c9210b426584a10946296c53b8a7b06a20d4c26c851903751a36028857d0af224bc2bd89310c9e22fc255836714e5193e13e82791a2d186e14d811b9aa6044a029c0510af215ec498857f12561054141828104f205cc44c811b0ebe014c06a87de8b43079c0ee8094823701442bf8579125615ec4988279050205cc44c84750082107c206828304e2021466f87df13a203ac42280b511ea351c5068151030e04ca04cc5a10b6d01062be8579125e15fc495811b10ea10fc4b081a103f209e41408051013205cc018857b126210341418271139a03ac42280d919f61f7c02080870035046e2be8579125e15fc495809900a20a0408d890f087a258419a838704f205cc018857b126215bc206828304e2186c0448091011a007448e87df01d602041e382351a7a2114070899c8c37014413c8281013205cc018868d0afa15e4497857f1256046c487843d14ce25841c3857b126215bc45f80dd045e07d428286a5011e16643ef85d71a95046e13c828100a205cc2bc80310afa24bc2bf892b002e00643af878701f2068c19c807f071607ec6b240998af215f4497857b126215fc495889908ea299421e843f121e21d400b875f00a61f7c0268cde80a315e42be892f0af624c42bf892b00a221d421f80991132047c23a843114c902660b7811a80a3046c2bc857d125e15ec498861b095612a445f891d022e0264028461b823600c4084857d0af224bc2bd89310c361d7c32787df00a20f2411a8117117e07d407a8d0c8c9f046c2bc857b126215fc49580410f89186e2bc857b126215fc495861b022e226423a81d114e5186e2bc88bf0afa15e449781f50af624c4117857f12560ce40d180f9023600c4084856f081a0a0c13881cb0c1e16642d7861b00f609ac02a80df01de211208dc1090afa15e4497857f1256046c21e843f121e21d400b875f0c9e03e44448117117e15f42bc892f03ea15ec498822f0afe24ac21f8875087a243c0e5860f0b32170400c8787071602ba444c64f0af215fc495857b12621f1644c847514e61d5621a89f08c9f15e42be892f0afe24ac08d843d121e10fc43a80170ebe15ec49884ab095222fc48e81171132014c3aa458f941a07a40ef8094823715f408d84310afe055c22d411b8afa15e4497857b126215fc4958a6508ea22642c784350236299c304c4ab117d163e2bc857f125615ec4988a6508d21c44389857d125e1f1453384ab0a7612a45368889094a295c50f8a690b1e182432781b709b20d42444c57b0af214c410684271976287a3e2c57b0afa1f146a7486d8cda109a3e2c4a70af215ec4988a6512fa0424389857d125e128c53681d10a8622fc06e836706ae07d452b856f1466003c14d81cb0c4e183c2c185990c921a941a8837f0a091e0e2138c9d05b91d5604c87de8d1b15f42bc892f0af624c425584a9117e247404c80970fbe1e1c07a83c9046a03441c581fb0d1702bc268c5d70d7e170224dc59d0d19014e064816308ea00dc0298980851f15fc2be8a6713de06760ab846081bb134421484cc812b15fc2be857b0af215bc47588e511d2233c46a8335070e10f404a878301ee07ec06e8889033a11d424d8d5f0d1503762bc828f0afa23a42bd88eb01ba12ac04888b881bb15e42be88e9012a1e0c0fd886d0afe239446788d5087a0e1c19a857b11d615bc20f841514e6141423986ab11b2167431a82b90eaa0a3418b4095851e15e42bf88e50afa23a446788d5087a0e1c2bd88eb0ade0a0413c8d3b11b6025c04a88b90f8a08bc0fa850501ba1a940b98599021234da46dc28f0af215f4474857b11b623aa69dc86d051e15e42bf88e50afa23a42bd88eb111211d453988db8956236a436c57f0afa233c6b0886c8eab00c42bc857f11ca15f447488cf11aa10f41c383350ade07ec28286a70b36037407b85b10f8a01043aa81a300fd037601885790afe23942be88e9119e235421e83870af623ac2b78d5901ba11cc3aa804511b121b6253828f0af215fc472857d11d2233c46a843d070e15ec475841f082a299423a84731112236443683170062011402387550f8a03740fd81f50f06236e04b88b890db0d9c147c5790afe23942be88e9119e235421e857b11d6236c254828f054e34642198a66851f15ec2bc88eb0afa23a446d84a90afe239446788d5087a107c20a827d051e236418b80311ad2358c53984751112011402387550f8a34ec0fc81f510da341445c4d69882a107c2bc857b11d615fc47288cf11aa)) (q (ReplayFast.packedGroup 6 0x5c3eb454f87921a34327854e8cb30b0415246578af615e40508944836f06dc1ab84c88c9f1b14308c6690bb9183e250842a8bef0b0401045a384f209c42d182230946136420f8415062e1766219842a824b04943f787d3017e1ea22d1c5a30b36136420f841519ee0c4a092c125107602dc48145a38af615e425185308b37105420683b68b330c8c17244d1853a0c5a196c57b0af222b440088a509a22232187c2c1003d072e028857d0af2242c21f8872824b02ec05a885a80a315fc2bc812500a2337c3f840518af615e42bf8955046a0f242be8953061e24e42cc80510f160e2c1964053938a0bdc4b840518b32014c2bd85790afe255411a83c901ea04942be89530ade107c20a828104f21f1404b88c7019a17642ee859b0b3e184436281cb0a9e04240b980508b33014c2bf8579082a103414182710b310c3e02985790afe1054206828304e20c3c2ccc0eb10c202dc1da894a861f15e42be857f12a60e0c2bd89550952014c11a83c901ea04942b7841f082a03342ec85dd0b36167c32b86c506c2153c146830f0082136417f898486bf0e0c196c0f503f60d7a029c2cf0afe15e4029832d12950d7e34580cc865b15e42bf8271081a0a0c075886107be02dc2bd8955046a0f2407a8279019a17542d18659075a144c28c88be80a715ec2bc857f12aa08d41e480f500a60cb43c587c5019a27542ee859f0d8a17da196c5790afe09c4206828301d621842bd841b082a027c04e8941012a0cb41db837909da14c2196c5790afe09c4206828301d6218404e809f0afa254c1c58053073215ec4aa8235079203d4393820d065a24e425480cd0bb226e42cd8cd50cae0d7a196c5790afe09c4206828301d621842bd89550afa254c2b7841b082a0e2c0fd809f013a250404a8379076e134c276851308560bec25384ab06d2231c21b864e85f708d41e4854b1aae1402029c5790afe09c4206828301d6218405a890701b615ec4aa8235079215f44a9856f083609e4111851300a624e4048808b118e1e2c25581f50716027c2a589410d7a0de42cc84d30d4a1402029c57b0af215fc4aa8235079203d4092857d12a615bc25483830a961af436086c50b32166c2cf85c10cc2195c2ee840706c21a3417d805305c624cc197832d0ec6245400b801510fe1e2c0fc80ae8bef08d41e4856f082a1034253875e8baf10dc15340518626014402041cb895607d40e5459d846a07261e480f501a104962bd85790afe25542be8953024a231c25588cf10c21e1c3c581fb071600c42b7827d04e2027404a81eb09a6140435285990bae16740e487f08b3b03dc1e4868c839315e42be857f12a61e1c3c581fb071615bc2bd8955024a231c25588cf10c2027404a827d04e207ac26985010d4a166435e860f045e09e40e48353011e275449c83c50a96144c10c88be89a302dc6a6419b8b8a059e34785f6828305bc08f412582ce22e409a8125094e05020cac0f709a105062bc857d0afe254c3c3878b071603dc2b7827d04e20652092c5790afe059c43f88b9024a15f44a987870f1607ec1c580f704fa09e40e98109015e17140b7859d114e17dc0cd814082cf15e42bf827d0e223414453827903a6042446788610f0e1e2c0b388988e2315e42bf88cf10c215f44a987870f160e2c07b856f04fa09c4253809d012a06560f584d30e21059e2bd85790afe255411988cf10c222e42be89530f0e1e2c0fd80f7006215bc09788b504a206540b348d98d52170a46ac61d04d5233e206828304e203aa45fc223120d22e62bc857f0f0e1e2c2bf8579081a0a0c13e827101d6079c4308899813a0252444c42f08b121d62bf85790911211669f826a8fbf03dc6b346a781ee1a9c2cd85b10c3a01ec06f826a8f8b15ec2bc857f12aa15f44a984a9095624e404b88c68f0f00c4141857b0af215fc4aa857d12a615bc20a840d04e2022c044808701d624e446380dd0fe221841e284a9045e259434689d50bba02dc2cf894b0d8a1d7e1db85130a9517ee2fd80ce8e2700c418b471183f6140405786ad0d3719a42e3468d846a03422d0ca27141e09f413885a08cdb167c07b85c7015d16ce2ce85b28c5f088c1da852e89a302bc26880d08c4f181430dc6b50d35163e10c8cb88b1b040c08389e089b3326426c41b7820e15f42bd8579094213bc27884cb06d607540de835119a606da2c1c58d00150dfe511827d04e207ac1bf8a7689b301042f080950b1e12842c1841b081a0de426c811a8b1f178404a80410836103430483790b1d18262be857909e1178613e827103cd164e02581728b1f046c2c184d98afe15f42bc84d886ff078404a40518afe15ec2bc805106fe25522c1ca2314ee09f4138858e89ff28ec1788a4e89b313fc239895309b2250227fc57d0af615e44ab84d912890dfe23b88ac80a315fc2bc8050823728a40ee8a1080a311cc23c88a68083046c02884a700a600c4020843b0afa15e4497857b126215bc20d840d050609c4075884501e60d4c3ef83c9046a03442eb85990d4a141427f837f09a60de448f43538afa15ec047808d01b9046e2bc857d125e07ec0fa8787011222fa028c57d0af224bc2bd893100a209f413c81d3117e12ac0fa822f008210ec2b7841b082a103452f811b123e0dfc28286a50b321af41a98369123a0f141a6854b124e144c1db411b8082) (q (ReplayFast.packedGroup 6 0xb6e14482da85c30a2417044978aee125a2efc6690bbd002e30b800a8c1b185c30645d38c2e174a2dfc6170b7d174632e85d08b7b19742de46018d1e1802319c6a90c65196e35f865a8ceb1a2434b45cf8d12173a335c6b50cf5199635986948cc71acc33c44278cea109a203c66b080d198633284068cbf198c20346218cc2101a30fc65f080d09ae310826a8b2b187c135400b8b2a002a2c2c58500150d46145835086ab0a2c1aa40e581e6039203ec0f900f91d7e0838cbc8373041c0dc412b820a04aa093c105024d04a608281288e4f15f468d41ad820206b2118c101046101ee07c807a81df0f0c077461d8af634022b6c2051a090216080808481ab03f406a40eb81f603aa2abc57b0aad14462be85108a1f15f4287450d8afa1432285c57d0a1503a607d80e881db03ec07645558af215b22a9c57b0aa915462bd855287af15ec2a8424184820f5a0a1c14304d618742fac6a90be91c4629c85348c4709ac2038d270c45186630c826a8c4b09ac31286228d970cac15946c1820a33421c1c02b07051af60ba81608bfb1b2c2fe46b9841a1a9e0b1815e8d4b061c03a469f820e3352345c187026d19de08381c7021d16b632e85ac8b8f171c509467189ee138232bc6890d3d193e34486b88377041c0dd46398c72356c4e4463987520e944e246378afa15e4028894f087e21ea31ac415081a0ee22cfc59f0a9e15ec04a859f0a2e237a304c57f0af601444a4851711f917860838cb88bbb0c641744591801616442f845c783ba28aa2c7c1070b1d170e213800b0b2219d22dbc1750259046e2db811b03c227e22d0c57f0afa15ec2d045b58afe15f42da8cef11a210fc46945b783c6046a2dac57f0afa21a4435843d10cd16ae2f6812a8b4719dc21345a192a221f422189128b3f15ec04a88cb0a2a23322a7c51d0a3200522a6c92312991366167805307561312029c05313a113164c382f714f512de3388ca4893304144ec440380ba017c4034387924a248423a88928707035c035800b196216aa1bfc0f503ee02ba199c4b7098a10aa0d6c1ad01090a3e1a083cd08450a0e2bb849884630d2404241f98af6081c260850c834308d42a6419d8812102c189419b871e0fc419e842281df03d411480bb01990346005898f018500562bc857b01de1e3400a80d10afa255c141840d04e20224464808b127603ac25685a1030e04cc009806c81df005402a857b0af215f44ab80510ade0a0c206827101ee07ec1c580af0b8e170c33486a90d5a16c4075886506fe134c281843d087e246444181a1002e1d9419c807c812f0c4c1514019830e058200ac57b0af215f44ab8051002a0064049899d087a0b0448c40938afe15f415f8888803300544c980d1134a15ec2bc841b082a066c4cc401581260b2404980150af615e42be895700a20a0c2068271051e10fc441801700321d943c680ef10ca016c02e88b7126a324c1558382812715ec2bc857d12ae014448c8335087a0e1c15b86350d1e17140ce896101261e340fd80ae812715e42bd81f9119201442be8957123210f40ce8961066a0e1c15b86330d52198c2b78283081a09c404b809301de24ec3fa886501c20f1c20341f980a215ec2bc857d12ae246421e819d12c203445338335070e0adc31a868f0b8a07d425680af1276022c3c6419d8afa15fc22c84290562118420d840d04fa09c41bc860902a2079a0cdc36906ba24ea00ac1090af615e42be895700a206740d08231002e0054441878d087e07e420080f70716066c0574231833a0b0411881a10af615e42be895700a21d94199843f110600643c681fb07161f7c018857b0af2107c20a8cdf062e1fd401c8930880307e40a24333833a0b244ce828f8af615e4141840d04e203bc43280d71399067608480d10af615e42be895700a215bc48c8335087a0e1c15b828f0c6e19a4348819d0eca068c24c419d833a15ec2bc89190506107c1408085066610dc2eb82a5008a0244091433380a215ec2bc857d12ae10f4068841b082a28cc1b4893b00a215ec2bc857d12ae10f41ae8a56833b15fc2be819c860f0c1c02542b987160ce40d180f9087a01fc15c85b70c4a18e20cac3c7032908c62bd85790afa255c0288283083e0a04201840106720ccc3b28931010a005c00a8045008600c4441878d115a1fd40fc823103290686028857b0af206840d18883002e1d92266c6690b6901ee0d1833900f50cb625084ee81a30cb406843838cae23aa196c5a309b2129c2bd85790afa255c0288283081a09c40188045008e1d943fa81a3067203ac432837f09420cb449d84cd070602243c681fb0fbd0cb61bf84d300a20ce40d1857b0af215f44ab856f0122022c464878d03ea08b41c586a70a0106de2508d0881a3129c2d180310af615e42b78415081a0a0c13c827106a6012407581b7115a1ecc11a80f5079203442ee859f0d8a152c2898223076e0cb20dbc271081a0a0c07585a3006201442bd8579036e11d4432837f094208ca1bfc57b0af2106c206827d04e20de40f5894501460252119c5790afa13c464c85e0836f09c4206828301d615f42bd857906fe27445118a5b094213c4277810703aa0dac0db87f510ca02dc05a8cd4836f08cc253857d0af615bc1bf89631446296c250828b0a9e193c21681b68c9f15f42bc87f300a2299421f843d0f5a) (ReplayFast.packedGroup 6 0x153a1bec57f083e105408380070e120b7c18682a70c820d5c66b8cdd14390cd619a810714310cd615a841f082a0cd418682a706ae18dc662894b14810cd61968a53087a0ad42bf870b198a0a9466b8a2f05620dac520857d0af60d3c64e835719e6292a196c2b50afe107c20a840d0a260cd4028839f08c6110428a853b08860df4196830d07662482196c57f0c6e0a9c25d871d084e190c196854f14950cb631b857f0e3a109c3218cc519ae0d5c196836b069e29042a7c7d305b50cb6028857f0afa15e449e84d5065a337453044bb8a2618d2221c441073e11e419a80510a2a144c2bf8415081a0ee430488a302b621d2220c3350a2615fc2bd8415081a0ecc31c8948873f0cd415a8a470512119c22085a102720e7a220ca4708ce0a2419a80510a2a1104221839e89630dac1aa44418a260df62bf857d082a10341d98946866b0cd4220837d096211cc23388751932063c0ba8ced0632254c4c689f9005a287a258c46705120e7e43a8c9902ea1264506437d866a119c144843d0a260ad421d857d0af6107c20a840d050209f4394888106fa058c1cf8477125a0c341538357076625341d28cc50cea12c452f8c990856056425d8122873f10f438f833486fb15f42bd843b11520e7c2a7892d06fa260415282f3146d1c7e289857d0af610542068a5b07660e944a6454f8af615f4454841f082a0df4189439f8afa15ec3948467051210ec1cf8543921611f21cfc2eb05e20bdc152857b0afa22a44bc837d850209f40b788da866b10f4220857d0af6107c20a8a4708c60cd4517830d050e0df4394892d08ee0bfc454897b0b4617a44f0816f13cd0df6523851308e6010428a863512450cd6523846312ba10f419a8513056a15f42bc856f083e1054206854f08ea15042a184730e3e18dc39688ab00823314153831314820ecc66b83570062011c4a787f307520e7c067835119c20df4310454f948e118c21e8513056a10ec2be857b082a103439587291102168c436860d0d020ecc4a6854f054a0bac23e81631972048c0de81b9143132e6140827d11b732640ac471f948e118c289857d082a103428a863714820ecc38f8cc519ae236c1534cb180220a6a655c13d0251220615a857d0af61684220843d110127660a5811e83df00440f7494b99ae3372484c9d9037124161448caa90e304e44a5463785160a2452041cb90e2072c2a7863690f309e4138822290e315fc2be857b10f2153c28a8905121210fc43848798af61824658843f10f2145c4374cb18afa15ec4a6851711fd137627b84dc995315fc2bc8323090d22d645a862c994b33646a8835d193a249c14c4c9d86ba0d3a649c369013518be2bd8579082a103413c82710c5d29a66aa862094af126c2ed4a3b924e1122514c3a506a9288e27689c8943f041c25b4a0f820a327a4f8c1dd0bc127be6a8829693c3004408849d999a633724e4c27d04e207aa2c8c591025527160a581328cdb19b4135426781f2198432f85b311b201f413380ae932726444c98422933b33a416e498f86e60d424c2c1d5026925f60ef812a92eb078c095496583c206ea393c2090e4d258e11f81a505092466144891892c327244e3828492af0d7425a495583be3252498c437126206c415283431a61254e144849892a3105c21080fd02020c34025494b837a04824a2c1df025623ae09c88ea9283195c2f748eb91d60482469c37311a524ee19f82ae927334842b0493599d20b7a499c8730d1924c621b849f036206bc08f492f87323372495c351124f0ad41b582b0923f0b3468c491d85e20a6a48cc58911ea33a43b14915996e160a464c31f1191244e29b852f047a155a161c2030a1909b618f82c3055d07be14b8d53022107b60f7826d03d9243e09c84988ec70ad43b1490b8d0221b2483cca7052d1fc61a8864d0c9233a465382dd0fe20a52481c2b5055d23d6671829691d706f464a44b785ba33a425b48e999fa3372472c4a31a1121a61d3886891bf078444c48db86ae3372469c1e30155234616e8ca9052d233616082a691930aec15748c7857e0aba45fc1e3192d22e632588b78b7202aa45accd706a922b62ef8614914f0afc158478385120bc43c148a5885e10aa44cc1c7192922360ea8139026922260a5811c8d7f1afc21348838c16325243fc1cf0245159e2b3848690fb12bc23e41838306051c09947638ec60aba43dc2e110e70dac18c82b290d70e9c15782b106320dac434c2e119fa1a32433cce905c1218612185568feb0d446698c948fe30ad43e9c319055d1f16175835705451eb60e38c95198604523c6c00d02211e2e25185d88f0f0d741a847658cce1b4a3b1c31905b91afe66c83508d6b33f416f46b386a2336c14d46a989461a6234bc2c100391a56247847a8d1f0b7465482948d1b0e9c1aa4689879a0eda33dc0f51a790bee2b982fa8cf303d467a4195870a06521afc3c706bd0dfe1c2837e834315cc0d0466981ea1a3232ec1ff1a49185e2be8974852b0a1c14a429b850e0a6a282c5750a09140e2ba8502819f03d406740cd81ea03322afc5710abd15862b885608ab715c42ad455d8ae2157214cc28705310a5e14382968a0315d428045498ae61522088c1030221045608181148227040c089410f8206043a03fc0f900fd02be07b80ae8a9715cc2a542dd85120b7216fc28905bd)))) (q (q (ReplayFast.packedGroup 6 0xc3414683130062005402885790ade068c19c82b9013e19842d9807e813f0f241e287d7053a1f9204ac28d006220043d48045046a0f243a680cf0572184442086c5053a152c25488508123010c120841f082a0e7c02083130062014400a84750af2024440087a9008a08d41e4874d019e01ec2d985da81230e2c0fd80f7083e10541cf8041062600c402880150ade027404f80950122011417d81a3067201ec2d885b31a46038c28084d31391038e2a385450b2a038c33042fb8af21d8451185aa8123107c20a839f00820c4c0188051002a11d417085790f6608d41e480cf0c221b142a584a90956227c04888848087107c20a839f00820c3414683130062014400a847500a615f42bd8579008e010c400877f0ea2027404f82b9012a22844488a2305560a74264889b00de227c02e84a91349090620f8415073e0104189803100a2005423a85790ade0bec120804310021dfc3a880f301ae03640fd81a300f602342668885045e09aa17dc01505c215e420a840d076a0494106862f05f612a42da812d005e107c20a839f00820c34232857910d60e9c14e89368c5f04b4017839f0b8e119420d840d09a60de4159831905ba190465b8965143a172e1b9886885f7105420683b5002a0b84096857905f60e9c2daca610b56129453142fb8fde1e240fd838b05f516ae029842a873f0b841cf8a7a8b3f19ac30d8449111a1382020c5c70081166e0818d4889b304142d544c58512327c6748cc519ae136416d42e1825a119c31c859f193204b4233857f0af221d40c7848706320b84082810713f10b86096828900a6327c2cd8ce906ae0b8416d802d05d60aa4262459f825a0a242bf8579193221d4504818f090e04144cc8319193e00b4433459b851219ca279c2e109b30c6425882b28883077464a412d993204b2140c0531a1508ce2be857904fa09c40f384f2825b2814096858b14a504b650c8a0504fa09c40f381dd012a291c23181050afe15ec2bc848902ea325c0968c9b0a2e1bfc33741cb920202d43f640538afa15e413e8271085232a402981cb149e13c464c81e68397326465480530af215fc2bd8429039614c452984d3148e118c244817504fa09c45028105143207a40ef8095192e326c33786ff0a2e1bea029c1cb00a608cc2bf85790912063c2438319195210a42bd828104fa09e4138853102be29ec4d68d0f02c6119422085b514da10bc1c38a3d1a8a004431d8cc1194e1a0408a887d053511061198a7b08ca15fc2bc84891932284c029828104fa09e41388d0f051205d446d41cb839621e2029c05302de1102119c5130b3621e464c827d04e208cc0f4811b0b3d08ce2148232898b107c20d8415081a26841788992888310a4654862f02bd0e1e2208a7a80a7014c0e5c5790af610a4297858b0a6208341cc857f091205d424383191932063c4da85cb1319014e654841f082a0c4c20683b900a6072c4c089d114f600a423383ab0e0e24120e5c053082a103465483b9083e0c4c23281cb09b213141c344d980a61362262cca9083e10541898053008215e42bf8487063215ec1d58515114625c20e5c4c5086210d421b8053082a103465483b9083e0c4c2bf8579091204640ad84d90396225226ccc990af215fc243831913ba284c01788a8898b014c20a840d19520ee413c80d5083e0c4c2bf857909120a0413e827102e613141c384d91a1e27744c38165031e1ebc07680b70ff9136613c828102e601042bd83ab0a2a26c444b816512e10e1e2bf857b070d131613c828102e6014c20a840d19520ee406a841f062615fc2bc84891302274453d83ab11261f6401b818f010a1d6a029c2890af215fc24383191952014c26284d9110e00bc23382e1086e10bc45582f713da29942bf8579091205d464c8a0d11b704f424c48ab84e209e413e828112e6040c65048a9820a12da451c0290e1e12da443c28104fa09e4138888705ee34cc1788886912b15ec5328a671466273429d82f107562492443ca3705e62602440c57d0af624b423a88948fe70e9c66e47d3805e0b82396c011052d1ca6691865e8e3f0ad414c471d998a1c2e65b8c94810f021c025463782ea05722e3c05108e600522daca6d085a2a02265c831102e02843b844bb8036113c00e43b388ca12da19ac5470c450cb6196833514c629ec529846505120ecc64c85c6876728ac0838cc519ae168c306866f193632540de857d0af60ecc54080dd09960d5c250835106e62a0a1d9c1bd1456071c4fa8121027204ac1be4335885612941cf8335056a09f41388c9903d2046c21d857f0afa15ec20f8415050209f447388e30b6a11d42398159110e235c0b78312873f32642c58a0c866b0cb41d9832d073e326419a8399087a01442bd85790c6e14cc25d8d470512281231bc32d073e326415a8a5314260a2408284270c860abc18c860905ba00bc4ee460985d6196422044bb8af615e421585330946129410684bb0b1628422d0c2a7011617da2a7c2550ac113fe2528378897713dc26b85e1144d110e0a58020866b0cb419a83b394f610ac25184a514e613dc53b4335865a0e7c15a833505d60a9419683b30883294c1788a3c87671104178842b094612941d98a38888310ac25184a514960ece27b84fe873f11945298c990b1628121becc9914250cd619a8289087a0ad41be84270c86) (q (ReplayFast.packedGroup 6 0x61c0ae816f1526058c0b0848b020e04145ef82f70632001c212848f08f61a1c32182df091a10ac2958be3074a2f72009c18702da004c43f4017829600ea009c187009a061c21b843500260c64083810517c2061c082810717b22f7c0b6815f047608dc11e821f023a2f8c29d86f50dce005c54982ff006e1c3c3708311068a0ba41e68316802f061c53f8017055d02161e880e08077047c11f81208027061c0b68225000e041c0018105007601345ef8085006208e40af8175031e08ec11b823d043e2b740248123023a0e1c5f18077086a10dc0348be117b2169c009853b194e1b8c37e86e7053607c40ca4085820e04140c3804d17be00ec0b68085073e08f40af4085830e041c0828bdf07de063c549816d04ea0bac19f815f047608f410f8315010a2f8c24282e30dee1bd428a86ee867f061c0b68311086e21fa026c18907dd00ee0c3816d04ea041c24a8123086210dc6988343067e0d2c38286ed009a1b6c01d8aa105ca2a9c1788aa2892b073c0c343ef82da057218ac6ed0e2a11d438b4311862a104c188439f870e1c2437584750e1d0e1e1c3847708e61bd21c3c6f108f21c8a042c031070e11d438786e70e2e00dc19d80850dc10e1e01887150e120e1c19d80850dbd061e0838103020a2e340c48103020e04145c683ef026d00660c3839f003108e60b0823902b906be0d7815c825b0e3c096444b99fa0d52211c1890265107e19482b28837087c0af441586460aca206c305057a03821cfc13302ba095c0ff839e87df041c0818105171a0bec0c483b9826607fc0b0825702c205741cfc1ab0472037a1c3c6e5006e1bc21bec14902650dbe08080ff06dd0bee17d810101fe041c08289f706df052c00d4353820203ec1a9432d865a0a6a1a9c18700d90cb666d8cdc85f7041c08189de85eb06240b042ef87ea03a2170c56509dd0b2e12d83ef01d50ae61448cae855304140ee8590851f13a416142858412185a0fac1f509561402140c44b1a6109f669882798aa609c6472855680f3177c333807901c9096625c842a848302cc165801c8467057412c815e833716a42dc806b10e602aa00ac01512c504b600a828e823700540cd40e3802a34aa070c0150845037e00a828481ab0e642ee4095841a0582048c1cb10b1023e05b87d080a722c44598515115d0056654857d0af600540488095011e014c4a1408f812a02441cf808f002a15fc2be847300a624fa04fc3e904aa34e204ac08f05d600541cf82e1025a15f42bd8415081a27741dc8a63074e1532048c39f011e171c04884db06de0dcc26983e1025a0bd4177801505c215f42b7827d04e2257c33386d3119e07ac2a7882281230dac170809506da298c0488a60812b0b841b58095073e023c2e383e1025a0bd4177856f0cce1b4c2ad409592d2259c048c57d0af234a2047c091083e1054047830d08361034140837901270b04158405380a6106c20684ff0855023e047809181220054096839f08ca0b842bf857d0af2107c20a8093061a28f44948881012a0ad40b789870052003c14b862b19d20b7418c8486812b0b84029857f0afa1164486832d14d9024e0488015073e0b84029857f0afa15ec20f8415012629b419682c1121a245c488831308ea05bc4474091812a107c20a830d00a60244029809f02720b042d0409f873e04b423282e1051221d464c81750932284a04ac015073e0b84029857f0afa15ec494892d08ea023c4fa809508b611640498139056a07bc51e409585c20e7c00a857f0afa24a404789f50af624b423a80530cb228f4536832d03de04f41be408f802a014c2be827d04e210ac25281eb11ae326408d40478b360a6a00ac053002a342c00a82e114c60b8409689dd005e0e9c02384b1193208ca023c12d073e119417080530c9a33a430482de802b09f413881eb081a106c1bc8047119e0054170808f0c6a298c541837309ae1f0440e88dd016e2772048c42b094a023e64c840d08360de41598319025a0e7c232858b136a2824508802f0b9502363ec8843016a23ba028c7910ffe02ec3fd4047808e15ec2bc808f19e214cc028820d025a0e7c232828900a602341a98123137227542c68cbf1361023e2c5812d005e0e7c23280530836103421584a506f20acc18c8c991412172c5084051882a15fc2bd8579081a0ed4299815b0911011e170812d00a61054206827913ba03541dc8051008e0d4c0478a6315020aa41d38387147a0d7448d4051882a10341dc82e113ba0144170812d00a615ec046835314c6048c5158a81074e27d4045c1c7118901460288415081a0ee417089dd073e04b423a8353011e298c54083a709522272028c415081a0ee417089dd05c204b42bf857b00a225241d38a6280a30b84096857f011a0d4c5318a81074e12ac461404381020072020c611019900562068271008203ac00a4041883e10541cf8041061a014c160808b054d005620f8415073e0104189803100a2005423a82e10af215bc120804301221df43b6877f01e608d41e480cf008a176c3088ce10e5e16cc36281a3067201ec2a580df01c209ac27e86208123010c120841f082a0e7c020831300620c34028801508ea0b842bc856f01ee07ec1c58091012a037c070809f01c608d41e480cf0c22338413584950c41038e3d980450e75027e070838b01ee107c20a839f0082) (ReplayFast.packedGroup 6 0x92410e88ad01c9001e0038387882e103c1da43078c1a0252025c1650f19001e191806f000d00262b28486800f012c003899b0056272a003c10101fa001c1838009073d07be0ee8095992e01660dd805782ea0252004c007020203f418383ee800f0b94175838704f609dc13f826f0732001c004802500b2015c6994059804a0b9417583870732015c031898280af040407e8a7f00ad002620e840f0842105c4c980631345001e17282eb083a103c08080fd0842105c07f8007086a0c5c02b899313160024024816300b1015e01589bd05ca105c210831705d6000402b8009052d015e015862d19ae18c42f48387073233741ab810101fa03fc000809b009206f40b18115135d001e22182e505d61074207810101fa108420b80ff14fe001c4c9898b00ae002402cc1ef0272006a02bc10101fa058c024400780ae040407e8a7f0096108413f8d3105ca0bac000800713d628d400482970c52326c65584951415002615a83b6800f00ac08080fd14fe012c210827f1a620b941758387073212544de80071366012c13d827f084234c424a81591a0e0162003c007001200044368cc5194e335c258847a80b3118c02b810104ee105c000855313e632ac09e85eb00b233042378110892b0624245447b852e0ad415643b7820203fc00e404b8096103c20b88e5076d110e1cf83ef804a00ac4b7439f92da009c4c4404b870e012c1cf82e505d61074207839906f201bc15683ef057e260c031897687df009c0128988873f0b94175810101fa0c1c037844280970b9417581b707de22941cf804b0887110c4d1802b13a5110e20b8387083a103c210839900c6264c01589bc87df105c20784a5076d069e0e9809a80c700040d34057820203ec030806300ae1d0a1cfc421082e229418b406f820203ec192806e825304a44d943878696265c01589c680b321dc02c874e8097040407d80fd070e012a1c9c10101fa01221c3c2e300dd0df608080fd00950d2e08080fb031e01b21a4c18f02c10d0611a854a867f24540dd41eb84f609bc0f5432d86ae026a18ac20503fa04d2188c16d10fd0b461d4835484eb0b2415741ad803600841a481ac84db068c19c828284bb0ea466e423787260e34158419186a2336c14c404d8556013415283d10bad061e24f893b1a6106160e780de82b70e44285403b829627644e28183024206440ad8014802700ec0c4801282b7056c100813482fb05bc0af415b803608c4221401382c200ec0c382fb04ba05f40c2815b04da037c0098237025e0472136c187007605240e6c1cd023909760c3803b06fa057401d818705f605b40b480df04ae04c401d814b030d08fe0c280de847705bc11f42258406037a01dc105020e00ec5ed8323020a041c01d8bdb05f600fa0d3c35d065904b629981238a6e128c2ab411b890e03b624680c3835234c2026c11b07e2175c1c680e0807f0b9417482af05660fac096403b8186063c061818102ea041c082804d152600fc18c800315ba063401d807700ba0abc15982b505820dac5ec82f3052e18a42dc818705f6001c0cd80a703aa02b4009801b02aa037a01dc105020e00fc56e80c3031a06040268319055e0acc11881a7007603b4091403b807e0b3c0c3840907d60ddc36e81ed05a200ec68186d88247048c36b41a7820e04140268a9306820aec36c82f317b1048e082810701ae2cda061c15d020e04140268a93030e2f7c17b816902c600fc18c8107020a2f7c0018425055e122c15a848f093e11ec463868713de2f62026c18702de05740c380c305f605bc0c6804d02bd030e0838105030e10d421b8be117b209d40c3816f02ba08ec0c78007020e04140c3862b0b9a18a42d4816f02ba057c106817515ba2cdc06b80c300ca032403b8a7e807f041c082818705f6001c212803f044a05bc119815d02be013421b823b17be2f6431582f1133901360b78141009a069c091423b830e041c0018105086e2f7c48e8bd8844b00fc0838105000e10945498bdf05ee0b743208cd7020e04145ee8107020a33741d38b3681c729a42a5403f859e0d5c112825d020a041c5ec8a9305e608ec19f8007084a0b7431d86810b4a0c443828107020a2f7c15a8a93030e00fc059c157023e007c136832b035900fe1ab8187000e000c21283150eaa07440b180e3007e11f406485390136133c06e80b30942143a18ac107020a0c5219fc105020e2f6419f818684bb04140838357044a2f640c3825d067f10d418acbe104eb0d745ee425d830e05bc17d823f82820134091815f02ba08cc0d3c237034d08ee0038003084a2342112c1870582175a0d3c1a701bd00ee0c3803b03020bec009818d01be06760e680e382aa0482026c16f02820814091403b830e041c082815d02c2058c0b78a9317be00ec11280e3009a0bac17b82e517b50136083810517be1c1402682e9033a08ea071c107020a2f7c54980e307ee08ee215825d0ab208340838105084a14ac5f1855509422f8429d847d0a46193c34242258076041c082818702ba2f7c0b78a9302c6001c212848d0912038c247847b0d0e190c16e832317b5038e17d8107020a0bac17f82f717b22f6c15280e305cd00ee083810502ba2f7c0b18161063200ec5ed82e505d20bac246804d873208340838105084a15642968be30a4e1ac424586810d2900ee18c8107020a))) (q (ReplayFast.packedGroup 6 0x2343f68557013a130425f809a8247067c336409d882e09dc07e808d0fda154c2ab84a301f61e841248527084209fc3f582171a621fa4091809d044e1eec1d1c4c70855027607e81010e72068c1c581fb0aea129c07d87a101e2189430c86af0bfa141421f87ab013a016c02e87b7090a1f8204ec0fb01fa1e8404e817b0f861edc1cdc27b04fe04bc3548158824703f404687ed082e09dc0918552842f105c13b85530aae128c29b80a1881e09bc0db84b8811b03ec07e87a10492040439c85270a7208ac05087eb03f60e2c10b8533011a10ec1cd819903461edc24087e8873714e429981fb0ae603f4080873901f61e8407886250c321a4c2fe8541199a1fa423f84810fc21edc02e817a811b07ec1c582170ae603f4080873901e2108413f8d310fd2068c19c8625199a1b1c29c8091011a152427b8a75094a14d2046c0fd04fe108469887e9087a1f54080873906720e2c2b980fb0f4203c4239808d0736036c203439b81fa108420b83c50fc60a7467b830c842f15cc07e81010e7203ec3d08091081e03c4210827f04de29e410b8555024a0fa41cd843b1a621fa40d18938873703ec07e87a107d215cc080873901e20e6c3f481a30672189431186af0a8a14121cdc0fb01fa1e841f4857302021ce407885610d9e1b4c36a8d230c4a14140cc85450f6e199c241832f0fc1085e2b980fd02021ce404880fb01e2134c10b843b0a061a8c35786c90c4a06640d187b70fd212042ae8124842f134c0488a790ae603f4080873901e2108413f8d3114d61fa40d1843f08ea18943d587b10d5e14040fa84a70ada1eea050c22b0ae603ec07e87a10492040439c85270122107413d80f1084209fc0508125042e34c428785110fd2134c25381a30aba1b3436a8d550c4a152c0f983c50f76130c3f14217820203fc1db84570035084629684510045028629c841d081e09ec13780a10aaa14342518534814303ec07e87a10a4e139c04e87c28123103c07e826f0a2602442aa821109ce139410b839b0a4e028405a87e701461f0a050c0fb103e0284429439b81f620cc47d80a31195085e289841704ee154c07d80ff042e098c1cd80b709950e6e07d80fd0f2e099604e87be842f03ec07e82648423024420b82770a26154c07d80fd0422085c132c0bf017614643d342178a26103c137855509a6040407e8497042e0e6c13280b70e6a0ce419787cd08fe1f1a1cdc263071607ec20b82770a26154c047857307460e6c08080f101fa108413f84530cce10ec3568d310a0214fc3118267016e1cd40d187cc84cf040407d8741034620d210bc41704ee144c2a9808f04c6103c137855509a6099c10b449781f603f441b80b70f9d023e07d80fd011d099e08080fd04ca02dc12887350f6a0ce424087cc84cb040407d874106720cbc41a847f1059098e07d80fd01fe1da405b8770842f098c130826507460e6c07d80f101fa108413f838b08a6199c21d86ad0d2234c4280853b092e20d405b87cc8423144c207826f01221554269841704ee154c08080fb01e2108413f80ff04ce34c42ad821110661d64480878511fe23f42b9823503f60e2c0d183390a7a03643124211820203ec0788211042e149c05a885710b21d142a788548ab7040407880fd01fe1f2c3f687eb0e721dac3f48211042e153e2b981fb0716068c19c86250a7b1abc34985010a76125a133c513081e09bc048855509a6105c13b855301f603f421d82670422085c29e854f0fd602d442b454f8a4e134c078857503f60e2c28186ab0d5e126c312854f08a6036c08080fb0e8a09b40cc88550902201a2a7c10101f6150405a874504da0cbc42a847f108d150608080fd0e7209b419787e908fe1f8229ec41704ee144c2a980fb01fa15343f6853d0a8206dc537454d816a0f2442c452781f603f407f8775016a1daa229c57503f60e2c394850284cf040407d80f101fa03fc419875912021f2c3c288ff0ae60f240fd838b0a061aac356849b04da23f423f88f707ce0cbc3334091882e09dc2898553020203ec07e842104fe03fc09285710122149c419875912021f2c3c283e907920dec0d1819f033223f443780531a62114c22a848311fe23b447b838b066e0174133437b81fa1f2c20b82770a26154c48083c9046a03ec41983e904aa03fc3c281010eb215c4078842104fe0dec13586250daa158c269854d11fa34c42a788ff08a223b419b83890c45153e07e87cb082e09dc289855312020f2407d883307d203fc3c281010eb215c407884d5071623ec3338337065e23b415588f68a9b03c4312869301fe1e140808759083a09ec19c826d0c4610ec1c5850f11fd0dee07d883307d2095407f878502021d642b8841d04f603c40fb81f103f607cc43788cb11fe22ec29688fd06721534287820709a613a447c856311f60dec3b2454d8876115c14188ed0d220e24333452d884209fc2298d308a5701f42d98594812303ec07e851d0a2e0242293c0fb01fa1454047c08f1071148e08080fd04ee09fc2c944fd938225bc17b89ce846f08dc0704191855e0acc15a836b0321136e59780d715b1135e2e680c4897323942aa43f587ea03aa103c20709861442258c02b001511ee017886888df11bc25a418b81ae02920bfc18b02fe037a221c1150d7206e21f7ccdd19961492023c287008d0e7e145867281cb) (q (ReplayFast.packedGroup 6 0x20e469880a10aad02e607d805b01fa1e5c03d8263083a09ec1c28381071220bc418882902ce049404682670172032c2878511040e13a425f880f102e023c11781f3049e19e2065c08d04ce03ec41a80b702021d0421d807f099a1a4414140b981f604043a080fd0f2e108420b803100721344415408d884209fc04640b781f604043a0842104fe0ce419b8835105202362288d3080fb01ec07d80fd00b61e5c1e1826301e2199c31084070d8a17e467085c900fa20d429687f703ee02ba03ec07b01f603f402d8797078604043a082630122107413d8277082e123c0d1808d094e155c288808f0876068423984751056014405b882f00fa03ec07e8797046a02e401881c8817309dc210841704fe05cc18b8431022e0a7422e40b781f603f43cb827704fe12bc334880f006205cc08481170fee07dc0a2408d81f603f43cb8277082e0d0441c8557098201f640781f3015d016e08080fd00f602dc39a807d0f9a0ce40d180fb00b604942b880d907be098c048841d04f603c413b84170ac21b44369849b050610ec04c8553011e0f04333838b092e0234288409984ee105c096408d894e1b346aa86d301e203f41e0854b0cce08bc1c287b909861f2203ec0fb01fa016c092857101b2040403d80b707be098c048842104fe03fc698843b016a158404785330d9e1b4c36a83c114f2348c03e8211092d01f608080fd0e6a03c40fd838b0a0a199c2a3832f0c4a1f1c0cc84830f69016e06c810101fa01ec05b873507be024420e827b01f603c4210827f00fa1f34698848108fe02d43da87c700e602e4047819900b60cbc4cf89ab0ae6159447289a70a1a268c24b84f909f60cd203ec0fd00f602dc131808d0196040407e80b70e6a1ed402d8339034615dc1ef826301e20e2c05c8407013201f2046c07b020203f405b873507be098c24287c700ba02e404680cb892e04bc132408d8716023205cc0fd04ee105c1e083bf0fa21f2404fc3330aad023608080fd0e6a0ce42bb80f10c3e191c18d407b81f603f4046883300f623f404f825504a2049424088ae813f03f404687cb01f620cc210827f00f623f469880b5039608d41e480ff0f0a027c47f838b03f602e40808759012203c4065812507d2158436986d50cce1894197819911ee120c45740cb82021d6407d883301e2120423f88af11ee06641f3832f0c4502d613b841704f101ee07f808d0f0a027c47f838b03f602e407e87cb02021d6407d883301e209dc20b80b50396154c2ab84a3019601ec11683a31175032e07d80d9106501ee06d83390346188c13580cb099a035c03d40b581b608d41e4833903460e2c0fd80d90c45027e05c808d01fe1e1407e87cb02021d6407d88330122107413d80f104ee105c10b80b503ee07c40f9886f119622ec296812f11fa049419c83e901c6155c28682850396134c47683c90712027a071c0ff0f0a03f43e580fb106603c425384c3098223e40e583c7070a038a05cc08d01f620cc04880fd04ee108420b827f0aee15cc4b588fd039609c469840b5811a093410b80b501fe1e1407e87cb02021d6407d88330122107413d80f104ee105c13f826b1a5a2354266869b024635542fa88ed03f221bc1bf88f90172155c28881cb087611441e481a1028a23f4084833908ea01fc445803102e507e6046824d042e02d40808759012214b40fc833911f9093607d883301fa09541268125025e232a10bc0fd011a1f2c07d883304ee105c116823511760b0c0e541f981fe1e1407e87cb01f620cc20e80f104d634b46aa812311da0a1405c88f9078e0e1406d862282471a6c1c480ae8173129c25f81cb0792152a05ac1010eb2067c0d1886f0a5a23f2046c091020203ec07880fd0a4e023405a82290e8a02e41fd840507fe0e141c083890716213c429883f10ae048c0b3812503f2085c312819f03461fe41968854842f107407d81f703e61fe440a84c3050907e620e827b01f61b54363855f09a6143425384bf0789059e20e840f04f609bc272850f09721432091c0fb01fa0914125881f025e049205cc0fb011a02d408087450452149c07880fd01721fe40cf81f703f2049410b88550aee0ce40918245103e04bc42b843f0fbe07dc0cf80fb01fa09dc13f8031006e014405781730b8a04240b38400824707dc0914217820203ec3a280f108fe12044238073100e0cbc201824712b214aa0fcc52703ee040407d80b50e8a08a407885710496048a05cc0fb011a02d408087450a4e024407880fd04ee105c10b80b904c207c40fd81f3103e215c40a852d10aa0ce4097812503f2134c274885307c2157c36986670a9a0b0e260855683f303ec05a81010e8a08a420e827b03f2143c161854d10b210ec253854b0d86126c136412f883a103c13d826f09ce143c25c82c28173023405a80fb0172024407e83b7048e09141258807103e0494097848110aa0e6c42c848507ca114e13d826f03d10f9617d856514f211a423982e9120a29421cdc277082e154c2ab80a107350ede04680b5042e040407d8745012203c407e8277082e0edc0cc81a3100e21541968483090220fc4238125025a0cdc1f285530ac215343b243c58a9621621dbc0f1011a02d410b822911aa23640578526865b108413f84551a61085e07d85770aea21542968856813b03f407f832c811b03f413b841701fe) (ReplayFast.packedGroup 6 0x270423282890a720bec2a1403180a200c411480390ab200dc02d80fb0046273c4ad82fb083a09ec078827704fe09bc07f856513ae14d421484a312c214344e9828b00e6272c27b84930922215c3bc8863078611a4337861b09be137412281f107b20e04311407384de09dc13d827f12c20a2c4e98229091e040407d843b08b6116403d807310ae1d241e1826d14ae033203dc43b136e0bec13d8277037a15b40e9814d136601ec0ef846b0e3901ee08080fb0ffe01ec39e4073820203ec03988590e9601ee13686910c2203ba039c41d01f6105c23984ab095220446888812806333dc01b80fb0046273c13b8417138200c42ab807b00e620aa03dc2f10f1626f2039c421082e1e2c1864031804603ec4e080370072159402d81010e820ce40288833078603fc3b889cf12b6107413d80f104ee108420b827f04de20e429a823508e6128c41589610a1a0c4c1ce883700620e2c2fd4039813200de07d802313b6273c01b853b13a6016c239840f0842105c13786bd00e620cc41588030a2a00e441d4073881e03ec210841704de146428b8843100e216c01cc555090a1284215843305d20c3201bc0fb0046273c4ed8463082e09dc2a9805b00a2256c42c883907861474114886500e600dc10a89b6806f03ec080874b03461ba417d80f104d6184406780370072150a039c0ff01f61dec0f881fb104a04bc431405f82ea040407d83190119016e01180fb020209dc20b805b0aa6276c02f807310b220e43a5851d10ca120423f807b011a2032039c27f084203ec20b827700b6154c01189db00be34c44e7840f04de14ec4e9807d10661454039883a80fb103c07d826f0a32145c42d8073836e155202fc83510aa146442f405b81f6017c04c805b09021214424405b8132017c07d805b100a11fc404405b8132017c028802301f603f413b841701fe01cc03d885f00b6155a03dc0fb084209fc698847f016a2132039c56501f6256c20e827b020203c407f8539079208d429a84a30a1a01ec23f882d0ee61d0c039884a80f708d41e4810101f603c407f8777106a1d1c42e8073848e06640fd804104d5017e0118277082e01f40968319020203ec210827f00f634c424080731312023c3a5805f1019023e13b841704e10236039808c80f7105c13b80fb00f6217a03ec5390a660c64289802301f6107413d81010aca275c29a84a3136e143403e898900e612040c989b308a6077c410407d81f6008c028895b0202023c03e8741106a017c2408802811f040407d874510aa1204201407d846a0f2407d80f101fe0f6c03e808f065e027c240876f0122202a04fc235079203ec07880ff0eee2174048c38b0c423384066408f820203ec39f84810e8d01f611a824701de1754309821c80a3008c07d80fd0202108413f87970f421cc402887a31a6202d43d3851913b614cc240847f011d014607e80fb00a201f43d3408f8f2601cc3cd808d80be262203ec41704ee01ee2ab80fd01fe016e046808e80a3123c07d80fd0f421e5c01189cf083a09ec29c851908ea276c3c885330aca14d44eb8429094614344e987a5095613dc3ca89cb0ada116a011c41d04f6040407d80f101fa09dc20b80ff012201ec02d80bf01761d9c39880230f4615dc0d1833900fa014409280990496154c2b087a70d9a1b4436483c10456355424d861f0a960a0c1c584a7087614443d2405180fa03f403d805b017e040407d80bb0e62008c3d183390aee03c413b8417014201441368691013e199a028c07b00b602fc05d80a100fa03f408080fb0e62008c3d183390aee024420e827b01e209dc20b843b0172134c2b2855314f21e9c1e0822b08ea188432f80511aaa348c2a584a70a221e9421f81f50f1e15b43ca40b9887603f407d80ff0ece107413d8277082e143c3d281fb0172027e1e083bf0f4e027c3ce40b9814203f408080fb0e620ce42bb80ff0ece03c406540a181fa03ec07f876707020e2c3cf81670f49023e199809a80fb03f403d805b017602fc07d8277082e01f411582270f4e1e542ab808d898e096203ec05b00f602fc05d80fb01fa0f7409283db0f3612143c9824701fe1d9c1ec879f02ce1e940fd81010e62008c3d18339034603c4666843d05561e62011c07b00b602ec05f80fb01fa008c1ee83db024a11fc3cd402380f6016c05f80bb011e01f407d80fd084209fc69880b50f4e0f042b9810101fe03c420385c9011a02843d2852d0045028607d80ff01fa02843b3408d811e03ec07e80ff0ece02343d280a183f602ba047c0fb01fe03f43b3838907161e6404687a480fb016c07d807b017e02ec07e842104fe34c405a87a7045615cc080873101fe1d9c04880f107fa0cbc19b879b0f3211fc241808d024a1e4c3d2824b033207ec49c405b80f6024408080fb01e203f413b8421082e09fc131805b0f2e1d04050807d092e07ec05c83fd06720cbc41a882d08fe120c13e81251006023c1298199046a24e205cc07b04c601f424b838b03f6028407d80fd00b61e5c1e180f1017204941ee80cb8196101a05cc0a100f6098c03e8497071603ec07e805b0f2e0f0c07880b9080e07ec065c5c9015d02e603d80fb00b60f6c41680b7890a058203ec0a101f6016c03d80fd016e02e403e83d907ba20c40b38124814303ec02d80fd04ee108420b827f0aee15c42b98835024a))))) (q (q (q (ReplayFast.packedGroup 6 0xe031800301c6265c58881b701e22c0a071c00301c62c6c4d181b701e22c22071c003051a10e40718209038e08540088cb1028e0534115422d86460642115c99f043b062403c421796160e9c56642158c6218b43068cd719ba0d441b582b1089e04d40ea889915e20e9c5624147802232c414c8147056a0ac4157836b063200dc583847b1591082657881b715e907e61d382de839307240894037838e00441a880370c923304653811508f232c20e4c139130a3252001cad703f22b5456083a719ba19246538ad90392000c48e41fb8a7608641f741f9931603c20fac2090a2102de05b829a83e32c441ae8b1a83930a3421c81f515b104ee082812482530f2c1e882e680c7018c0e48129027607c410a41f3827a085a0f8c01102060a1c0f88b1316122b2c1b9816b82d6194c34641f18022040c143835d16062b1c01781fb0b8504ee03181c9025204ea0b5c02f001504ee09d81f906e607c209dc16b043a07cc09d81f183e22c0a10ecae115c60d440088649194e2474573416b96162c54081816b013d085e0f1812b128219c210acb2106ba2c52108c1c712a904ee00881e306a2192c32485b91936186c65388d3015222fc095867119620a64128838902760cc40bd82b70c6617fa103c39905cd07ee2328b1082d70044081828706a205ac3248ca7196107e658581b7163907de0b1863683932b3c56d81c9020a0a34143843915b204a456a8465084e35440fac91d0002022c18c827483e72c240db8b1a825f0b2415840638252018c0818011025e07cc5818b1315c60044143810315e6052430585f3005e2b1a0f9c28706ba2c2458d846505e22b2c0e5c3a7005e32d2097c011039604bc58d891d162618b466b8cdd074e2b2a097c12f03e306dc588412f825e06dc57a801102060a1c0a4860b1aa233642f98cb103d30b5466e4149838e1102097c011029204ba0e5cae1160e2c0c5848af10022071c0ee8c950f5a182c3018d510cca32c423c895680c72b5456d8ad900c607261ae8ad680c72b5c17884650392018c47482de83930e9c56040b18162037a0dbc46505e2011a0d0c29b0c6218b42f4867508de04520a6c47108da04540a684b4832700440818287198a168c02386750bd212d423c811482d70b4c16b80ae82cf0044238846d022a255c0a6c6750bc90526008835d15c22b9c48e86310c5a183466b8add038e32541a881d506d6017a0a3caf105e22bd20a2c14508ce118c5834145961a119458f412f86ba2b845768ae7074a119c48e82f10c56018c49a412d874a119c1cf4129851a02e605c8438824b168c0ee81238b2e178408bc057192d03c6191803e81c7038c077c39919ed038e66e8649194e32c41758598819f05c420d40cd84320ea434f40cb8612038205dc2190752242205cc32304e902de1cc82eb05cd02d617582b5013102ce0b5818102b902be6a08cdc8143041c38e409f85161afa04cc28711e90246017886a80730e1401c408f820e350a046c0b304e9022e232878280fb041c25840478022011a01dc36f0075013621b804c80f70aec2064079877204da039c43306ce0a9a00cc0190d15017e25284f480bb1294170405b868e0a02029c25f0cb901461c8828e809f04d409b8149028e08fa020c3bd08120eea01cc0af06c219542e04037838e19441a8403389ee167a018c3190571008e3538037006603f401189cf19ee2704232804f0062040401c89af14fe25bc014805100a6276c29a853908fa1a0c3438c9b0c860b7c16e805b0e6e1d5c1e182490081016e18c80fb00ba017c4c486a50251014e0118cf7009e00e44d789cf1382119414482fb0a8600cc01189cf0a761a644e9404184520102028c139020203fc00d4039821200dc291815e806f00cc67b8421082e0c342ec80fd0842105c67b8313020201240b18023139e29fc01989c108ca013c13b855713a614d44ed853b08fa1a1433a89d3135e09ec07e827701fe26dc0e981c70f7a22f43c08229096a0d7c259403381fa008c67b804f1382273c13d810104ee108420b827f04de00cc25284a10aa6276c4e989b712c214ec1d28925062629fc4d781d3011500ce07e8023139e33dc4e084650512013c018841d04f609dc210841704fe09bc4eb80390a2604b4251852913a614344db8961006e25bc189802900a600cc028892507861f72019c9d3139e1514019405387be0f8c22582de806f0bec08080fd14fe26bc0b081c7031226cc0ef871c8067273c4e9854708ca040407e8053006600dc4b74053820203f439b87570492010610e80410c2900ce014828905f603f402987db11e200cc072805d19663512029c9b713a6256c07884f900a6333c17a89b280a70924029405193a6013c4ad810101e203f4210841700a225bc18988f30fba24b43ae8249045213e4029c0790c2a0872028c9b713a609ec08080fd04ee29fc4d781d302c20d240e384851312230402e87528073103c13785550046276c20b82770aa6275c67b89c104f609fc4b089b7074a00e401189cf19ee27042328289009e0bec028851702be058c2a140518046273c67b89c108ca0a240808759199e0dec4d981990312014a01cc023136e275c13d826f02c206244d981e903be2382018c039006202dc17440318046013c3538030809f040407e82eb09fa00de0278a7f0a4500c60118031139e) (q (ReplayFast.packedGroup 6 0x1f459d419385d2064c173419986ea0b1c15840f98d3a3372035c1cf0171019e00080d700ce062c1c4806b01f206643ef85b304d2198205cc05b04c2016c253809d01720d74146843900ea2b5406b802b00ed016e02d81cf086a2db45248107050e09c403a8bf91612077402c8255001e31ec0e68ab0862f0c8c07882e905ca0acc157827f081e1074344849f00120de2141c1d5037a02820e7c28d030b0c8c07882e5082e108407e810114fe0c5a03cc03f039e01e20b9c16f04660612053c6530c6224ac14c4077825e09d41b5831906a2192c2d485b900ce029c03b838a81730a3425380b8826310e4098817284c30a342538439087602741c089af01e108de1b9809e83670ad4158405b802608dc02d826103662794146843b08720a1c19b8b9103ba095404a8bc10b7a01d456a80d711a602ac0bf8bbe84af1c7c15841b3866e0f6c5018011050e01d4570802b01ae01f42f985850ca618c42f3860b04ae16a40d983190706019c0ba80770b8605840ae8463041a058c5fe81bb12ca27840ea8bfb0272017c155801e8367070c00882870b0a16e415982af03220dac15a835906b60d54055872d05060e840d982f90cf6034219bc28d04f308544a8817284c3004c11b805b04b70a340c7c43b087203b619180f105661084207841d034203b41bc417f86d6088205ec0bd06a9016e143805b066e004403a817f085a2924584821500b22fe20bfc07514862c1410a805917e901d619583490d96063c03a825b07e901660ee802b01ae17cc2c2860b00b2066a04dc011050e00ac13080d702fe09e42c28589019206f41ab85b90b9a026c05680a7014a0d340d980c680b70c8c07882e905ca0acc157827f081e1074344837900b6002211bc23707c62ca41ed839a87c710ec1ee43cb850e0f2a1eec32301e20f74159840f083a134c1bc43dd864603c4159842113ae02dc0d043db827a077412285eb0bde330465b89e10d7206ea11bc333046e10b41ecc9d301e10b1616283d186ea0ac211bc9cb01e104a6094823687970264493808e81d7119407543c9805e0e9c2328cac878b30a423282f116a607e601781f887870e8c5af43c188ca10b42178ba7173a03ae178835e80e3080c288406d810201c4036816107f2096c07543bf96a610b45a743bd947e08545f943bb8852244a110c429042a159402e805f097a1424298822103cd09f600480b7093a127a117c22f086209f2131c10704c50c0e1dd8163060619da1ddc15f02ba08340ba875f199232aa1dcca5904290ede2bb857508890e8e2198b80873f07741228cc903750e6e4e0821516750e2e05684ba8713035c035806702ee01fa183c1dd048a0c1c04a85ef0ca616f465b8355015602fc0dd4215842a05ca1c2cbbb086a31da19bc337086210d463a4381965210c45b4437f970210d4597437b86f610c421a8c8886f72f442168bcc85d70bac63f436797ee0064583436198e610b463b435f805e0e9c35a835386ba1fca1a0c00f0b850cde5de842d17710cd6634842d18d90cce5b6842d16d10b2e1658b2e866310d42198b26860f165c183426181ae160c06885cf041a03140b0839904c10cbe5c9801915ad0c9e642843517890c6e55d843515210c4e61c842d18790c26628843319090c0e2f185e5193632dc65580570ebd098e2f9826285f72b2400c8b4085eb2dec2168b8085d710b464242e196e610b45bb42d79626006460142d5958e006459e42d38aca14da165c43716bd0b0e5d2843718390aee598843716c10ade17f8ce6851f035c0554231803608c4010428583ba02562f8860b01290a0e17f802701310a060c489c484fb08bc21b8c5884f3041c672800b05d6194c49782e6849f093c5e742718312057408c813284db04e433b426b953e006454541ab8272108a0b9c18901c6057409981ab02e5099e0a48cc90489099606385d10c15012603b804884c30ba40e7c17506320e0a0bfc2610056035c18c858919460ba42e681630732057c10680c681a705bc1c981550102034c0bf418582de0e4c0c18155030a222208ec0df043e088c61b81cf08c6243c08e41238246168a131c1c704ad04c610a813101fe105c07e841d192509860158ca303ee0e0a12cc02b0b85095e2f3860b08850956231858e84a70e6438884b4822304f42f385f1022207dc6554245827a091210ac215031204dc0ff813284a326a4469424f886e316a0e6c16f0166033c11980df02ab05540e6424d981a05d430342498aca1222123c3a908c60e7a122c1dd025500661a98018847f17a43068442813b0d740e3809c808f0d740234239864e0ba41a4818f059601d2117cbb1085e2f3201bc35d006d021e0ea8d148107020c043822e846b04ac6648148845f020c19e801c815f0e9c01780ae829b119423d40ed885a02de2b280ed0011018e213839f1aa202da001c003045e018a028c27502a204cc09a8051029908be1468439011205440a740cb8196038418e82e483a70bc448c41a185d20b941f5868883270c84065414f85920082098c0e30312074c0a781fd0261060629d852482e332dc0a441678302037a04ec0110326059c0d0400380c6000c04e821c81a7034c0b8804884572bcc1ae8af6842b038c0c480b3026e058412b80de81970c0c06542098aca14ba0a6c2ab090611820a3c1130e161792071c1890471) (ReplayFast.packedGroup 6 0x16ec055836b0829030603b80c1031e019c001810907723002033c02f08ca0bc40818287084e12dc6a88066835b01d457189970429063e21d810900060a3421c80ed0779030603b80110206000c17580c102ff0cd40b6c2f108ca00bc48c40c1800608e406080cb961e10b458940c1800600440818287018210b46018a5d00f103065ff8a5500f101de03b800305c20f6c5a640b99aa2190c3b1872c80ef01dc0018b7505aa02c6008810308ca0bc4035407780ee10ec21683d9066501de00183dd16cd01c61e783b480db09940dd405b8002354466c81e90535000e001805b00e201dc00780b9016201b41a98cd900ea2bd414280ca80db2b240368a8e8163000c02d807102fe01dc007800100aa030423380b1139e2a3c0e68b8481830154001805b00e205fc03b800f00020a1c06080b1874e035c07c820d02fa05840af897f031a069408c816d016206b2060cb51151e04ec0b98b4080ef05fc03880110002000c14680b9094e01dc060417f86ba02e60018071001e02e421a8abd187a05bc0be8173049a057205cc00300e2004405c80c180ea2b6205cc00300e200445e88ba513d6016c1bf82cf051a0a1c06b8279172a077409d809508ce16f45ea88d3015605fc5e94071817201c402d8003050e004c05780c0819709c457340c183220cac56440b9817210d4038800300ea07c205cc0c106ba029c009805b00060a1c0578b2f01722d42060c07100b6000c14380c1074e00bc00982cf0016194c322868d06d60dcc15983190fa601d458d899f028a088458e40c1965e2d4417d83db05e9028e08180a280e3016c0018287005a01c421a80130016162432980a70b9a0d741ac835b14e230f45c083a701ae1a3406383cb018a0dc411480c080e3016c01682870026002c2c486530b9a01c41d380d70d1a031c1b5820d05660c6435e838280e30a1c02d802d0026002c053835d00060bd4597807116a1030617982ed0cf5026e1bb841e80e3016c1678003051a0f6c13c8b4080b7000c02d80710136003c5578c2702de05f40b9815d041a18fc5fb409b8006016c0388b6b184e004c084838506ba026c053860d050e0d9c14281dd0016329406081ba8137016c084800300e20e141ae8013013501c6218831680b7000c02d8011177600440384077965e10e406b807680e3000c4f580f080b7000c02d807101962b541c2835d014e18342cb8b9f003207bc5c840cb80b601c40018c2706ce0f6c1b080c986ba029c05cc1c7047d01c61168003047203b40f8405b80b6000c038838506ba004c05c8b2880e301c4081805b0006026e05c8b6a80e3016c001828706ba0d840818b6b005617cc0888a45042a2fda02dc22d04b60d7400182f50026000c1bd809b0625009614382ff004a3392001c2930026000c21a805b00e211942318c291696285c616835d00ea2bc405c800f039a2a8a05cc2870962029a038c00300b610d414980710172032406580eb031d0326614826b16a502e603882930026000c21a805b050e0d741158c2916a60bc40e5800f00da2aa2038c00300b60a4c00980c906ba02e411b8b4b1856004c21a8431013e091c1b58c2d0562017402f82c700e103261498013000610d402d8c2916a60f14178802f074e035c320806b0b9e003c06380c915510a4e0e78002852300ac1a0426b85e20e9c0fc863b0c82329c66b8295124e0d3a064c20d02f902e61ae82f105f1000e02d80b900060bc4232828700262c9465081f88093032402440b98022000c1788465017209aa041c33b010509ae001846502060044178806b00b6032e03a8ac480070a34001843b0872016c06580ed173d032e00880130006016c14380cb16960cdc5ed81110be600ac0c7c07515e1032e146818f0005028e14385c280a3064c1d883af0195000e02d800308ca0bc4051801100a1028e59283c117450146009828703962c9402383be807f0144097400380b60a34051843906be000c008829105262c945cf89df007e0c74190832502520b240748ad101ae20f2001c01300b6028c143826b06ba029c0c88381096201d4001438186462d2a1afc05b06be00444ef80f1173d0d7e146805b014610e4135835d0d660d361b5812e84d728940788c28813300ac04c40a3885a03b461240678632240c396405b80b60bc4232828700ce10d409d834d070200bc1d3835f03f202e4320800f0b9e32dc66b826b0d1a05f410680c7014606ea1c0c271019d0d36143805b08ca0bc4033813b086a041c016806b044a003c1ae827116862a7c1d381f901ae05f4320820d01a7173c063406d81a601b217ec17503350be601682258fe20dac15882b3056a0c64347406780b60bc42328107050e04ec112801100ce2c8c130c3a709890896143805b08ca04ec17882cf020e01ac05c8337019f01d456140b983f2024431d82b5120d01ae016891880cf0a3402d82cf04f1016e143805b06ba02e403582610002003c138834d03ba04ec04a84630b5a16f46a88cd919ba0d441b5836d06e60dc415882b30d960ad418c829505fa0be41c08067132a05145858a87019e017c02e816f016608cc1124381875a196c4df89c30c410d365008a9702de05f40598233167601d40aa820d15c2037c06b821f01f20ea45fe426982ba08342db426180d602e402d835d050e064419580a70b2e183413881ef15c2))) (q (ReplayFast.packedGroup 6 0x89431d82b506ae329c340829701ba003c0e68a9e82af055c5a3414b875208640634025804a02660018016804b000c14381cd00ea2cec0098bdb152e2b8400782ff004a01f404c835d0ca60ad45fc82b10d520dac1688bfc802f0dbc00b41458006073403a8225005a00a4542412394a20872071c0b3051a038c13c8b2281c7000c00a812308ca02cc075808d0c82335c346837302da10ac0208145043a038c1378223004505165cc84a1172d048e05989e5043a2e42059c123039e02ca090c003020b0c8c07882b308560684207841d09fd02ce0a28015024602cc09082f108ca04140a58b5702af0e94262414b828a005409180b3024211940828287141e33a4001842b1a16128c5aa81570789051600a812301660484232811c8243000c090846316960a1466c8b711a161aa45b78b6d06e61e1a0a0c4a5185904860828003050e05cc5a540b38246041400a814102fe02ca06ec1d10eaa04840b1847d0a72133c06e84a108ae1c9a059c10500060a1c059846300ea07340a28ab50056003c2f98285185902ce082800302960d7405981cd15462ad41d481fa829704140018287029631ec5248075047630a45848ab103ba0864015800f067d052e082828700ea1d540b7811d15460a445784141802a048c08280030282119421586a9029612940c2835d020a000c143828500ea33641a88cdd06e6085c526802b047617cc0078ab2830b077463c828500ea0dcc2de828f1611050600a8123020a05040828003050e05cc0a5c003142e10ac251823b18522a8c1ae80b3801e02ca091c14b0246277c0784123829607740918463030a27cc0784185800610ac0a584a5064603c4159840f083a0de2091c105050e048a0abc35d046d052e143815716522c940ee8b2508ca052a0abc105002a055c0bf8b9e82af041400a8003050e055c0bfc465028105b6685842b09462f5a0abc1dd0296118c03a828502da2b542de80d711a5055628384ee82970414091414185e20982046c2f103f1005604680150282022400181848283023400a800317862e4c13a82c902a204cc241845c811b023400a817f01120692046c08d16ce2cac232811d1699023600a800302821194634808d176d050600a814b02aa02260ab8d2f0112053a046c157059205040464155820a000c52a818f001e08ec55b414b802a2f0c5d08bb7029607741788275025e0c64195836b02a902d6082806a800f0c8c00382af016a0b920d2ca5501e1047600181050239063e634846505e224640168075161d061652a801717fd052e016807515ad032e23281050195005e00b89c50296276409a8121034a097c18a80de823b0a1c0b9403b85e200bc0c7403383ba095200ac28d002a06140bf4015802a11942128003050e2edc5b38c23147e01d411d8b03155a00ac00785f3050a00ec5f940158066047400182870296005208ec003050e04745a68b3d035b041c0b9c5ed0395047608e817317ba04140018a1b047208ec0d6800f154905ce08e8003050e041c2d185970396000c1438a07047208ec0da800f1531047600181d317ba041408e800f02e62a920e9c003050e041c2d185970396000c5038bf30196003c0e9403393d203c41438ba1165604ec5c98107084e190c3378003176e0bc401782df05ba0eac68e83190856342c15782b309462f2415a836b00662f1a0bfc9e901e10056090811f026a04cc0bf831504be00520e9c23b1531073611d816f0725005650d8014839707740508871025506d62588ae2835b0a1c12c8af2834f041412c411d850e168c06584b10239063e3b1829682ff0484141813482e7286c11d416d9782342c5df413181fe105c13b80fd04f610741b481a681670a1c15b40958be60a1203bc5f3012901560b7826902f9000e03b800302622f140018077026201540828287016605fc232812482ab0b7456b863d01ae22da098c055016607740828003050e04c45ba8a59012a04ec0aa8467005e321c2f9800f039a2ae20aac00302620a340c28c6a82630a1c02a80b301da02cc02a8003050e04ec2318131001e073c51f8c71039a2ab2098c05501660a1c0018105051a06145b38059023b01d458140ed88ca04ea059c055020a01dc0018287169a2e8461880ed184605b40078a1b154a05bc0be823302aa05740598175023903b60018077039e2e82073c1dd067d02c608d80b707e60de202ac131016203b4001805500ea2b8a02ac003002601dc5c98c0108ca0bc450382cf00aa01ac0078a99167a05bc0be82330166035c0aa80e701be106c11e8041180e0eac29d885881db09c403b800313d20872058c13100ee000c05880ed0026000c03b832708ca0bc4167828d00d6003c18d817304f104c603b8003051a04c403b800304e205fe4f480f1176d04c65c9818517e503b6197843505ad02c65c984351805028e00880a280ef000c03b80b100ea2bca058c00300ee286c61880b101e2308a03bc077038e0044076801100ee0a1c098817f0212000c0d6417f8056098a098c003167a01dc253828d021204c2076c1dd0f5a058c0af815d041a05d40da40b985e202e2065c02f03a5001e0788323000e0ba2060c1350266075417e407780ee00440818003018230cc61880ed02da308a060c077018207741ed80110206000c175817f0006004408182870472032c01580d70b06) (q (ReplayFast.packedGroup 6 0x2daa00ac003002900ee05a8467006e041c0038003050e00ec1428cd901760dcc046868d06aa0d745c282d9039a1aa42f9800f157902ee64886a917060d4c646403b806e001c05e802f074e03040f083730d1a1a7c325820d02c205d405d803b018f035c0cd40c18176303a05ec0bb168102e665b88eb055102361b9808d06a102d608e80b4811b077404640b5814e02d40038bf6816b029c01b800716820e9c60781e106e61a3434f864d041a33a40be81f905e62a72018c42719b21a341d3802f0061029e01b80ba80f304e4033c0ad029d00ee03a8ae6806f000c082803b006e000c21584a5000e31ac2338c8680b300bc0158b02806f000c0338d0b0076001c1438b75190e086411c8b11005600dc5e2801100b2013c600403794b2041c01b8173180101ae06b80c680cf019c008803b000e000c1438bc5002e06b4600406780ce00ec0038003050e31ac0178d0b190e08640278015180100de0c18311006d019e01d8063800e2dd201dc0630075019630680a680c7018c000800f0022000c21584a1094a001c03a80650432019c1ae806b075203e2035c4db01ae0734544406797a229bc11d8abc80cb29e45ea823b157d018e001842b094a12840018105000e01d4032802f00c501960838007050e162400585cd014e0d740f88c8f01ae052a031c02b160d013e08380e6806f013c67f8036807700ec001842b094a001c0828b8508ce2daa01dc063002200ea031c003085612842528063020a041c003828700d60d740c880a70656019c005406380ca000c21584a1020e018c003835d17010196003806500ea019a032c00308561284252806480cf2dac0168ac880cb041c1438067001601945c4406b9712119c5b64067820e0a1c024800b16da01961ae80a680930e94083800b009100ee0038003050e00ec5974049811e191443d403b802e06b45a0403186d600c4159403388ca18c4322803a803307740f08c04802b02d421540078066000c0038019002a0414611401580ce005200cc003020a000c21580330032001c06e8bdb002a0044081828700ea2bc401584b101ae161432985b911a630ac0a084a104ba0d746144019800e00cc00a801900922bcc035805918450126003803301ba048402440598022040c143802b01ae16242c2858101821734660813913c2058c0ae815f02ea083406a4049803200540088103050e2bc401580d70b1216142c080c119f2330409c89e102c605940ae815f02ea083403280d100922a8a003c033169a016459b80150022040c0038033000610ac00a8103050e2d2c232812b16ae342c2518b55046e283c1ae8ce90789016601980150022040c00c8ac500d6001c5a5403380f200cc001842b002a00440818287020a01d405a80b9160601645f940b9802a0044065806b15c502d668a8189043a02ec27684eb0266122419682b080f300cc00a8011020601e40038b6680f300cc00a8103050e11940358ac70032049459e406b85e2119400a8011020601aa01bc1e501bd00ce00a801102060a1c019807906e600dc14285bd19b217cc04ec0bd11a500de00a8079006607841b980dd019a00dc2698003020a0272012c02b01ae00942c1409d88560274251812317f9027605d8bf880f300cc00a80110206000c14380b9013a01e40308463016a10ac251800716d902d60ab8b7080c30dcc0ef8103199e168c2138cc50142170c2df859719b2195c0e188d3117e0d5427183df00c21474072407986e60054008828708ca0bc405a80d902560e7403c40b981720054008810301d6001c59d40eb8066134c05d40b980660dcc00a8103050e119406c812b073a109c05c802d00f102ee10e81eb1a2901e608185a30c1a16fc0f08965014202ac0e180e48067000c082800308560a1c00a80330176037403c80eb0946027463c40eb820a03aa03cc033002a05ec03c809d182501e601980bb01ba05ec0bf80150022040c1438239028a29f403c8b2082ff2fec0a28c7882f702ec06e8003085600cc00a8011050e128c090817a81ab0e0c06a80c682f7040c5fd8c7d08c6006412c8b0a817700cc00a8011020602ec0b6c00716dd02ee05d8033002a004423282f1016a01d456640bb806602ec0ab8b6e81b7004400340bb968a0054008810308ca0bc400c806b159900ce00a800308561294250816d01ba02ec04e80150022040c1438007006631ea05dc16d01ba000c21584a5002a0044081828702f60d740e380370322036c05d836b17fa0ac419282b515da0a64258863082f705b406e80030856128425280150022040c143812117f231ec00c83a90432034c584416d800610ac25084a5002a05b404e815716d905b600a812b013a2e220abc0150022040c003414586ba036a095c3a501b30bc423280d881d700cc63e40db802a00440e3803701b60dac318825681c70ea410c80d38056035c069858281b718342f481c881b3005400880d906320b6c31d8641194e335c14b892706a9036615782b3056a0dac45a872c80ef041c015807680c70a1c03140b386e6234c45f81e305a2138c06c80d701b604ac2b081970da218040bd408d8c96194c64d860d025621c44aa401582420052012c5bb01550056059801501c6009404c808c81bb004c0bf408d85e21194009808d028a0d745a186a902ad023600182f108ca00bc075808d0122) (ReplayFast.packedGroup 6 0x119c07c4037851600da052c28b0149054e160815281ab00bc06a415589420552057c289015d06165a781dd167d060e1f883f3090d06061ba806e82fb05f4571417f95f2003c581417d801e2b7a0bdc3cd07da347a063c02b018d05ce21b81ac82db0f544304159836205620b3cd31035206ba07ac571127103ce5f98c6904ce308a011c31d004501ee1828301064201ec1e8806e81b30ac406c82ae81ab03d407980d482a7024c07382ae81fb0c6407e413183c2035c094c671015616fc350404983c20122091c3f10109040621781008077118c08b864f0075040645388c7057e039a07fc3d501c902ce2b280b281fb0b0415740fb872e082c28640f9874a048a078cc49074e2d82077c9a9015503ae25282d281cf0fc4152833b0109032e0458bc480130cf41a380088037006c06540858036021206dc01b01b5038e00d821c81c3006c09440518036014206fc01b032501fe00d80f0809b006c026407b803601ea037c01b01c100d600d80de80470c04172401d8866183a00dc0ff0036040434b401b81c600d407380ef1462105c21080350e26006c0738034803725dc037899101d6008c106810101f603f413b841701fe007400d832d02621dd43a287a110aa0ce40d1807f0b5e33842ce89bd10b200ac2ab84a7142a01b407c81d7007104c6037816c81d700d4171840f04f6040407e827f01fe29fc344801d003604c419684a302ce12540ac403581c600d41be8976806b054c10380e3006a0a2c518403581c626f40b9899101ae09ec07d826f142a03ac00689e306de27f40f381dd006a206a075c0e302e626440a989bd05ca0c64075417380de054e071834b132203ec4de80d702e60e1c4218153146105ce0718a2d06fa25dc17b8a3482db264406b89bc81d7034c02b80ea82a30dcc0a8403d81ae135c08f4035820203f401e80350e6505ae006814082cf040407f801d1a26006a0a8c28b02a20d520abc0f71105054e4de83a7145905460058652829719c4018c657022d004e0098030825b004c0964025802600920a2c013096105060098ca2815f004c057412b80260ae2092c0130765027e009809e8247004c4824121802612da045c0130115047e0098588823b004c2d1411780263312083c013193d041600984268207004c33740f7802617ca005c013001503ae009838281a7004c06940e78842105c18640e5894a0822071c00f002a286a06eccd90c8613ca06dc36306ca038206cc3f106f103561d380c481a305a40a9811e80d700ac03540cb831a059a060c0c1019303241d383a91899032662b83ab188503065b28b5b074a2d6205fc0bf166a2cac1d28b28817f34741d583a9176d01261b98049015502f61bc838f055d02ee1ca850a80bf0ca42b3405d80ba342c02f8203085e144205cc3a508ce1482042c2a7054a0e340424039878e00e2040c3310575013e216804e803f020400f407180e214c2059c009091a0d0c06140a7814e10b401f40a784ea04bc164815107e2117c1c88378814b041c071409d82a204d2024c5b90c960d5201bc1e1020e00dc2f8860b0091026645f805712c902561648090811f00ac06b81dd00d902362cb894480ef189c270406181e603dc052404f8942141c264403b88c6060201bc03b0be5003e00a800f002a001c0308c3f009e001c1b9803700260a1c0b5406180c20054007c011001e001c0018aa7174a288411d4061802a001c03080070006342c6208013050e160c66b8b5104ba0d743078c3c80c32d44017802b184e08e457a4059874e194c32289330fa5013e0038b50806f28840788c26803309a40af401580c200dc008801903ba001c00a8107050e0a1403b85f3162200bc11c8c6a806f000c0038015006e003c52c8bc504762ae201bc007002a2dd400c81dd178a013c017802b18d608e4588401980c2023400c80a7002a00dc60280110006041c1438075020a2fcc02c84670b06301c65b8d0711be300a00cc08d00c2000c01b8015050e029c00c80a10bc2071c10c8c031a0e301a046c007002a3004003801501322f12030c007002a2dd2027c10700060a1c05c85828093045c663403b86e6018200ac015002200ec143804f06e60124047828500c316f466c809c8093013c01d801506e6077c008828700c20a1466c83550092146c28f84e30c4e331a024c007170a000c02780150092001c060404f802a004401d82870166013c083802f0129013e059803700760054008810700060a1c03a80db161603240468c7d0056086402740b3807600dc00a8011020e000c14380c9017a04ec233816c802b00ec00a8037000e0a142de8cd901760dcc4698355165e02fc66386051936186c059403b814e005401b810700060a1c065801101a207841b9804900ea0354683803b019a0094576403b80060a1c08380a7006e0054065801101a207841b9804900ea03546838b4701b62cec233803b158503565a1802515d10346008810700060a1c5a280c91826341c60a8219075201d40698aea8197001c5ca40c980220322047c37303c2041c2c1808f0b7632dc05580bf12c9030621584a3170102f65c38d07171502ee0038bd2816b07841b987f4811b341c63c406583c20dcc34680d711710126008835d00ca237a01dc02d009100560e7803b020e001c0018287148a08ec557800f002a2fdc14285f3004e)))) (q (q (ReplayFast.packedGroup 6 0x10cc2088097077612140ae804504810186464842f05660abc15e80b080270a2c0094059857a0f4202bc2ef01d20fe4159405185160a24611404b808630dc1d58c2280870e9c1d48c2c807f16f405e401989ee0dcc0f0807711bd0036071800d003204f4181803e804f015c24c40238a76029410c86ba8033008c03f8b3b004e000400c8b3d05820abc18c8b3b01260dac2328001013e1f140924027805a033a011c03f003200340e380271132181430d80430002008c0288670808700fc01388990c0a186c006800101260dac3388042804f00fc00c81c70002078401180510085008e602802300fe2fca011c0010512008c54c82c1012606641578377004d010e01f81c700320a2c03f802300020b0404982af06320fc40a68bfb03322a5c013c08301b601bc18582a28047009c03c400d80320004217804b167e2ffc00681e118160b0404982af06d60ddc18c814d17ea008c070807b054500360258001085e2cfc02c8bff051600fc0e388990c0a16e4160809306d6055c0068a9b015602a406b80ad00862b9202cc001085e00bc0158bf504722b92025c03f029218142dc81dd0002012c05680a900a30dac049404b807e05243018cc10c0a326c0ee81c70002014402c804b021d01660b1810b0c6e049a028c03f000207740e38147009704e42fb403f80320004219842f007e2df40008433085e012c03f8c74809711940008433085e012c640403f80320004219803f1686300c03f8bf908ca012e1608090807f006401f800108662ddc14582451936040c232807f16d900fe01f8019048a07742f885eb198204f40258001058216f4158836b015602a406b80ad000210cc55d8043162500fe09e8019048a077418385f10bd617bc1b5837306da16f43318cb700c232540dd81bf0386084c0d98449088e15d42808493108900660008433085e00fc00c8c0d19120144049836b060d01461d18000803300fc00081c70032099c5a0806511be1d7c607820d043230440af816300a2179c2f28cd90cea01641ab82c101260a8c157836b00f61a345fb4051822a00340cc8a9d00a2007a032c03f0032099c0008b410c0a182c2dc8cd90582024c157836b06aa1a341cc8bf704720b9c573807b01ae02f460740598852094c66e4019807e00042178c09000210bc0a481dd0c0a182c2dc8cd916f6024c1b580ab0d1a035c00c403f800210bc600803f18fd006600c8c72807f099c001830880330004217823916310006000806900060064071807f17ca00fc03a80711672035c1d3804917de037c03585d300b211945f5401980ea01c400c803f000601fc060806501d6312c5ac813d03be25d41b980d701dd019603a80710516000c032813504ce091404e83c2826b01d403883a7026904de0ef823480cb2ecc0328b268233035c02440c180fe006400180c116b204641068219003e3132060c07500e200b4060807f003200fc00181dd026a2c9c0c680d708ce01b40638bb4826b0774016828b000604f41338245055217c42f7800d0b7a174466c80dd196e33742328c9503760f0c11381bf01ae062c0ca80c4818301fc00c803f0516000c060801f041a04641d38b2703ba099c2f0846507850466001839f01d5006600c80e300062fac59c800301c601fc5f2818f007d037e1068219003e2fc200cc03f01be01d403881dd050a00642de816902de04640c580ad0461037e145813b00fe04240018b5908ca0b2a01fc0e300062f9c03f8c430512037c01f40bd86e607840554009855e0acc1c78135017a00240584135881602c2000c00100d1037e0768c50818f083400f409d993611940814071800601a40638003013a038c0388ade813b000c04e80c780fe2be204ec0030137119457f4071851204ea034c0031832000c5a4807f000630740c78c1680cf0dac23d8465183900fe0018c188027119c009401f885201c2000c0030002026c218803f03aa07745c78137026a113c157842903c22ecc22681928003019c01f81e103ba076c0eb81d5013610b4001809d17d62fb44ff89fb17de09d4164812f038e0b1418c836b018e192c32486530b523304306823f03720004006820d152a05840af8b3902ea058c10786770272050c00f819f00d22b7a063c00305160d541cc8b390d1a2f9411c80df15be2a54015807982ca05aa033c03f03c207740ea809b000610a45f38c55026a04dc226844f09e21214157403f81360644033842d0006314c44c86031982181464d85b9007e04bc5f3836b015202b40a781390cee07dc09340678322026c216800300ea01e40ba815d02c2058c10681bb0c0a180c2dc8cc100ce0d3405480ab015a035c0a7826d1601019e5b08677025e04e41b58067015101e62168003007e04bc1b580c716c22ce444c86050b72326c03c40c7825e0dac216803f000603340b685b91936031c56f8079824e01e4054416d885a000c21486050c9606ec44c8355041a319c1cc80f102be14d40b682e6832f11940094193890a13c20c8c09b0862000c1178bad164e03ac0c7c465031b0a2c00940eb80fe2eaa04dc0031836000c5ae8003189e01d457e807f188a0634106842904320e9c62f80d700923174038c09b0aca01c4075418d8006313c0018b5d000601fc62283a70006038c03a8be915fa01ac2e882851835062627b8a3b0ce100f6015803c81f3) (q (ReplayFast.packedGroup 6 0x119c5a4804f012e2d82027cb6508ce01940348cd90d6e04b4514835706d6013c0aa85390ab202e204bc17100d5024e00180918002342a006c00f00a10016002800c811700140a5403d800a00f2042c00501a5020e00289f080fb00140d64025800a009203dc005034d01e6002814480ef001412a4073800a0502038c00500f901be002811e80d7001408b4069800a041a032c0050209018e002810280c3001407b400b800a002a02fc0050bc1000e01d800280bb0b0402e403b81260b04157800101cd000e022800300c22d8c5b28b271672014402f8b5d000a00ea02fc00500be2d92030c00f00c5017602e82b080bf119c08b8cd7025e01761b58a2880b700140818c9b048900ee09e803b0b2e25d2023c46708ca2e12013c46516bd000e0018027008e003c5b14047808e003c59c4047808a003c5ae8b27027a2d240ef804716bd01660008d06804f2de45ad80031656009c026c0071681009e0228b73169a009c5ba404788ca015a013c1df08ca04f402b4003808a2394028800316662d8c5c3835d036e2e0a001c8e5008a000c5b08b2716722d7c0268cb704222d22001c04511ca0144001802716822d0c23282f1008d009e008802706ba06dc5a881c70169009e5a98b8108ca0162001c005165e2cc4232835d022e04140138cd700b60ad41a8808b06d6000a02cc005020a333c1068349005a2b2a028c06316b50116071805f00a2016402e84371a16011202fc0051676016402e8173169501765948b3b00ba2da402f8b6d04ce2d2a02fc04b00b1011602c8b3b16ce2dbc02f8437169623341ab898f016a192c0de8c9b008a34d202fcb6f00b22d9c5948b4b00be2da400c804b16d9017e5b382cd123e0d5c05a81c700e62db202ec10100b32d640078b6680af001426c4053800a0282028cb7108c62daa010c02101f6117a026c00508ca045a021c00f000e0054618402381c62f92002c28700fe010c00280010cb10016002809300990016026800500460d1418740238046013603f8289050e0a2c621402380460a7414f88cc8047014c1508123055d001603f828700860404143804305820a2c144800518de31a4143804318d6008c638804d18da056c29d84f70e560f5c1e9805e809b0a1c0398042800b0a1c021804b00460ddc1ba81f500a20a1c02188c9000a01744988158800b0a2414582870086232402b837503ea31ac0118c7118da14ec00287210e560f542a8870d048611dc379400585120a2c14380431192015c6368c6900b20b04144828b050e010c4648c6b004631c4636853b18d204e400282af009a2edc08985e50cea12d41ab805f0e4a10f4381405f87aa0a8a02cc2890516015c635802318e214ec256805900be10f439283d30e31017e38183d30e01016614382c100850146144828b18d631c4636853b050e010c13982050aa21be439584ad0e36232406d402380fe008c02882870086232402c805d9a62030c0d8813280b30a1c03f80431192060c06d8059092a008a02cc2ab00a50146143807f0202010a011c28700fe010c080828b051201fc02c8c6f00460a1c021805118da0dac02e804d086e046c1f982c101090176144828b18d22fcc0f98bb680b30a2c144807f050e010c0288c6d094a342c452843701e62eda011c07f00a2016425282870086342c452831f086e008a02cc41908160de202bc3770301014e00082a680a301fc143878b0085012e1608072808b04e44ba404385160a24621404183aa062201dc467023900c60178467014500b6144802d01ed009e23282f1020a354414a402388721594219842f016602dc209840b05ca0ed41dd400d89ee00c426f400386320ab2000c001086e000c0068b25004e01fc5cf818f1741000e03a80e3000210dc006800300fe009c01180d715ae063c56a4023804e0034000843716462cac594828b01d9000e00088c9085e038c0b3803b00ae01fc00088c9004e0034219842f086e000c022848909160fdc06d80230492010c0f6800d000210dc18c807f004e10bc02082b101b220641b58391104610f45e18bb9029a2cb2020c2c10001008e02080bf0046012c42781dd0ad6207c0f3820303fa07fc42b88150ff210fc256824e808b015c03f8001004e00342198437008a010405f802303ba207c029825f03ce08042fb4023817e2e5c5c88acf17262c8c5cd84650045012e0f68043103d01160ba8057000223240068433085e10dc214806100be121406d8045009605ec16082a2809707b42978537047a083430e82a301760aac02581e1103a209c26a88228097161c5cc404580022324219805900ba01bc15582a302f603fa01dc05700fe0004464800d086610dc01d806100be036c071804500b2017400f82ab043e0a8c30e817b01c901160f68821008707740f08b988077010405f8854804f0004006843700060b2c03a8ad901ae00ac1618bc500fe2eec1d3804917a6009c0718b94804f2eec1d381dd002601b40638bd4801b00042178433001a038c03a807f008a009c028803b15e62d346188c370056012c23180fd025500ee01d8b57032e310201dc3a508ce004c0828ac5005a0372013c051184630945ed8b4b184e30a4616813d0086118c013803a808b000404980011192018419480db05560a8c0bd804501b203fc037404580020184464832901b601fc15582a302f6) (ReplayFast.packedGroup 5 0x160ef805300be022c0028057038a070412583e1027e03d200ec07500fe000c003802d0022008400e8b0f15e62bec0258050803b0084016801100fe001c00e8001005600dc12282670be2336434683731a16341c590403782a62bf2015c001006d0086016801100fe001c00e8001004200ac0ee80d70072091413385f10b7a02ac1b58d0705620b04629403982a6313a015c011005e0e9c01581dd01ae091413385f10bde16f42e88cd9196e062c0628cdd192a06fc01c402b874e004400080d70092342c0a98c5c804300b400880010042054c60c4021805a0044010813d01ae00ac048800102a63082010c07f000e007406b802106e6234c675868c805b01fc003801d005e00b4032802f0002003c0238afd015e0d5c466403782a62bba016c07f000e0074000803d006e0134016860b0be202646858c82806f0134007802d0c1600046858037029231743c58c8a807b001c01e804d185d00f6003807f003a00bc03785cd005a19f42f88513074e03540a8803d010a08a4010813d19561b040bc817703b2086c30983b70c31008600380011a1630ea00ec01d0022008401f817f160a012c031403f8022013c00080d71a16341c02d824504ce17c401f8c7880b7054c622404f98d2310c025826718d900ae1288974804300040a98c16803b0004010801d160a04f46858b0b1a0e04dc584401d800200ac03085f11a16341c00e402195e20134612400780fe0084003804f02022bec04d8094809f01fc0108007009e040402d805d025e035c0ee836b015623942dc8c530c0a052202ec10100020e9c097809506d611941aa8d0b00ba318202dcc1904ea04bc18c8066809f00bc00586530202013c02d812e809f3064097836b0d19001e007804f000e2c42027c015001e00046858c35002204bc1b5804e804304040348001182e0b244728d0b1892312c0108139026d01a6007800718d5016e1b5805a80bb194c306864b193625f40868954803b007402e4065808e2c3a031c2671611017663a8c79027a25f202dc1dd00490076030860b038e00743af405184ce2c4a027c1e300490136015804780c20442014c029151901060d58188803b1ae4039400d82720102001c0e3008a000c049800d003a016c5a3401d80062cf2006c003009a2ce2001c0510126000c027800d008a0194023801d00c601ac64d8cd700ba09145ab4065808a00340288093166a016e233806b19ae017200ecb2d16fa2dfc5a781c708ce06140294003801a00740014051809e00345958b73169a012c1338b76809f0404006c093009e01140068b2716ca2d745a4846700b5013e0498051000601140068b2716ca))) (q (ReplayFast.packedGroup 4 0x1c011400b8076001c61180151885001e01d80750016003c003803d0017001c0218c188013183404640078012001c00a800b004a0632005c089000203441888187033a00d400d856880130054005800717ce2bec0048c5518a21194008800d18ad0046685801f041a020a004c089005e077c02a8aab18a2119403b82f718ae048418c800880170a04003c00700320084071802b0016004c5d4400b8022004c017800b0c8a0f24620402b97422f7461b8af30022119c03d40218032001c071800f00422e4c56b800d179500860188011162e01c40198c868033001c0718025031a315c57d8c1917ce003601781dd0055001e048800d014e04bc1b58275063200640078019005e032c0038011180a05f40108bdc803300e40a68bb1000e2faa006c019001e006402c801518662e846178af3186a004400e807917ba19fc350800c8033016400c8c19173a308460d8aef183e00741b980d717b2021c0944019807e063423283a7008200645d98baf15a60dcc0984019803a316400c80e317dd0106580811918c900fe5d68c55189e00e462988df03c21814335861b008100f60c78c1c80732f9c00e8bac805300bc014403788c6311a016c05710e2014a015c0d704320eac036402588ca119c631402183c20092006c423001a345200ec1090039) (q (ReplayFast.packedGroup 3 0x1c005800316b600045468029000a2d945af82f701f100160028d0b16c6077c013802c800b144c5ae800100522a3408489bb01020b2c23282f7024a0c64157800504fa2d8a000c0010399002600a80088017022400140098012001c59c40098002001c00b8002800f00ec003800b0012003c60b40098026003400080070012342c0648c4d043201d40478af88013003400080070016312c00c8bab003600440448c4b188a077c1b980090ca61a841aa86710d5203c200dc007001600340008c4b003201f45d5401983be00746268219019a331c1b58605025e326c3608c44801b0034009c00f0015004601b8c4c801b) (ReplayFast.packedGroup 0 0x1fc01d8001000e010c5a44001800e011401d80150012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23158 : (runProg 6 (evenMask 217) (s23158,get4 s23158 0) p23158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h57 h68 h69 h74 h75 h85 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have good : Claims4 f s23158 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5221,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1445 96),Z6418,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2462 48),(R (R Z7613 u105 105) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3540⟩,⟨⟨(R u68 Z380 68),Z5415,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1656 96),Z6708,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 Z2822 119),(R Z7820 u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3810⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5745,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1951,Z7134,Z1951,Z1951⟩,Z3075,Z4563⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z6084 u118 118),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2249 48),(R (R Z7480 u77 77) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317,Z4989⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5254,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u85 Z1507 85),(R (R Z6514 u89 89) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2485 112),(R Z7695 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3618⟩,⟨⟨(R u11 Z522 11),Z5498,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1755,(R Z6982 u89 89),Z1755,Z1755⟩,(R u113 Z2921 113),Z3857⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5807,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u99 Z2014 99),Z7170,(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R Z3126 u57 57),Z4711⟩,⟨⟨(R u32 Z1219 32),(R Z6152 u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2308,(R (R Z7515 u89 89) u105 105),Z2308,Z2308⟩,Z3339,Z5068⟩⟩,⟨⟨⟨Z287,Z5276,Z287,Z287⟩,⟨(R u96 Z1559 96),(R Z6604 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2647,(R (R Z7726 u89 89) u118 118),Z2647,Z2647⟩,Z3666⟩,⟨⟨Z638,Z5630,Z638,Z638⟩,⟨(R u99 (R u68 Z1848 68) 99),(R Z7068 u77 77),(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,Z2985,Z3876⟩,⟨⟨(R Z1010 u4 4),Z5859,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u112 Z2067 112),(R (R Z7418 u77 77) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3166,Z4773⟩,⟨⟨Z1311,(R Z6318 u77 77),Z1311,Z1311⟩,⟨(R u48 Z2351 48),Z7545,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433,Z5132⟩⟩,⟨⟨⟨Z314,Z5309,Z314,Z314⟩,⟨(R u32 Z1628 32),(R Z6648 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2679 u115 115),(R Z7761 u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3759⟩,⟨⟨(R u11 Z742 11),Z5701,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1897,Z7099,Z1897,Z1897⟩,(R (R Z3023 u51 51) u57 57),Z4041⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5930,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2162 u10 10),(R Z7450 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3235 u55 55),Z4893⟩,⟨⟨(R u11 Z1376 11),(R Z6360 u89 89),(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u48 Z2407 48),(R Z7585 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5231,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1457 96),(R Z6424 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2472 112),(R Z7618 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3559⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5453,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6896 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7834 u118 118),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3823⟩,⟨⟨Z883,Z5750,Z883,Z883⟩,⟨Z1959,Z7149,Z1959,Z1959⟩,Z3082,Z4605⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z6110 u77 77),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2260 48),(R Z7487 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321,Z5050⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5258,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1522 32),(R Z6528 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2508 113),(R Z7709 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5506,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6989 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2958,Z3861⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5811,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z7403 u77 77),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,Z3132,Z4721⟩,⟨⟨(R u96 Z1236 96),Z6164,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2314,(R Z7521 u89 89),Z2314,Z2314⟩,Z3384,Z5072⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5288,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1575 32),Z6618,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7745,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3697⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨(R u99 (R u68 Z1854 68) 99),(R (R Z7077 u77 77) u118 118),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,Z2993,Z3880⟩,⟨⟨Z1017,Z5864,Z1017,Z1017⟩,⟨(R u112 Z2074 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3180,Z4781⟩,⟨⟨(R Z1330 u10 10),(R (R Z6324 u77 77) u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2364 48),(R Z7550 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3439,Z5141⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5359,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1638 32),Z6668,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2736,(R Z7797 u105 105),Z2736,Z2736⟩,Z3763⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5706,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7104,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3035,Z4247⟩,⟨⟨(R u85 Z1122 85),Z5950,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2183 u105 105),(R Z7462 u77 77),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R u119 Z3252 119),Z4910⟩,⟨⟨(R Z1408 u89 89),(R Z6374 u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2411 48),Z7591,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3496,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5238,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1476,Z6444,Z1476,Z1476⟩,⟨(R u112 Z2477 112),(R Z7626 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3566⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5472,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨Z1725,(R Z6952 u105 105),Z1725,Z1725⟩,⟨Z2852,(R Z7848 u118 118),Z2852,Z2852⟩,Z3831⟩,⟨⟨(R Z906 u50 50),Z5783,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1973 u118 118),(R (R Z7153 u105 105) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3104,Z4617⟩,⟨⟨(R u119 Z1192 119),Z6130,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2274 112),Z7493,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3325,Z5058⟩⟩,⟨⟨⟨Z247,Z5262,Z247,Z247⟩,⟨(R u32 Z1533 32),(R Z6542 u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2552 113),(R (R (R Z7713 u89 89) u105 105) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5540,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z7013,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R (R Z2967 u50 50) u57 57),Z3865⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5816,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2041 48),(R Z7408 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3153 u117 117),Z4751⟩,⟨⟨(R u96 Z1245 96),(R Z6296 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2335,(R Z7526 u118 118),Z2335,Z2335⟩,Z3394,Z5097⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5297,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),Z6626,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2671,(R (R Z7749 u105 105) u118 118),Z2671,Z2671⟩,Z3704⟩,⟨⟨(R Z697 u10 10),Z5668,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1873,(R Z7084 u89 89),Z1873,Z1873⟩,Z2998,Z3884⟩,⟨⟨(R u68 Z1025 68),Z5869,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7439 u77 77) u89 89) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3205 u118 118),Z4812⟩,⟨⟨(R u74 Z1353 74),(R (R Z6332 u77 77) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2385 112),(R Z7558 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447,Z5146⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5371,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R Z6679 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2744,(R Z7802 u105 105),Z2744,Z2744⟩,Z3769⟩,⟨⟨Z777,Z5722,Z777,Z777⟩,⟨Z1930,(R Z7120 u89 89),Z1930,Z1930⟩,(R Z3047 u115 115),Z4353⟩,⟨⟨(R u85 Z1129 85),(R Z6044 u77 77),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u11 Z2202 11),(R Z7467 u77 77),(R u11 Z2202 11),(R u11 Z2202 11)⟩,(R u48 (R u32 Z3274 32) 48),Z4926⟩,⟨⟨(R u32 Z1419 32),Z6396,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2432 112),Z7596,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5248,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1485,(R Z6504 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2481 112),(R (R Z7690 u89 89) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3614⟩,⟨⟨(R u74 Z504 74),Z5480,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1736 u50 50),(R Z6964 u105 105),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2865 u55 55),Z3848⟩,⟨⟨Z922,Z5788,Z922,Z922⟩,⟨Z1977,(R Z7158 u118 118),Z1977,Z1977⟩,Z3115,Z4659⟩,⟨⟨(R u32 Z1209 32),(R Z6144 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2295,Z7499,Z2295,Z2295⟩,Z3331,Z5063⟩⟩,⟨⟨⟨Z262,Z5266,Z262,Z262⟩,⟨(R u96 Z1547 96),Z6560,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2574 u118 118),(R (R Z7718 u89 89) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3660⟩,⟨⟨Z626,Z5597,Z626,Z626⟩,⟨(R Z1844 u4 4),(R (R Z7017 u105 105) u118 118),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z2979,Z3870⟩,⟨⟨Z989,Z5849,Z989,Z989⟩,⟨(R u48 Z2050 48),(R Z7413 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3158,Z4763⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z6308 u77 77) u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2345 u77 77),Z7540,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3424,Z5116⟩⟩,⟨⟨⟨Z304,Z5305,Z304,Z304⟩,⟨(R u96 Z1600 96),(R (R Z6634 u105 105) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2675 u115 115),(R Z7754 u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3733⟩,⟨⟨(R u11 Z736 11),Z5679,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1891,(R Z7090 u118 118),Z1891,Z1891⟩,Z3009,Z4013⟩,⟨⟨Z1037,Z5883,Z1037,Z1037⟩,⟨Z2138,(R Z7445 u77 77),Z2138,Z2138⟩,Z3211,Z4854⟩,⟨⟨(R u11 Z1368 11),(R Z6344 u77 77),(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u48 Z2402 48),(R Z7578 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454,Z5160⟩⟩,⟨⟨⟨Z357,Z5410,Z357,Z357⟩,⟨(R u96 Z1651 96),(R Z6686 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2754,Z7815,Z2754,Z2754⟩,Z3793⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5733,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1936,Z7129,Z1936,Z1936⟩,Z3055,Z4463⟩,⟨⟨Z1165,Z6064,Z1165,Z1165⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7472 u77 77) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R u112 (R u96 Z3300 96) 112),Z4934⟩,⟨⟨(R u32 Z1431 32),(R Z6408 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2436 112),Z7609,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3514,Z5203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5224,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1446 96),Z6419,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2465 48),(R Z7615 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3553⟩,⟨⟨(R u68 Z392 68),Z5417,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1657 96),Z6712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 Z2823 119),(R Z7821 u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5746,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1954,(R Z7145 u105 105),Z1954,Z1954⟩,Z3077,Z4583⟩,⟨⟨(R u119 Z1181 119),Z6090,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2254 48),(R (R Z7481 u77 77) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318,Z5001⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5255,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6516 u89 89) u118 118),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2487 112),(R (R Z7705 u89 89) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619⟩,⟨⟨(R u11 Z531 11),Z5499,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6984 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2924 113),Z3858⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5808,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z7398 u77 77),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,(R Z3127 u57 57),Z4713⟩,⟨⟨(R u32 Z1221 32),Z6158,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2311,(R Z7516 u89 89),Z2311,Z2311⟩,Z3341,Z5069⟩⟩,⟨⟨⟨Z288,Z5280,Z288,Z288⟩,⟨(R u96 Z1560 96),Z6606,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2648,(R Z7741 u105 105),Z2648,Z2648⟩,Z3668⟩,⟨⟨(R Z639 u9 9),Z5643,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u99 Z1850 99),(R Z7069 u77 77),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2988,Z3877⟩,⟨⟨(R Z1014 u4 4),Z5860,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u112 Z2070 112),(R Z7420 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3167,Z4776⟩,⟨⟨Z1312,(R Z6319 u77 77),Z1312,Z1312⟩,⟨(R u48 Z2352 48),(R Z7546 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434,Z5133⟩⟩,⟨⟨⟨Z316,Z5310,Z316,Z316⟩,⟨(R u32 Z1629 32),(R Z6652 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2686 49),(R Z7762 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3760⟩,⟨⟨(R u11 Z743 11),Z5702,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1899,(R Z7100 u105 105),Z1899,Z1899⟩,(R (R Z3025 u51 51) u57 57),Z4113⟩,⟨⟨Z1095,(R Z5934 u118 118),Z1095,Z1095⟩,⟨(R u74 Z2177 74),(R Z7451 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3236 u55 55),Z4900⟩,⟨⟨(R u11 Z1380 11),Z6362,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u48 Z2408 48),(R Z7587 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489,Z5173⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5232,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R Z6430 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2474 112),Z7621,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5459,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6898,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7840,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3828⟩,⟨⟨Z895,Z5751,Z895,Z895⟩,⟨Z1968,Z7150,Z1968,Z1968⟩,Z3099,Z4607⟩,⟨⟨(R u85 Z1188 85),Z6114,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2261 48),(R Z7488 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322,Z5053⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5259,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1523 32),(R Z6532 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7710 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3635⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5507,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u99 Z1796 99),(R Z6994 u105 105),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2959,Z3862⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5813,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R (R Z7404 u77 77) u105 105),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,Z3144,Z4723⟩,⟨⟨(R u96 Z1238 96),Z6166,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2315,Z7523,Z2315,Z2315⟩,Z3385,Z5083⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5289,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1576 32),Z6620,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2666,Z7746,Z2666,Z2666⟩,Z3699⟩,⟨⟨Z680,Z5658,Z680,Z680⟩,⟨(R u68 Z1859 68),(R Z7079 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2994,Z3881⟩,⟨⟨(R u68 Z1018 68),Z5865,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u112 Z2076 112),(R (R Z7436 u77 77) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3181,Z4782⟩,⟨⟨(R Z1333 u10 10),(R Z6326 u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2375 112),(R Z7551 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3443,Z5143⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5360,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1642 32),Z6670,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2738,(R (R Z7798 u105 105) u118 118),Z2738,Z2738⟩,Z3764⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5707,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1924,Z7105,Z1924,Z1924⟩,Z3038,Z4333⟩,⟨⟨(R u85 Z1124 85),Z5951,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2189,(R (R Z7463 u77 77) u118 118),Z2189,Z2189⟩,(R u119 Z3255 119),Z4916⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6382 u118 118),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2428 112),(R Z7592 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3498,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5240,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1478,Z6448,Z1478,Z1478⟩,⟨(R u112 Z2478 112),Z7630,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3589⟩,⟨⟨(R u74 Z497 74),Z5476,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1730,(R Z6960 u89 89),Z1730,Z1730⟩,Z2853,Z3832⟩,⟨⟨(R Z907 u50 50),Z5784,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1974 u118 118),(R Z7155 u105 105),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3105,Z4619⟩,⟨⟨(R u119 Z1193 119),Z6132,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2279 112),(R Z7494 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326,Z5059⟩⟩,⟨⟨⟨Z258,Z5263,Z258,Z258⟩,⟨(R u32 Z1534 32),Z6548,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2556 113),(R (R Z7715 u89 89) u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z5541,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z7014,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R (R Z2968 u50 50) u57 57),Z3866⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5834,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2044 48),(R Z7409 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3155 u117 117),Z4756⟩,⟨⟨Z1255,(R Z6298 u77 77),Z1255,Z1255⟩,⟨(R Z2342 u105 105),Z7529,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3395,Z5101⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5298,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1581 32),Z6628,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2672,(R Z7751 u105 105),Z2672,Z2672⟩,Z3706⟩,⟨⟨(R u74 Z714 74),Z5669,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1879,Z7085,Z1879,Z1879⟩,Z2999,Z3885⟩,⟨⟨(R u68 Z1027 68),Z5870,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7441 u77 77) u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3206 u118 118),Z4836⟩,⟨⟨(R Z1355 u89 89),(R Z6338 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2386 112),(R Z7559 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449,Z5147⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5372,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1648 96),(R Z6680 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,(R Z7803 u118 118),Z2748,Z2748⟩,Z3771⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5723,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1931,(R (R Z7121 u89 89) u105 105),Z1931,Z1931⟩,(R Z3050 u115 115),Z4359⟩,⟨⟨(R Z1147 u118 118),Z6046,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u11 Z2205 11),(R (R Z7468 u77 77) u105 105),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u48 (R u32 Z3280 32) 48),Z4929⟩,⟨⟨(R u32 Z1425 32),Z6398,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2433 112),(R Z7605 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5249,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R Z1488 u21 21),(R (R Z6506 u89 89) u105 105),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2482 112),(R Z7691 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3615⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5487,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1737 u50 50),Z6965,(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2866,Z3852⟩,⟨⟨Z927,Z5797,Z927,Z927⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z7164 u118 118),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,Z3119,Z4667⟩,⟨⟨(R u32 Z1212 32),Z6146,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2305,Z7500,Z2305,Z2305⟩,Z3333,Z5065⟩⟩,⟨⟨⟨Z263,Z5267,Z263,Z263⟩,⟨(R u96 Z1548 96),Z6564,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2628,(R Z7721 u89 89),Z2628,Z2628⟩,Z3661⟩,⟨⟨Z628,Z5603,Z628,Z628⟩,⟨(R u99 Z1845 99),(R Z7019 u105 105),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2982,Z3871⟩,⟨⟨Z990,Z5852,Z990,Z990⟩,⟨(R u112 Z2058 112),(R Z7415 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3163,Z4767⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6309 u77 77),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7541 u118 118),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3427,Z5122⟩⟩,⟨⟨⟨Z308,Z5306,Z308,Z308⟩,⟨(R u96 Z1601 96),(R (R Z6636 u105 105) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2676 u115 115),Z7756,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3735⟩,⟨⟨(R u11 Z737 11),Z5692,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1892,Z7092,Z1892,Z1892⟩,Z3018,Z4017⟩,⟨⟨(R u85 Z1070 85),(R Z5895 u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2141,(R (R Z7446 u77 77) u105 105),Z2141,Z2141⟩,(R Z3232 u55 55),Z4871⟩,⟨⟨(R u11 Z1372 11),(R Z6346 u77 77),(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u48 Z2403 48),(R Z7580 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3455,Z5162⟩⟩,⟨⟨⟨Z377,Z5411,Z377,Z377⟩,⟨(R u96 Z1653 96),(R Z6688 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2757 u50 50),Z7816,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3794⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5738,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1937,(R Z7130 u105 105),Z1937,Z1937⟩,Z3056,Z4471⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z6072,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2243 48),(R (R Z7474 u77 77) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112),Z4935⟩,⟨⟨(R u32 Z1432 32),Z6409,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2457 48),Z7610,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1450 96),Z6420,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2466 48),(R Z7616 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3555⟩,⟨⟨Z403,Z5442,Z403,Z403⟩,⟨(R u96 Z1658 96),Z6888,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 Z2833 119),(R (R Z7824 u105 105) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5748,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1955,Z7146,Z1955,Z1955⟩,Z3078,Z4589⟩,⟨⟨(R u85 Z1185 85),Z6092,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2255 48),(R (R Z7482 u77 77) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3319,Z5007⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1519,(R Z6522 u89 89),Z1519,Z1519⟩,⟨(R u49 Z2501 49),(R Z7706 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3620⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z5502,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6985 u89 89) u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2930 113),Z3859⟩,⟨⟨Z936,Z5809,Z936,Z936⟩,⟨(R u99 Z2016 99),(R (R Z7400 u77 77) u89 89),(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R Z3130 u57 57),Z4715⟩,⟨⟨(R u96 Z1229 96),Z6160,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2312,(R (R Z7517 u89 89) u118 118),Z2312,Z2312⟩,Z3372,Z5070⟩⟩,⟨⟨⟨Z289,Z5284,Z289,Z289⟩,⟨(R u32 Z1573 32),(R Z6610 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7742,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3670⟩,⟨⟨(R Z640 u9 9),Z5645,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u99 Z1852 99),(R (R Z7071 u77 77) u89 89),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2989,Z3878⟩,⟨⟨(R Z1015 u4 4),Z5862,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u112 Z2071 112),(R Z7421 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3175,Z4779⟩,⟨⟨Z1314,(R Z6320 u77 77),Z1314,Z1314⟩,⟨(R u48 Z2360 48),(R (R Z7547 u105 105) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436,Z5137⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5312,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1631 32),(R Z6656 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u49 Z2687 49),Z7766,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3761⟩,⟨⟨Z748,Z5704,Z748,Z748⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7101,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3031,Z4173⟩,⟨⟨Z1114,Z5942,Z1114,Z1114⟩,⟨(R u74 Z2180 74),(R Z7452 u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u119 Z3248 119),Z4903⟩,⟨⟨Z1404,Z6370,Z1404,Z1404⟩,⟨(R u48 Z2409 48),Z7589,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3493,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5233,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1466,(R Z6432 u118 118),Z1466,Z1466⟩,⟨(R u112 Z2475 112),(R Z7624 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5463,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨Z1712,(R Z6936 u77 77),Z1712,Z1712⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7846 u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3829⟩,⟨⟨Z897,Z5758,Z897,Z897⟩,⟨(R Z1971 u118 118),Z7151,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3101,Z4611⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z6120,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2269 112),(R Z7490 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3323,Z5056⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5260,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1531 32),Z6538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2550 113),(R Z7711 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨Z565,Z5508,Z565,Z565⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z7009 u105 105),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z2962,Z3863⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5814,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2035 48),(R Z7405 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3147,Z4725⟩,⟨⟨(R u96 Z1241 96),Z6168,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2319,(R Z7524 u105 105),Z2319,Z2319⟩,Z3388,Z5087⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5290,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1578 32),Z6622,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2669,Z7747,Z2669,Z2669⟩,Z3701⟩,⟨⟨(R Z694 u10 10),Z5661,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u68 Z1860 68),(R Z7080 u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2995,Z3882⟩,⟨⟨Z1019,Z5866,Z1019,Z1019⟩,⟨Z2084,(R (R (R Z7437 u77 77) u89 89) u105 105),Z2084,Z2084⟩,Z3182,Z4783⟩,⟨⟨(R u74 Z1347 74),(R Z6328 u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2376 112),(R Z7552 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3445,Z5144⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5362,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1644 96),Z6672,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2742,(R Z7800 u105 105),Z2742,Z2742⟩,Z3765⟩,⟨⟨(R Z774 u77 77),Z5712,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1925,Z7106,Z1925,Z1925⟩,Z3041,Z4337⟩,⟨⟨(R u85 Z1126 85),Z6030,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u11 Z2193 11),(R Z7465 u77 77),(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3260,Z4920⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z6384 u118 118),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2429 112),Z7594,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3500,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5242,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1479,(R Z6494 u89 89),Z1479,Z1479⟩,⟨(R u112 Z2479 112),Z7632,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3595⟩,⟨⟨(R u74 Z498 74),Z5478,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1733 u50 50),Z6961,(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2856,Z3842⟩,⟨⟨(R Z908 u50 50),Z5785,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1975 u118 118),(R Z7156 u105 105),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3108,Z4633⟩,⟨⟨(R u32 Z1203 32),Z6138,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2285 112),(R Z7496 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327,Z5060⟩⟩,⟨⟨⟨Z260,Z5264,Z260,Z260⟩,⟨(R u32 Z1535 32),(R Z6550 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2557 113),(R (R Z7716 u89 89) u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩,⟨⟨Z621,Z5583,Z621,Z621⟩,⟨Z1818,Z7015,Z1818,Z1818⟩,(R (R Z2971 u50 50) u57 57),Z3868⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5837,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2047 48),(R Z7410 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3156 u117 117),Z4757⟩,⟨⟨(R Z1275 u9 9),(R Z6300 u77 77),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7530,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3397,Z5104⟩⟩,⟨⟨⟨Z300,Z5303,Z300,Z300⟩,⟨(R u32 Z1582 32),(R Z6630 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2673,(R Z7752 u105 105),Z2673,Z2673⟩,Z3708⟩,⟨⟨(R Z721 u77 77),Z5671,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1880,Z7087,Z1880,Z1880⟩,Z3005,Z3886⟩,⟨⟨(R u68 Z1029 68),Z5871,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7442 u77 77) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3208 u118 118),Z4848⟩,⟨⟨Z1360,(R Z6340 u77 77),Z1360,Z1360⟩,⟨(R u112 Z2388 112),(R Z7560 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451,Z5152⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5389,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1649 96),(R Z6682 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,Z7805,Z2749,Z2749⟩,Z3773⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5724,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1932,(R (R Z7123 u89 89) u118 118),Z1932,Z1932⟩,(R Z3051 u115 115),Z4361⟩,⟨⟨Z1148,Z6048,Z1148,Z1148⟩,⟨(R u99 Z2223 99),(R (R (R Z7469 u77 77) u105 105) u118 118),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u48 (R u32 Z3283 32) 48),Z4932⟩,⟨⟨(R u32 Z1426 32),Z6400,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2434 112),Z7606,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3510,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5252,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1490 u21 21),(R (R Z6508 u89 89) u105 105),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2483 112),(R (R Z7692 u89 89) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3616⟩,⟨⟨(R u11 Z518 11),Z5489,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1749,(R Z6966 u118 118),Z1749,Z1749⟩,(R u119 Z2876 119),Z3854⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5801,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u99 Z2004 99),(R Z7165 u118 118),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3121,Z4693⟩,⟨⟨(R u32 Z1216 32),Z6148,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2306,(R Z7512 u89 89),Z2306,Z2306⟩,Z3335,Z5066⟩⟩,⟨⟨⟨Z265,Z5270,Z265,Z265⟩,⟨(R u96 Z1549 96),Z6568,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2645,(R (R Z7724 u89 89) u118 118),Z2645,Z2645⟩,Z3663⟩,⟨⟨Z633,Z5606,Z633,Z633⟩,⟨(R u99 Z1846 99),(R Z7028 u118 118),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2983,Z3874⟩,⟨⟨Z993,Z5853,Z993,Z993⟩,⟨(R u112 Z2061 112),(R (R Z7416 u77 77) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3164,Z4769⟩,⟨⟨Z1307,(R Z6310 u77 77),Z1307,Z1307⟩,⟨(R (R Z2347 u77 77) u105 105),Z7543,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3428,Z5125⟩⟩,⟨⟨⟨Z309,Z5307,Z309,Z309⟩,⟨(R u96 Z1602 96),(R Z6642 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2677 u115 115),Z7757,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3756⟩,⟨⟨Z739,Z5693,Z739,Z739⟩,⟨Z1894,(R Z7096 u89 89),Z1894,Z1894⟩,(R (R Z3020 u51 51) u57 57),Z4029⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5922,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2144,(R Z7447 u77 77),Z2144,Z2144⟩,(R Z3233 u55 55),Z4874⟩,⟨⟨(R u11 Z1374 11),(R Z6348 u77 77),(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u48 Z2404 48),(R (R Z7581 u89 89) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3456,Z5163⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5413,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1654 96),Z6702,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2759 u50 50),Z7817,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3799⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5743,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1941,Z7131,Z1941,Z1941⟩,Z3068,Z4505⟩,⟨⟨(R u85 Z1175 85),Z6080,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2247 48),(R Z7476 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112),Z4936⟩,⟨⟨(R u96 Z1440 96),Z6410,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2458 48),Z7611,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3536,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5230,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1452 96),(R Z6422 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2471 48),(R Z7617 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3557⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5451,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6893,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7826 u105 105) u118 118),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5749,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1957,(R Z7147 u118 118),Z1957,Z1957⟩,Z3080,Z4601⟩,⟨⟨(R u85 Z1186 85),Z6100,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2259 48),(R Z7486 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320,Z5028⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5257,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1520 32),(R Z6524 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7707 u89 89) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3632⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5505,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6987 u89 89) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2946,Z3860⟩,⟨⟨(R Z958 u51 51),Z5810,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u119 Z2019 119),(R Z7401 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3131 u57 57),Z4717⟩,⟨⟨(R u96 Z1232 96),Z6162,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2313,(R Z7519 u89 89),Z2313,Z2313⟩,Z3382,Z5071⟩⟩,⟨⟨⟨Z293,Z5287,Z293,Z293⟩,⟨(R u32 Z1574 32),(R Z6612 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7743 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3680⟩,⟨⟨(R Z644 u9 9),Z5649,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R (R Z7075 u77 77) u105 105),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,Z2990,Z3879⟩,⟨⟨Z1016,Z5863,Z1016,Z1016⟩,⟨(R u112 Z2073 112),(R Z7422 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3176,Z4780⟩,⟨⟨Z1316,(R (R Z6322 u77 77) u105 105),Z1316,Z1316⟩,⟨(R u48 Z2361 48),(R Z7549 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437,Z5140⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5353,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1636 32),Z6664,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2698 49),Z7767,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3762⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5705,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7102 u118 118),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3032,Z4181⟩,⟨⟨(R Z1116 u21 21),Z5946,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u74 Z2182 74),(R (R Z7461 u77 77) u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u119 Z3251 119),Z4904⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z6372,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2410 48),(R Z7590 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3495,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1472,Z6440,Z1472,Z1472⟩,⟨(R u112 Z2476 112),(R Z7625 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5470,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨Z1723,(R (R Z6941 u77 77) u118 118),Z1723,Z1723⟩,⟨Z2840,(R Z7847 u118 118),Z2840,Z2840⟩,Z3830⟩,⟨⟨(R Z905 u50 50),Z5760,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1972,(R Z7152 u105 105),Z1972,Z1972⟩,Z3103,Z4613⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z6128 u89 89),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2273 112),Z7491,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3324,Z5057⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5261,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1532 32),Z6540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2551 113),(R (R Z7712 u89 89) u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5537,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z7011 u118 118),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,Z2965,Z3864⟩,⟨⟨Z967,Z5815,Z967,Z967⟩,⟨(R u48 Z2039 48),(R (R Z7406 u77 77) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3152 u117 117),Z4750⟩,⟨⟨(R u96 Z1242 96),(R Z6294 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2329,Z7525,Z2329,Z2329⟩,Z3393,Z5093⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5293,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1579 32),Z6624,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2670,(R Z7748 u105 105),Z2670,Z2670⟩,Z3703⟩,⟨⟨Z695,Z5662,Z695,Z695⟩,⟨Z1871,Z7082,Z1871,Z1871⟩,Z2997,Z3883⟩,⟨⟨Z1024,Z5867,Z1024,Z1024⟩,⟨(R Z2105 u9 9),(R (R Z7438 u77 77) u89 89),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3184,Z4797⟩,⟨⟨(R u74 Z1350 74),(R (R Z6330 u77 77) u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2377 112),Z7554,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3446,Z5145⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5368,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R Z6678 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2743,(R Z7801 u105 105),Z2743,Z2743⟩,Z3767⟩,⟨⟨(R Z775 u75 75),Z5720,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1927,(R Z7118 u89 89),Z1927,Z1927⟩,(R Z3046 u115 115),Z4349⟩,⟨⟨(R u85 Z1127 85),(R Z6042 u77 77),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u11 Z2199 11),(R Z7466 u77 77),(R u11 Z2199 11),(R u11 Z2199 11)⟩,Z3264,Z4923⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z6392,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2431 112),Z7595,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3503,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5247,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1482,(R Z6502 u89 89),Z1482,Z1482⟩,⟨(R u112 Z2480 112),(R Z7689 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3613⟩,⟨⟨(R u74 Z501 74),Z5479,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1735 u50 50),Z6963,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2864 u55 55),Z3847⟩,⟨⟨Z920,Z5786,Z920,Z920⟩,⟨(R Z1976 u118 118),(R Z7157 u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3109,Z4641⟩,⟨⟨(R u32 Z1206 32),(R Z6142 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2287 112),Z7498,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3328,Z5062⟩⟩,⟨⟨⟨Z261,Z5265,Z261,Z261⟩,⟨(R u96 Z1546 96),(R Z6552 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2558 113),(R (R Z7717 u89 89) u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3658⟩,⟨⟨Z622,Z5586,Z622,Z622⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z7016 u105 105),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,Z2978,Z3869⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5846,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2048 48),(R (R Z7412 u77 77) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3157 u117 117),Z4759⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z6306 u77 77) u89 89),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7539 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3399,Z5110⟩⟩,⟨⟨⟨Z303,Z5304,Z303,Z303⟩,⟨(R u96 Z1599 96),(R Z6632 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2674,(R Z7753 u105 105),Z2674,Z2674⟩,Z3710⟩,⟨⟨(R u11 Z735 11),Z5677,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1881,(R Z7088 u105 105),Z1881,Z1881⟩,Z3006,Z3981⟩,⟨⟨(R u68 Z1031 68),Z5872,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2136,(R (R Z7443 u77 77) u89 89),Z2136,Z2136⟩,(R Z3210 u118 118),Z4850⟩,⟨⟨(R u11 Z1363 11),(R Z6342 u77 77),(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u112 Z2389 112),Z7564,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452,Z5156⟩⟩,⟨⟨⟨Z353,Z5395,Z353,Z353⟩,⟨(R u96 Z1650 96),(R Z6684 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,(R Z7809 u118 118),Z2750,Z2750⟩,Z3774⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5727,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1934,(R Z7125 u89 89),Z1934,Z1934⟩,Z3054,Z4365⟩,⟨⟨Z1154,Z6062,Z1154,Z1154⟩,⟨(R u99 Z2232 99),(R (R Z7471 u77 77) u105 105),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u48 (R u32 Z3284 32) 48),Z4933⟩,⟨⟨(R u32 Z1430 32),(R Z6406 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2435 112),(R Z7607 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3512,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5253,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u85 Z1501 85),(R Z6512 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2484 112),(R Z7694 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3617⟩,⟨⟨(R u11 Z519 11),Z5493,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1750,Z6968,Z1750,Z1750⟩,(R Z2892 u118 118),Z3855⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5806,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z7166 u118 118),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z3125,Z4697⟩,⟨⟨(R u32 Z1218 32),(R Z6150 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2307,(R Z7514 u89 89),Z2307,Z2307⟩,Z3337,Z5067⟩⟩,⟨⟨⟨Z272,Z5272,Z272,Z272⟩,⟨(R u96 Z1556 96),(R Z6602 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2646,(R (R Z7725 u89 89) u118 118),Z2646,Z2646⟩,Z3665⟩,⟨⟨Z634,Z5624,Z634,Z634⟩,⟨(R u99 Z1847 99),(R Z7030 u118 118),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2984,Z3875⟩,⟨⟨Z996,Z5857,Z996,Z996⟩,⟨(R u112 Z2064 112),(R Z7417 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3165,Z4770⟩,⟨⟨Z1309,(R Z6317 u77 77),Z1309,Z1309⟩,⟨(R u48 Z2349 48),Z7544,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3430,Z5127⟩⟩,⟨⟨⟨Z310,Z5308,Z310,Z310⟩,⟨(R u96 Z1603 96),(R Z6644 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2678 u115 115),Z7758,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3758⟩,⟨⟨(R u11 Z741 11),Z5700,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1896,Z7097,Z1896,Z1896⟩,(R (R Z3021 u51 51) u57 57),Z4033⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5926 u105 105),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2159 u10 10),(R (R Z7448 u77 77) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3234,Z4875⟩,⟨⟨Z1375,(R Z6358 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2405 48),(R (R Z7583 u89 89) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465,Z5164⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5414,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1655 96),Z6704,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 Z2821 119),(R (R Z7818 u105 105) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3800⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5744,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1943,(R Z7132 u118 118),Z1943,Z1943⟩,Z3074,Z4507⟩,⟨⟨(R u85 Z1177 85),(R Z6082 u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2248 48),(R Z7478 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4965⟩,⟨⟨(R u96 Z1444 96),Z6411,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2461 48),(R Z7612 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3539,Z5217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23158 ok23158)
