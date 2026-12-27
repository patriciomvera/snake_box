import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29972 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 8043618169236979400728) (lf 1597579) (lf 1597579)) (node (lf 16443154597) (lf 9372063002007264231514) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 7453367392674450538516) (lf 1744981) (lf 1744981)) (lf 16846315731)) (node (node (lf 46732801155093) (lf 7527046288075924013086) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 1157562553523453978) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 9076707896060143026202) (lf 16711885015) (lf 16711885015)) (lf 69827377979483)) (node (node (lf 1288081174635479071) (lf 8855220876281263800364) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 125908377247941) (lf 1126008769299300422) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 9224254833649393369126) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 3020201997) (lf 9298077849736501100602) (lf 3020201997) (lf 3020201997)) (node (lf 6241755205) (lf 8781397853597086302220) (lf 6241755205) (lf 6241755205)) (node (lf 136905372803241) (lf 9224471024023693590598) (lf 136905372803241) (lf 136905372803241)) (lf 3375481))) (node (node (node (lf 1663115) (lf 8043492070646436053020) (lf 1663115) (lf 1663115)) (node (lf 16577454263) (lf 1157506477490077708) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 9002920916466635718676) (lf 121510330785989) (lf 121510330785989)) (lf 139104933028021)) (node (node (lf 14362591384) (lf 7527109338470707314718) (lf 14362591384) (lf 14362591384)) (node (lf 4228309023) (lf 1044925280483049505) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905947) (lf 7305658340891777351716) (lf 52232909905947) (lf 52232909905947)) (lf 9372081034555501134042)) (node (node (lf 2953117733) (lf 9371873825534146887724) (lf 2953117733) (lf 2953117733)) (node (lf 117661570228418) (lf 1157555961688080488) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 9002956955159259398182) (lf 761945) (lf 761945)) (lf 3473693)) (node (node (lf 7449600047) (lf 8855365006862502707272) (lf 7449600047) (lf 7449600047)) (node (lf 52232104534087) (lf 9076689873965052117004) (lf 52232104534087) (lf 52232104534087)) (lf 8322416716) (lf 3473791))) (node (node (node (lf 918820095555379338) (lf 8043591149838238384156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622839) (lf 738671705165406228) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 8781388854094412939290) (lf 1761367) (lf 1761367)) (lf 69827109511223)) (node (node (lf 49481915793435) (lf 8043735266125826129950) (lf 49481915793435) (lf 49481915793435)) (node (lf 1056831) (lf 909818394999078950) (lf 1056831) (lf 1056831)) (node (lf 9224371956933029675210) (lf 7453376408669798318116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606779068)) (node (node (lf 100617059377319) (lf 8855355985369596788782) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 6124985642184786214924) (lf 14027399365) (lf 14027399365)) (node (lf 2105553) (lf 9224263857341322543172) (lf 2105553) (lf 2105553)) (lf 3522875)) (node (node (lf 7583703057) (lf 8855419052257054507084) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 9076870017950147264524) (lf 16040845519) (lf 16040845519)) (lf 140203907735727) (lf 1144026468625399884))) (node (node (node (lf 113261375897738) (lf 8043708243428550230044) (lf 113261375897738) (lf 113261375897738)) (node (lf 12685107355) (lf 891797393312587802) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 8560172040397571784730) (lf 135804653068487) (lf 135804653068487)) (lf 2039929)) (node (node (lf 85837127663781805736230924) (lf 7600959370658021179432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 945863679390810145) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 9076743930354720194596) (lf 16980353243) (lf 16980353243)) (lf 140204578824383)) (node (node (lf 12416524455) (lf 8855364995867386429492) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 9002704739286475030540) (lf 129207314800843) (lf 129207314800843)) (node (lf 1099005867796758692) (lf 9224471022924181962820) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539279)) (node (node (lf 16241836212) (lf 9372081009808703979598) (lf 16241836212) (lf 16241836212)) (node (lf 14027432081) (lf 7305649324896429572116) (lf 14027432081) (lf 14027432081)) (lf 7584161841) (lf 6862963493724590800912)))) (node (node (node (node (lf 13490135185) (lf 9372080980121890029592) (lf 13490135185) (lf 13490135185)) (node (lf 134702322458773) (lf 9372081028500401651824) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995625029) (lf 9076680871163843870740) (lf 51132995625029) (lf 51132995625029)) (lf 68727597867093)) (node (node (lf 46182978256917) (lf 9297933719155262193694) (lf 46182978256917) (lf 46182978256917)) (node (lf 16980091067) (lf 1157516374705487908) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 9076743924857162055706) (lf 14564368537) (lf 14564368537)) (lf 69277555056730)) (node (node (lf 1318945) (lf 7527109346167288709164) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404162) (lf 1044946175029739594) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070927) (lf 8781541983078813581350) (lf 14967070927) (lf 14967070927)) (lf 3408145)) (node (node (lf 4094009381) (lf 8043744288718243676218) (lf 4094009381) (lf 4094009381)) (node (lf 112713566560397) (lf 7305793435686459179020) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621449384) (lf 9076743951245441122378) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 9371657643955939688476) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577388711) (lf 738678858970333196) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319253) (lf 9224317874148572020756) (lf 134704470319253) (lf 134704470319253)) (lf 139104664461525)) (node (node (lf 1253401) (lf 8043618172535514284062) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 1098968477689872420) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 8781397866791225835556) (lf 50033349713947) (lf 50033349713947)) (lf 9298289549712696230074)) (node (node (lf 125905692598437) (lf 9298140892434703007788) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 1157562558757945448) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 9003056034351061729318) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 16040468655) (lf 9298113886230101524552) (lf 16040468655) (lf 16040468655)) (node (lf 12322920488879407095878) (lf 8781559983183671934988) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1957999) (lf 878288799225069596))) (node (node (node (lf 10671497355) (lf 7600896313666168111132) (lf 10671497355) (lf 10671497355)) (node (lf 12416524441) (lf 1157540562887917588) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822162) (lf 7231871359099246788634) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 65978684325942)) (node (node (lf 120409073885339) (lf 9298140884738121613342) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1071947978161569825) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 9002902910864219226148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 69827243728991)) (node (node (lf 12215238823) (lf 9371873826633658515502) (lf 12215238823) (lf 12215238823)) (node (lf 8560262142083443769540) (lf 7748299120674179547148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990885) (lf 9076707919149887209540) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 16174686383) (lf 9298239989218691383372) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 6125012668180596998164) (lf 7583965263) (lf 7583965263)) (lf 131407411798191) (lf 1144046259834699888))) (node (node (node (lf 1225023082331373585) (lf 8855419025868775440412) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16845889723) (lf 945840589646340122) (lf 16845889723) (lf 16845889723)) (node (lf 5973401685) (lf 9224254827052323602458) (lf 5973401685) (lf 5973401685)) (lf 66528306077785)) (node (node (lf 103914386186381) (lf 9298077839840896450600) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1157555959272161348) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 9224416962136467374116) (lf 14832803997) (lf 14832803997)) (lf 9445881518900173848766)) (node (node (lf 12416524453) (lf 9372080995515052818484) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 7305649320498383061004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 8781560015069509140550) (lf 62129453998121) (lf 62129453998121)) (lf 3539291)) (node (node (lf 31339638464533) (lf 8855419057754612645974) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033618231379) (lf 9002749779680795328532) (lf 50033618231379) (lf 50033618231379)) (lf 132506789224625) (lf 9371720687753653223440)))) (node (node (node (node (lf 13423018128) (lf 6641539521041959993372) (lf 13423018128) (lf 13423018128)) (node (lf 65425170161703) (lf 141300398063649) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158293) (lf 8560181044298291658772) (lf 64327135158293) (lf 64327135158293)) (lf 68177774944340)) (node (node (lf 954862087519273109) (lf 8855220868584682405918) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992669) (lf 1157532867380150308) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 9076843004048964386842) (lf 1794139) (lf 1794139)) (lf 140204713140467)) (node (node (lf 270353) (lf 7822338316140471222316) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 1157560357721391178) (lf 5302198343) (lf 5302198343)) (node (lf 17114587351) (lf 7748542329347709157414) (lf 17114587351) (lf 17114587351)) (lf 3522833)) (node (node (lf 846773498580074636) (lf 9298140900131284402234) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 8781532961585907662860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 9224471026222716846154) (lf 16846282987) (lf 16846282987)) (lf 3416479))) (node (node (node (lf 41784394776589) (lf 7527046286976412385308) (lf 41784394776589) (lf 41784394776589)) (node (lf 3825639449) (lf 1157533965281181708) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 9076870022348193775636) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618513108)) (node (node (lf 1253525) (lf 9371783745845017919518) (lf 1253525) (lf 1253525)) (node (lf 17114325179) (lf 1157562554194542628) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 7305793448880598712356) (lf 121510733439179) (lf 121510733439179)) (lf 68727732084797)) (node (node (lf 125355869667493) (lf 9372026947921477763116) (lf 125355869667493) (lf 125355869667493)) (node (lf 12101532535098593321030) (lf 1157560360137310318) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1826977) (lf 9076897053841562697766) (lf 1826977) (lf 1826977)) (lf 3457321)) (node (node (lf 1071961176731410598) (lf 9372026963314640552008) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040730831) (lf 8560235083095773691916) (lf 16040730831) (lf 16040730831)) (lf 69826438094895) (lf 927848736225869854))) (node (node (node (lf 11745353867) (lf 8855274910680699322396) (lf 11745353867) (lf 11745353867)) (node (lf 4094124059) (lf 738675003700289562) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415303) (lf 8560036932408750424090) (lf 135804250415303) (lf 135804250415303)) (lf 140204444672183)) (node (node (lf 981871590655615114) (lf 9298275992726942973982) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548473) (lf 1157559255793827878) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 8560199067492894195748) (lf 8389369947) (lf 8389369947)) (lf 69826975227967)) (node (node (lf 10920940896786848227366) (lf 9298239972726016966702) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5235114059) (lf 9224038646573628030988) (lf 5235114059) (lf 5235114059)) (node (lf 1990851) (lf 9002956971651933814852) (lf 1990851) (lf 1990851)) (lf 3375433)) (node (node (lf 11879653521) (lf 8855392031758801862734) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 7748326146669990330388) (lf 7583965257) (lf 7583965257)) (lf 1080995317913600174) (lf 6862891436130552741904))) (node (node (node (lf 14026940557) (lf 9298239962830412316700) (lf 14026940557) (lf 14026940557)) (node (lf 4094124085) (lf 1044923634571608090) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 8781541976481743814682) (lf 5973385289) (lf 5973385289)) (lf 113643749955258445145505848)) (node (node (lf 8117288054694580748428) (lf 9298140890235679752232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 909835981346619425) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 9224480012531250675748) (lf 6376087639) (lf 6376087639)) (lf 1056889)) (node (node (lf 8560118009301034123428) (lf 9298239977124063477814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 8781388846397831544844) (lf 1679437) (lf 1679437)) (node (lf 61579698176040) (lf 8560235114981610897478) (lf 61579698176040) (lf 61579698176040)) (lf 3473761)) (node (node (lf 93091568025198314593222676) (lf 9372026971011221946454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6040502355) (lf 7453232284685629177876) (lf 6040502355) (lf 6040502355)) (lf 1153054011328954544) (lf 9372080975723843518480)))) (node (node (node (node (lf 1155211) (lf 7526983236581629083676) (lf 1155211) (lf 1155211)) (node (lf 12416639143) (lf 141303216980001) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400632852) (lf 9224263830953043476500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213)) (node (node (lf 14429708441) (lf 6863008537417445982238) (lf 14429708441) (lf 14429708441)) (node (lf 4228341807) (lf 1157536165915082788) (lf 4228341807) (lf 4228341807)) (node (lf 51133398212635) (lf 9076897047244492931098) (lf 51133398212635) (lf 51133398212635)) (lf 140204578791643)) (node (node (lf 1319057) (lf 9298077842039919706156) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 1157555960211685458) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 9076707902657212792870) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 1433647) (lf 9372062984415078187066) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 7748524300655548481548) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389533773) (lf 9003083080138081812562) (lf 8389533773) (lf 8389533773)) (lf 3359103))) (node (node (node (lf 112710479093899) (lf 6715398554930970476572) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639513) (lf 1157559254048997388) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406036) (lf 7305649328194964455450) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756)) (node (node (lf 32437673631771) (lf 9298077834343338311710) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 891803990382395425) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 8781532974780047196196) (lf 122610245066907) (lf 122610245066907)) (lf 8389566525)) (node (node (lf 30239724216359) (lf 8043618181331607306286) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 1157562559563251828) (lf 13490512069) (lf 13490512069)) (node (lf 1810593) (lf 8560181070686570725444) (lf 1810593) (lf 1810593)) (lf 3359031)) (node (node (lf 3288703017) (lf 9298086866831360507980) (lf 3288703017) (lf 3288703017)) (node (lf 14966972619) (lf 9224317869750525509644) (lf 14966972619) (lf 14966972619)) (lf 69276682272814) (lf 1135014319085289502))) (node (node (node (lf 95668115996810) (lf 8043681221830785957916) (lf 95668115996810) (lf 95668115996810)) (node (lf 8254906427) (lf 882790193923629082) (lf 8254906427) (lf 8254906427)) (node (lf 14967038163) (lf 9224119719063502241818) (lf 14967038163) (lf 14967038163)) (lf 1144050661371822294)) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 891820483057057825) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 9224281854147646013476) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186097745982)) (node (node (lf 11342766245) (lf 8043618184630142189620) (lf 11342766245) (lf 11342766245)) (node (lf 129206509478091) (lf 7305604284502109274124) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638241445) (lf 9224416979728653418564) (lf 15638241445) (lf 15638241445)) (lf 3490121)) (node (node (lf 16308953269) (lf 9298239990318203011150) (lf 16308953269) (lf 16308953269)) (node (lf 14027448521) (lf 9076491719979493965844) (lf 14027448521) (lf 14027448521)) (lf 7584211049) (lf 6862900443329807499280))) (node (node (node (lf 14026940557) (lf 6862945487022662680606) (lf 14026940557) (lf 14026940557)) (node (lf 4094074909) (lf 1098966830100152346) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 7748542322750639390746) (lf 5973286937) (lf 5973286937)) (lf 9445854497302812229816)) (node (node (lf 1288063580436160538) (lf 9298275998224501112872) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 5637767237) (lf 1157540566243360838) (lf 5637767237) (lf 5637767237)) (node (lf 6376054863) (lf 8560172046994641551398) (lf 6376054863) (lf 6376054863)) (lf 2105593)) (node (node (lf 475180) (lf 9298059835337991585850) (lf 475180) (lf 475180)) (node (lf 42336231399437) (lf 7305658327697637818380) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 9224317901636362715206) (lf 136904835899593) (lf 136904835899593)) (lf 3457393)) (node (node (lf 12685058213) (lf 9150666044325327929434) (lf 12685058213) (lf 12685058213)) (node (lf 8929206034056162730178) (lf 9002758786880050085908) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2007283) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 1589386) (lf 9298239960631389061144) (lf 1589386) (lf 1589386)) (node (lf 16443154581) (lf 9372081016405773746266) (lf 16443154581) (lf 16443154581)) (node (lf 48933972369477) (lf 7748515297854340235284) (lf 48933972369477) (lf 48933972369477)) (lf 2056435)) (node (node (lf 46732801187861) (lf 8043555122140730982430) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 747687700647411745) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 8560235090792355086362) (lf 14564384921) (lf 14564384921)) (lf 69827377979451)) (node (node (lf 1302683) (lf 9297942734051098345516) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 1157562556476244038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 7453376409769309945894) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 368677) (lf 8043708259921224646714) (lf 368677) (lf 368677)) (node (lf 5167947789) (lf 9002758782482003574796) (lf 5167947789) (lf 5167947789)) (node (lf 132506789159081) (lf 8560235117180634153034) (lf 132506789159081) (lf 132506789159081)) (lf 3408249))) (node (node (node (lf 13624369291) (lf 8855148809891132719132) (lf 13624369291) (lf 13624369291)) (node (lf 1499303) (lf 725164211797442572) (lf 1499303) (lf 1499303)) (node (lf 121510330785941) (lf 8560235087493820203028) (lf 121510330785941) (lf 121510330785941)) (lf 136905641205973)) (node (node (lf 14362787992) (lf 7600896314765679738910) (lf 14362787992) (lf 14362787992)) (node (lf 8523341879) (lf 1157552658589745188) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 7453232293481722200100) (lf 52232909840411) (lf 52232909840411)) (lf 9372081034555501134010)) (node (node (lf 3489988645) (lf 9371900847131911159852) (lf 3489988645) (lf 3489988645)) (node (lf 1646665) (lf 1157559260223012968) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 9076743931454231822374) (lf 1056857) (lf 1056857)) (lf 3490077)) (node (node (lf 11142328850567662002214) (lf 9150512912042392404040) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61028197556295) (lf 9224263826554996965388) (lf 61028197556295) (lf 61028197556295)) (lf 8322416684) (lf 3506559))) (node (node (node (lf 918828891648401546) (lf 6863008536317934354460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622761) (lf 882786895388745748) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 9002749782979330211866) (lf 65426915254355) (lf 65426915254355)) (lf 66528440148023)) (node (node (lf 102815008792731) (lf 8043744273325080887326) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 1157536166049300518) (lf 466993) (lf 466993)) (node (lf 8191345281055680184474) (lf 7748524313849688014884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153060609204125884)) (node (node (lf 100067236446375) (lf 9298077843139431333934) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906181) (lf 7231790286609372577804) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 7748542345840383574084) (lf 1712289) (lf 1712289)) (lf 3375425)) (node (node (lf 11879702701) (lf 9150566957436944203852) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 9076897039547911536652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507191861423) (lf 1080977173353726030))) (node (node (node (lf 1187857) (lf 8043735265026314502172) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 891797397272313882) (lf 16845873339) (lf 16845873339)) (node (lf 16577650887) (lf 8781532969282489057306) (lf 16577650887) (lf 16577650887)) (lf 66528440393833)) (node (node (lf 86322065875085) (lf 9371846801737359360040) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105505) (lf 945863682545041476) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 9224317882944665042980) (lf 14832853149) (lf 14832853149)) (lf 9445881521099734106334)) (node (node (lf 15637749927) (lf 8855419039062914973748) (lf 15637749927) (lf 15637749927)) (node (lf 120410416439435) (lf 9076491715581447454732) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 9224480030123436720196) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 16241868980) (lf 9298239993616737894484) (lf 16241868980) (lf 16241868980)) (node (lf 16174948553) (lf 7453223277486374420500) (lf 16174948553) (lf 16174948553)) (lf 111225898279995991730552880) (lf 7527046280379342618640)))) (node (node (node (node (lf 13490266257) (lf 6198817663272125448220) (lf 13490266257) (lf 13490266257)) (node (lf 9002857885867424645268) (lf 9372081032898448162936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045651) (lf 9224254823753788719124) (lf 64327672045651) (lf 64327672045651)) (lf 68727597867061)) (node (node (lf 99516339658901) (lf 9371720695450234617886) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 882795691481792545) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 9224317877447106904090) (lf 16711885001) (lf 16711885001)) (lf 69277555056698)) (node (node (lf 270367) (lf 8043618180232095678508) (lf 270367) (lf 270367)) (node (lf 1026937276964839618) (lf 1157552661139882058) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587355) (lf 9002902911963730853926) (lf 17114587355) (lf 17114587355)) (lf 3440913)) (node (node (lf 3020201997) (lf 8855401027962940342330) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 7453367388276404027404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992018976014504) (lf 9224317903835385970762) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506553))) (node (node (node (lf 42334217707533) (lf 6862945485923151052828) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 1157515273583230988) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 8781695095570539806740) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461493)) (node (node (lf 10330573028833030774804) (lf 8855274911780210950174) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 1157559255659610148) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 9002758795676143108132) (lf 67626072694811) (lf 67626072694811)) (lf 9372076526007534436538)) (node (node (lf 125906229469349) (lf 9371927868729675431980) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 1099009158747635745) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827033) (lf 9076843010646034153510) (lf 1827033) (lf 1827033)) (lf 3490079)) (node (node (lf 131404458746023) (lf 9371909869724328706120) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 9002920912068589207564) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574799) (lf 878304192388087836))) (node (node (node (lf 11745239179) (lf 7822257242551085383708) (lf 11745239179) (lf 11745239179)) (node (lf 16711622825) (lf 1157552657516003348) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 7305658335394219212826) (lf 119311441748167) (lf 119311441748167)) (lf 69277219209270)) (node (node (lf 102815008776331) (lf 9371927861033094037534) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564849) (lf 1157555957258895398) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 9076689887159191650340) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 69827243728959)) (node (node (lf 1384489) (lf 9298140893534214635566) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9224281871739832057924) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 11879686313) (lf 9372026965513663807564) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 7231817312605183361044) (lf 5436465169) (lf 5436465169)) (lf 140203773255855) (lf 1144052856904466556))) (node (node (node (lf 10035389090458612408332) (lf 9150566931048665137180) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610971) (lf 945844442769276954) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 7453376403172240179226) (lf 5973401673) (lf 5973401673)) (lf 113643749955258445950943320)) (node (node (lf 121506572230797) (lf 8855364989270316662824) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1157559257807093828) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 9003083054849314373668) (lf 16980353229) (lf 16980353229)) (lf 2105473)) (node (node (lf 128105521160357) (lf 8043618185729653817398) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 7453223273088327909388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 9002920943954426413126) (lf 66527500509225) (lf 66527500509225)) (lf 3375457)) (node (node (lf 64325524299797) (lf 9150566962934502342742) (lf 64325524299797) (lf 64325524299797)) (node (lf 49483795300435) (lf 9224110708565712601108) (lf 49483795300435) (lf 49483795300435)) (lf 1153054011731804336) (lf 8043618164838932889616)))) (node (node (node (node (lf 13423149200) (lf 6715326497336932417564) (lf 13423149200) (lf 13423149200)) (node (lf 1396180759832100919) (lf 141300800765985) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327672045637) (lf 8781541973183208931348) (lf 64327672045637) (lf 64327672045637)) (lf 68177774944308)) (node (node (lf 116560313385109) (lf 6862999530218191224862) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091053) (lf 891802890870751265) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 9224416956638909235226) (lf 51133398278219) (lf 51133398278219)) (lf 140204713140459)) (node (node (lf 1319071) (lf 8043699245025388494892) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 1157562556744679498) (lf 5839069255) (lf 5839069255)) (node (lf 14967038111) (lf 8560199068592405823526) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 103365905588388) (lf 9371927876426256826426) (lf 103365905588388) (lf 103365905588388)) (node (lf 936861435992506508) (lf 9002893890470824935436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943819) (lf 8781695129655400267858) (lf 16040943819) (lf 16040943819)) (lf 3473789))) (node (node (node (lf 41784394874893) (lf 8043555121041219354652) (lf 41784394874893) (lf 41784394874893)) (node (lf 8120639541) (lf 1157536164304470028) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 9224470996535902896148) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513076)) (node (node (lf 1777817) (lf 8043681222930297585694) (lf 1777817) (lf 1777817)) (node (lf 12819292335) (lf 882796790993436705) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 7453367401470543560740) (lf 138003542139091) (lf 138003542139091)) (lf 8389615709)) (node (node (lf 125356406538405) (lf 9298276000423524368428) (lf 125356406538405) (lf 125356406538405)) (node (lf 12101532535098593321028) (lf 1126030759531855982) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 9224471006431507546150) (lf 1810649) (lf 1810649)) (lf 3506473)) (node (node (lf 3288719401) (lf 9298276015816687157320) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 8781596011980690964492) (lf 131405532717255) (lf 131405532717255)) (lf 69276749652046) (lf 954870333990141982))) (node (node (node (lf 13892837515) (lf 9150422815860589019164) (lf 13892837515) (lf 13892837515)) (node (lf 8254890043) (lf 738678859909857306) (lf 8254890043) (lf 8254890043)) (node (lf 14564384967) (lf 8781397861293667696666) (lf 14564384967) (lf 14564384967)) (lf 136905775308983)) (node (node (lf 981886983952629915) (lf 9372080983420424912926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 1107976778603741222) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 8781559996377811468324) (lf 6241869853) (lf 6241869853)) (lf 115457138711704186634747998)) (node (node (lf 10920940896786848227364) (lf 9372026949020989390894) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6040420427) (lf 6051225687487578062860) (lf 6040420427) (lf 6040420427)) (node (lf 133056612303042) (lf 9076743947946906239044) (lf 133056612303042) (lf 133056612303042)) (lf 3408201)) (node (node (lf 16174686377) (lf 8855419053356566134862) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 8559982885914686996500) (lf 5436416017) (lf 5436416017)) (lf 1144046262788145326) (lf 8043483056850111528976))) (node (node (node (lf 1450129) (lf 9372026939125384740892) (lf 1450129) (lf 1450129)) (node (lf 4094124077) (lf 1157552657918656538) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 9002902905366661087258) (lf 8120901717) (lf 8120901717)) (lf 113643749955257345633878072)) (node (node (lf 8117414157133615939732) (lf 9371927866530652176424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46184589230149) (lf 909835987185123398) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087631) (lf 7305793449980110340134) (lf 6376087631) (lf 6376087631)) (lf 1056881)) (node (node (lf 3959808045) (lf 9372026953419035902006) (lf 3959808045) (lf 3959808045)) (node (lf 44535388921925) (lf 9002749775282748817420) (lf 44535388921925) (lf 44535388921925)) (node (lf 65977744687144) (lf 8781596043866528170054) (lf 65977744687144) (lf 65977744687144)) (lf 3490145)) (node (node (lf 12416622757) (lf 9298276023513268551766) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 7748380189865518874644) (lf 120410953392339) (lf 120410953392339)) (lf 16577896691) (lf 5829873772398985314328)))) (node (node (node (node (lf 10403029131) (lf 7600770212876601507868) (lf 10403029131) (lf 10403029131)) (node (lf 16577405111) (lf 141303619682337) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 7748542319452104507412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664576181)) (node (node (lf 14429905049) (lf 8043600158137004769310) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 945846087204503585) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 9224470999834437779482) (lf 67626206978075) (lf 67626206978075)) (lf 140204578791611)) (node (node (lf 1351717) (lf 9371864818334892130348) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 1157559258746617938) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 9224281855247157641254) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 3288719399) (lf 8855355999663247949896) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8560181039900245147660) (lf 1695823) (lf 1695823)) (node (lf 8389533741) (lf 9076870056433054236754) (lf 8389533741) (lf 8389533741)) (lf 3383707))) (node (node (node (lf 112711552835723) (lf 6862972507520915324956) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639157) (lf 1157560353560641548) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 7453223280784909303834) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298276040562678857908)) (node (node (lf 50029859676187) (lf 8043708244528061857822) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 891803996489564198) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 9002893903664964468772) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 3154452519) (lf 9297996778346138517550) (lf 3154452519) (lf 3154452519)) (node (lf 128107668906183) (lf 1126035157578367094) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 8781541999571487998020) (lf 1777873) (lf 1777873)) (lf 3359035)) (node (node (lf 3288702993) (lf 8855392030659290234956) (lf 3288702993) (lf 3288702993)) (node (lf 16040714443) (lf 8781695091172493295628) (lf 16040714443) (lf 16040714443)) (lf 140203907735787) (lf 1144021519950659638))) (node (node (node (lf 113260302041226) (lf 8043699236229295472668) (lf 113260302041226) (lf 113260302041226)) (node (lf 67624193450011) (lf 882794047985975322) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164807) (lf 7305793443383040573466) (lf 135804116164807) (lf 135804116164807)) (lf 1144050661371822262)) (node (node (lf 15944730714125) (lf 9297996775047603634216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 891820487016497220) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 8560235096289913225252) (lf 8389369885) (lf 8389369885)) (lf 115457138711701987074490430)) (node (node (lf 128104447402149) (lf 7527172400960118521908) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 7453178237092054122508) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443547845) (lf 9003083072441500418116) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 16308986039) (lf 9372026966613175435342) (lf 16308986039) (lf 16308986039)) (node (lf 16174948559) (lf 9224065672569438814228) (lf 16174948559) (lf 16174948559)) (lf 7584211025) (lf 8043492064049366286352))) (node (node (node (lf 1220629) (lf 8043537107742221467678) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1107974029354909722) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 8560199061995336056858) (lf 8120901657) (lf 8120901657)) (lf 9445854497302006923448)) (node (node (lf 1288081172622204954) (lf 9372080988917983051816) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 117111747322053) (lf 1157552660871446598) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 8781532975879558823974) (lf 8523604055) (lf 8523604055)) (lf 2105585)) (node (node (lf 475182) (lf 9371846811632964010042) (lf 475182) (lf 475182)) (node (lf 6241755211) (lf 7453232280287582666764) (lf 6241755211) (lf 6241755211)) (node (lf 136904835899561) (lf 9076843028238220197958) (lf 136904835899561) (lf 136904835899561)) (lf 3482023)) (node (node (lf 12685058197) (lf 9298239996915272777818) (lf 12685058197) (lf 12685058197)) (node (lf 1089988771796639938) (lf 9076545763175022510100) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 16846348531) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 581671) (lf 9372026936926361485336) (lf 581671) (lf 581671)) (node (lf 101716973625493) (lf 9298276037806919712880) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 8781532965983954173972) (lf 64327403610195) (lf 64327403610195)) (lf 1990867)) (node (node (lf 46181367611413) (lf 8855211861385427648542) (lf 46181367611413) (lf 46181367611413)) (node (lf 12685107373) (lf 747687708901818404) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 8781596019677272358938) (lf 14564368585) (lf 14564368585)) (lf 68727731871803)) (node (node (lf 14966579355) (lf 9371729710346070769708) (lf 14966579355) (lf 14966579355)) (node (lf 954875284611965122) (lf 945866983227408458) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 4649007398023202455582) (lf 7748524314949199642662) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3547567)) (node (node (lf 499757) (lf 8043735281518988918842) (lf 499757) (lf 499757)) (node (lf 114912724082885) (lf 9076545758776975998988) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 8781596046065551425610) (lf 136904835670185) (lf 136904835670185)) (lf 3424633))) (node (node (node (lf 1155085) (lf 9150296715071022415900) (lf 1155085) (lf 1155085)) (node (lf 16577388711) (lf 1157509776025010188) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 8781596016378737475604) (lf 134704470319301) (lf 134704470319301)) (lf 136905641205941)) (node (node (lf 117659959279768) (lf 7822257243650597011486) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228243487) (lf 1157555957124677668) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195803) (lf 7748380198661611896868) (lf 67626341195803) (lf 67626341195803)) (lf 9372081034555501002938)) (node (node (lf 3490021413) (lf 8855419034664868462636) (lf 3490021413) (lf 3490021413)) (node (lf 48933166964805) (lf 1157560359734657128) (lf 48933166964805) (lf 48933166964805)) (node (lf 729121) (lf 9224317884044176670758) (lf 729121) (lf 729121)) (lf 3522845)) (node (node (lf 11879702695) (lf 9298086864632337252424) (lf 11879702695) (lf 11879702695)) (node (lf 61029271330891) (lf 7748542315054057996300) (lf 61029271330891) (lf 61029271330891)) (lf 7516815404) (lf 3539327))) (node (node (node (lf 918828892453707914) (lf 7379535384781250838556) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 1157533965818052628) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 9076536759274302636058) (lf 65427317907539) (lf 65427317907539)) (lf 69277286588502)) (node (node (lf 102814874558603) (lf 8855419026968287068190) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 1157540564095877158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675162) (lf 8560181053094384680996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089087)) (node (node (lf 11678318759) (lf 9150512897748741242926) (lf 11678318759) (lf 11678318759)) (node (lf 14564270277) (lf 7305577262904345001996) (lf 14564270277) (lf 14564270277)) (node (lf 9445732885817342951584) (lf 8781560013969997512772) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408193)) (node (node (lf 11879702697) (lf 9298140910026889052236) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9224470992137856385036) (lf 5436465229) (lf 5436465229)) (lf 140203773485263) (lf 1080980471888609364))) (node (node (node (lf 1225023081257508876) (lf 8043744272225569259548) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 138001394393243) (lf 909815645750247450) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 9002893898167406329882) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440295513)) (node (node (lf 103914386186389) (lf 8855355982071061905448) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445588753034933305504) (lf 1157540566109143108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 8781695104366632828964) (lf 14832804045) (lf 14832804045)) (lf 9445881521099733975230)) (node (node (lf 11879653541) (lf 9372026952319524274228) (lf 11879653541) (lf 11879653541)) (node (lf 129207314768011) (lf 6125057699778824273932) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642313) (lf 7748542346939895201862) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 16241868982) (lf 9372026969911710318676) (lf 16241868982) (lf 16241868982)) (node (lf 14027399313) (lf 7748371182666264117268) (lf 14027399313) (lf 14027399313)) (lf 132507192074417) (lf 8043555114444149587984)))) (node (node (node (node (lf 13490266265) (lf 6346391615862070296604) (lf 13490266265) (lf 13490266265)) (node (lf 1499191) (lf 88520619204628) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 7453376399873705295892) (lf 64327135158341) (lf 64327135158341)) (lf 66528305913909)) (node (node (lf 98966516727957) (lf 6862972508620426952734) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685058205) (lf 882795697723179044) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 8781695098869074690074) (lf 14564270233) (lf 14564270233)) (lf 68177976049722)) (node (node (lf 270365) (lf 7527172396562072010796) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 1157555959674814538) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 9076689888258703278118) (lf 14967070879) (lf 14967070879)) (lf 3457297)) (node (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 7748515293456293724172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020815994978472) (lf 9224416983027188301898) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 8043537106642709839900) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 882794047046451212) (lf 8120639543) (lf 8120639543)) (node (lf 119311307415701) (lf 9076843000750429503508) (lf 119311307415701) (lf 119311307415701)) (lf 139104664330421)) (node (node (lf 1261056277933719577) (lf 9150422816960100646942) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 1157560355171254308) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 9076545771971115532324) (lf 67626072629275) (lf 67626072629275)) (lf 2072701)) (node (node (lf 125906229502117) (lf 9150666019036560490540) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 1099009159620100206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827025) (lf 9003083055948826001446) (lf 1827025) (lf 1827025)) (lf 3522847)) (node (node (lf 16040452263) (lf 8855419050058031251528) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 9076707888363561631756) (lf 14027448523) (lf 14027448523)) (lf 69826572574767) (lf 981891931620196380))) (node (node (node (lf 13892722827) (lf 7896044218846057807900) (lf 13892722827) (lf 13892722827)) (node (lf 16711622809) (lf 1071945231933227028) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 7453232287984164061210) (lf 135804250415315) (lf 135804250415315)) (lf 136905775538391)) (node (node (lf 120409073901723) (lf 9298239963929923944478) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 1098969576328445985) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 9224263839749136498724) (lf 6241869909) (lf 6241869909)) (lf 69827243663455)) (node (node (lf 57727112241189) (lf 9371927869829187059758) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 9002677717688710758412) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 8560235113882099269700) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 11879686289) (lf 9298276018015710412876) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 7305604288900155785236) (lf 5436448841) (lf 5436448841)) (lf 1144046262788374734) (lf 5829873768000938803216))) (node (node (node (lf 1187981) (lf 9298140883638609985564) (lf 1187981) (lf 1187981)) (node (lf 16845856923) (lf 945840592800858138) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 7748524308352129875994) (lf 8120901719) (lf 8120901719)) (lf 113643749955258445950943288)) (node (node (lf 103914386137229) (lf 9150512894450206359592) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 1157560357318737988) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 9076870031144286797860) (lf 14832738461) (lf 14832738461)) (lf 1056895)) (node (node (lf 15637749925) (lf 9371864823832450269238) (lf 15637749925) (lf 15637749925)) (node (lf 8634058123378647646346) (lf 7748371178268217606156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65978214719560) (lf 9076707920249398837318) (lf 65978214719560) (lf 65978214719560)) (lf 3408225)) (node (node (lf 64324987297813) (lf 9150666042126304673878) (lf 64324987297813) (lf 64324987297813)) (node (lf 5772050515) (lf 7231871355800711905300) (lf 5772050515) (lf 5772050515)) (lf 1153054011731607728) (lf 9298239956233342550032)))) (node (node (node (node (lf 13423149208) (lf 6862900449926877265948) (lf 13423149208) (lf 13423149208)) (node (lf 1515703) (lf 141301337702433) (lf 1515703) (lf 1515703)) (node (lf 64327135043605) (lf 9002902902068126203924) (lf 64327135043605) (lf 64327135043605)) (lf 65978550091828)) (node (node (lf 116560313417877) (lf 8043591150937750011934) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091037) (lf 891802894830452772) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 9003083049351756234778) (lf 67626206978131) (lf 67626206978131)) (lf 140204713140411)) (node (node (lf 1319069) (lf 8855355984270085161004) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 1157552661676752978) (lf 5839118407) (lf 5839118407)) (node (lf 17114587343) (lf 8781559997477323096102) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 103365905588364) (lf 9298239979323086733370) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 9224254819355742208012) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846250187) (lf 9076843034835289964626) (lf 16846250187) (lf 16846250187)) (lf 3506557))) (node (node (node (lf 95117487743115) (lf 9297933718055750565916) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825541145) (lf 1157552656979132428) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 6125057707475405668378) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618382004)) (node (node (lf 14564139161) (lf 8043699237328807100446) (lf 14564139161) (lf 14564139161)) (node (lf 12819292319) (lf 882796795087323174) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 7748515306650433257508) (lf 122610245066955) (lf 122610245066955)) (lf 8389615677)) (node (node (lf 125356406571173) (lf 9372062976718496792620) (lf 125356406571173) (lf 125356406571173)) (node (lf 114912455614661) (lf 1157562559160598638) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 7453376426261984362564) (lf 1810641) (lf 1810641)) (lf 3359023)) (node (node (lf 3288719377) (lf 9372081006510169096264) (lf 3288719377) (lf 3288719377)) (node (lf 13893198023) (lf 9002956940865608237068) (lf 13893198023) (lf 13893198023)) (lf 69276749652014) (lf 981891931754414110))) (node (node (node (lf 13892968587) (lf 9297996768450533867548) (lf 13892968587) (lf 13892968587)) (node (lf 67624059232283) (lf 1157515274522755098) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 9002758790178584969242) (lf 122609976631495) (lf 122609976631495)) (lf 140204310421719)) (node (node (lf 981886983818403978) (lf 8855211866882985787432) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548449) (lf 1157560355305472038) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 9002920925262728740900) (lf 8389369941) (lf 8389369941)) (lf 115457138711704186634747966)) (node (node (lf 97318121824421) (lf 9298276001523035996206) (lf 97318121824421) (lf 97318121824421)) (node (lf 6040436811) (lf 6125012663782550487052) (lf 6040436811) (lf 6040436811)) (node (lf 16443580645) (lf 9224317900536851087428) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 16174686353) (lf 9371927887421373104206) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 8781343814799604269076) (lf 7583965201) (lf 7583965201)) (lf 1144045712696787118) (lf 9371648630159615164432))) (node (node (node (lf 1712273) (lf 9372062967922403770396) (lf 1712273) (lf 1712273)) (node (lf 4094124061) (lf 1071945232335880218) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 9076689881661633511450) (lf 5973385241) (lf 5973385241)) (lf 136905775554793)) (node (node (lf 8117414157133615939724) (lf 9298239969427482083368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5100863557) (lf 909835985037639750) (lf 5100863557) (lf 5100863557)) (node (lf 8523604059) (lf 7453367402570055188518) (lf 8523604059) (lf 8523604059)) (lf 2105599)) (node (node (lf 3892690988) (lf 9372080996614564446262) (lf 3892690988) (lf 3892690988)) (node (lf 5436448843) (lf 9224110704167666089996) (lf 5436448843) (lf 5436448843)) (node (lf 132506789388489) (lf 9002956972751445442630) (lf 132506789388489) (lf 132506789388489)) (lf 3514795)) (node (node (lf 12416622741) (lf 9372062999808240975958) (lf 12416622741) (lf 12416622741)) (node (lf 133605361361107) (lf 8560036929110215540756) (lf 133605361361107) (lf 133605361361107)) (lf 16846332147) (lf 6862891440528599253016)))) (node (node (node (node (lf 13624254603) (lf 7822131141761518780444) (lf 13624254603) (lf 13624254603)) (node (lf 12819292327) (lf 141304022384673) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 8560199058696801173524) (lf 119311307530437) (lf 119311307530437)) (lf 139104933028069)) (node (node (lf 14429905055) (lf 9297978755151535980574) (lf 14429905055) (lf 14429905055)) (node (lf 8523341883) (lf 945846090358997028) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 9224480007033692536858) (lf 52232909905995) (lf 52232909905995)) (lf 140204578660539)) (node (node (lf 29140078370853) (lf 8855364991469339918380) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 1157560358258262098) (lf 113263121064130) (lf 113263121064130)) (node (lf 778321) (lf 8560235097389424853030) (lf 778321) (lf 778321)) (lf 3391773)) (node (node (lf 7449485359) (lf 9150503904843137646664) (lf 7449485359) (lf 7449485359)) (node (lf 44535523139655) (lf 8781541968785162420236) (lf 44535523139655) (lf 44535523139655)) (node (lf 7583932461) (lf 9076897078030818508882) (lf 7583932461) (lf 7583932461)) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 8043564128240474112028) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 1157562552583929868) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 7748371185964799000602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 50031738724379) (lf 8855364983772758523934) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 891803994342080550) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 9076680879959936892964) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606975708)) (node (node (lf 3691372583) (lf 9371783754641110941742) (lf 3691372583) (lf 3691372583)) (node (lf 15638012103) (lf 1157562559697469558) (lf 15638012103) (lf 15638012103)) (node (lf 2105561) (lf 9002902928456405270596) (lf 2105561) (lf 2105561)) (lf 3391803)) (node (node (lf 3288670225) (lf 8855401037858544992332) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 9224416948942327840780) (lf 14966972615) (lf 14966972615)) (lf 132507192090799) (lf 981891933633462330))) (node (node (node (lf 113261375783050) (lf 8855355975473992138780) (lf 113261375783050) (lf 113261375783050)) (node (lf 8254873627) (lf 882790198017556506) (lf 8254873627) (lf 8254873627)) (node (lf 14430134471) (lf 7453367395972985421850) (lf 14430134471) (lf 14430134471)) (lf 1117028513516011702)) (node (node (lf 85837127663781805736280084) (lf 9371783751342576058408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 1157533969039278148) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 8781596025174830497828) (lf 14832853205) (lf 14832853205)) (lf 140204578889967)) (node (node (lf 11879653543) (lf 8855355988668131672116) (lf 11879653543) (lf 11879653543)) (node (lf 120410282221707) (lf 7748326142271943819276) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547813) (lf 9224444001326417690692) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 12483739828) (lf 9298276019115222040654) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 6125057704176870785044) (lf 14027432137) (lf 14027432137)) (lf 7584210993) (lf 9297870661063897497616))) (node (node (node (lf 29139004497941) (lf 6862963501421172195358) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 1157560354500165658) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 8781559990880253329434) (lf 14564384981) (lf 14564384981)) (lf 9445854496202495295672)) (node (node (lf 10551960982613844549658) (lf 7527055302971760164908) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125907840344261) (lf 1157555959406379078) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 9002893904764476096550) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 1417261) (lf 8043699252721969889338) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 7748380185467472363532) (lf 5167996941) (lf 5167996941)) (node (lf 128108474212521) (lf 9003083073541012045894) (lf 128108474212521) (lf 128108474212521)) (lf 3506545)) (node (node (lf 16443220149) (lf 9372026973210245202010) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970819895490) (lf 9224119715764967358484) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 16577880275) (lf 8855148807692109463576))))) (node (node (node (node (node (lf 11342651537) (lf 9298275989428408090648) (lf 11342651537) (lf 11342651537)) (node (lf 103915996881045) (lf 9372063014101892137072) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369429) (lf 9002893894868871446548) (lf 48933972369429) (lf 48933972369429)) (lf 2007157)) (node (node (lf 46182978224149) (lf 9150359766565317345310) (lf 46182978224149) (lf 46182978224149)) (node (lf 12685107357) (lf 747687706754334756) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 9002956948562189631514) (lf 16711885013) (lf 16711885013)) (lf 69827243499579)) (node (node (lf 1564831) (lf 9371765739143089799212) (lf 1564831) (lf 1564831)) (node (lf 1026932878649893058) (lf 1157540566511796298) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967070935) (lf 8560181054193896308774) (lf 14967070935) (lf 14967070935)) (lf 3375377)) (node (node (lf 368653) (lf 8855392020763685584954) (lf 368653) (lf 368653)) (node (lf 121509793849541) (lf 9224119711366920847372) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449416) (lf 9002956974950468698186) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 9297870667660967264284) (lf 24740957921293) (lf 24740957921293)) (node (lf 2023607) (lf 738667307118895116) (lf 2023607) (lf 2023607)) (node (lf 117112149942421) (lf 9076743921558627172372) (lf 117112149942421) (lf 117112149942421)) (lf 136905641074869)) (node (node (lf 14362787998) (lf 7896044219945569435678) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 1098968476816801825) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 8560036937906308562980) (lf 67626072694859) (lf 67626072694859)) (lf 9372081034554964132026)) (node (node (lf 99517413531813) (lf 9150566939844758159404) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1126027460996972648) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 8781695105466144456742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 131403519221927) (lf 8855392028460266979400) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407095882) (lf 8560199054298754662412) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 8322121772) (lf 954870333050617872))) (node (node (node (lf 918828892453732493) (lf 7527109337371195686940) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 909815645347594260) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 9224110711864247484442) (lf 65426781003847) (lf 65426781003847)) (lf 69277286588470)) (node (node (lf 120407060603019) (lf 9150566932148176764958) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564861) (lf 1157552658723962918) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029609626) (lf 8781541981979301953572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 69827243729007)) (node (node (lf 12215189671) (lf 9298086850338686091310) (lf 12215189671) (lf 12215189671)) (node (lf 15638012101) (lf 7453151215494289850380) (lf 15638012101) (lf 15638012101)) (node (lf 1925349) (lf 9002920942854914785348) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 11879702673) (lf 9150666036628746534988) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 6051225691885624573972) (lf 5436465225) (lf 5436465225)) (lf 140203773485231) (lf 1117024662070427760))) (node (node (node (lf 10035389090458612408332) (lf 8855401011470265925660) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819325083) (lf 1157536165243994138) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 9076680874462378754074) (lf 1777753) (lf 1777753)) (lf 66528440295481)) (node (node (lf 121506572230805) (lf 9150503887250951602216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1157552660737228868) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 9003056033251550101540) (lf 16980353237) (lf 16980353237)) (lf 9445881521099197104318)) (node (node (lf 128104984289445) (lf 9298276004821570879540) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478226456770) (lf 7231862344203410636812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 8560199086184591867974) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 1482805) (lf 9372081013107238862932) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 8781388850795878055956) (lf 1728595) (lf 1728595)) (lf 132507191877809) (lf 9297933711458680799248)))) (node (node (node (node (lf 11275534480) (lf 6420178592157042720796) (lf 11275534480) (lf 11275534480)) (node (lf 65424767508519) (lf 88521021857818) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 7748524305053594992660) (lf 46734814781461) (lf 46734814781461)) (lf 68727329169461)) (node (node (lf 116558702772373) (lf 8043564129339985739806) (lf 116558702772373) (lf 116558702772373)) (node (lf 16980091061) (lf 882795695575695396) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 9003056027753991962650) (lf 16711884953) (lf 16711884953)) (lf 69277487677498)) (node (node (lf 270361) (lf 7600977387255553949740) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 1157559258209747018) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 9224263840848648126502) (lf 14967038159) (lf 14967038159)) (lf 3490065)) (node (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 8560172032700990390284) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117024664621220008) (lf 9076870052035007725642) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391869))) (node (node (node (lf 24191134990349) (lf 6862963500321660567580) (lf 24191134990349) (lf 24191134990349)) (node (lf 3825639465) (lf 1157532865769537548) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 9003083046053221351444) (lf 134705007206597) (lf 134705007206597)) (lf 134705544077493)) (node (node (lf 10330573028833030774804) (lf 9297996769550045495326) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 1125990077601628196) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 9224119724561060380708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389615733)) (node (node (lf 98967590600869) (lf 9298239971626505338924) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101460473106039095364) (lf 1157559260625666158) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105567) (lf 9076870032243798425638) (lf 2105567) (lf 2105567)) (lf 3424553)) (node (node (lf 16040583343) (lf 9298239987019668127816) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 9224281840953506480140) (lf 14027448519) (lf 14027448519)) (lf 62129856700463) (lf 878304192522305566))) (node (node (node (lf 13892968593) (lf 8043618171436002656284) (lf 13892968593) (lf 13892968593)) (node (lf 1531963) (lf 1157559254585868308) (lf 1531963) (lf 1531963)) (node (lf 14564384979) (lf 7748380193164053757978) (lf 14564384979) (lf 14564384979)) (lf 140204444672215)) (node (node (lf 837756402579759242) (lf 9372026940224896368670) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105535) (lf 1098969577201500198) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 7748542328248197529636) (lf 6241869901) (lf 6241869901)) (lf 69826975227999)) (node (node (lf 57727649128485) (lf 9150666020136072118318) (lf 57727649128485) (lf 57727649128485)) (node (lf 49483258363979) (lf 9076464693983683182604) (lf 49483258363979) (lf 49483258363979)) (node (lf 1925315) (lf 8781596042767016542276) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 16174686381) (lf 9372081008709192351820) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 7453178241490100633620) (lf 5436448785) (lf 5436448785)) (lf 1144046262788374702) (lf 6346382602065745772560))) (node (node (node (lf 11879456909) (lf 9371927859933582409756) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261210) (lf 1157540563290570778) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 8560181047596826542106) (lf 5973401625) (lf 5973401625)) (lf 113643749955258445950812216)) (node (node (lf 6936696433977169445004) (lf 8855419032465845207080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 1157562556342026308) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 9224443983734231646244) (lf 16980353181) (lf 16980353181)) (lf 1056893)) (node (node (lf 15637815465) (lf 8855419040162426601526) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478159274122) (lf 8560027917512914272268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65978214719528) (lf 9224281872839343685702) (lf 65978214719528) (lf 65978214719528)) (lf 3440993)) (node (node (lf 11363716799950966136868) (lf 9298239994716249522262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6040485971) (lf 7305658332095684329492) (lf 6040485971) (lf 6040485971)) (lf 9445818464106941382832) (lf 9372026932528314974224)))) (node (node (node (node (lf 109962438312080) (lf 7379409283991684235292) (lf 109962438312080) (lf 109962438312080)) (node (lf 16577405111) (lf 141302814277665) (lf 16577405111) (lf 16577405111)) (node (lf 102762089264516544363790356) (lf 9076689878363098628116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68177573347380)) (node (node (lf 12282224793) (lf 8855247890182446678046) (lf 12282224793) (lf 12282224793)) (node (lf 4228341815) (lf 1157533966891794468) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978123) (lf 9076870025646728658970) (lf 67626206978123) (lf 67626206978123)) (lf 139105067163835)) (node (node (lf 1319065) (lf 9150503889449974857772) (lf 1319065) (lf 1319065)) (node (lf 47284235075655) (lf 1071972170840522834) (lf 47284235075655) (lf 47284235075655)) (node (lf 14966972575) (lf 9002920926362240368678) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 846773498580074636) (lf 9298276008120105762874) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 7453376395475658784780) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 137454927306954) (lf 9224416987425234813010) (lf 137454927306954) (lf 137454927306954)) (lf 3539325))) (node (node (node (lf 95118293049483) (lf 9371720694350722990108) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639529) (lf 1157555955514064908) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 7231862351899992031258) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9150688575524852891828)) (node (node (lf 1269787) (lf 8855355976573503766558) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 1157532867514368038) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 8560172045895129923620) (lf 138003676356819) (lf 138003676356819)) (lf 8389566557)) (node (node (lf 1368103) (lf 9372080991117006307372) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1157560360539963508) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 7748524331441874059332) (lf 2105565) (lf 2105565)) (lf 3391797)) (node (node (lf 7583703087) (lf 8855365009061525962828) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 9076743917160580661260) (lf 131406606491851) (lf 131406606491851)) (lf 61580100878382) (lf 1080971123556745246))) (node (node (node (lf 13892968607) (lf 9371783744745506291740) (lf 13892968607) (lf 13892968607)) (node (lf 4228341787) (lf 747682203089248282) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068499) (lf 9076545766473557393434) (lf 135804653068499) (lf 135804653068499)) (lf 140204310192311)) (node (node (lf 981886983952621706) (lf 9150359772062875484200) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105533) (lf 1125991177113255974) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 9076707901557701165092) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186634616894)) (node (node (lf 101716168335525) (lf 9372062977818008420398) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 7231817308207136849932) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241477) (lf 8781695121958818873412) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 12550856885) (lf 9150666037728258162766) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 9002704743684521541652) (lf 14027448525) (lf 14027448525)) (lf 1974385) (lf 6346391609265000529936))) (node (node (node (lf 11879456909) (lf 9372080982320913285148) (lf 11879456909) (lf 11879456909)) (node (lf 8389107771) (lf 1157555956453589018) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 9224263834251578359834) (lf 8120901705) (lf 8120901705)) (lf 9445854497302812360888)) (node (node (lf 8117414157133615890572) (lf 9372026945722454507560) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5637734469) (lf 1157536168196784198) (lf 5637734469) (lf 5637734469)) (node (lf 6376087583) (lf 7748515307749944885286) (lf 6376087583) (lf 6376087583)) (lf 2105597)) (node (node (lf 376876) (lf 8043681238323460374586) (lf 376876) (lf 376876)) (node (lf 5167996997) (lf 7231871351402665394188) (lf 5167996997) (lf 5167996997)) (node (lf 132506789388457) (lf 9076743949046417866822) (lf 132506789388457) (lf 132506789388457)) (lf 3539297)) (node (node (lf 16443187381) (lf 9372081014206750490710) (lf 16443187381) (lf 16443187381)) (node (lf 133605361377491) (lf 8781397857995132813332) (lf 133605361377491) (lf 133605361377491)) (lf 16443662547) (lf 8043483061248158040088)))) (node (node (node (node (lf 1269899) (lf 7895918118056491204636) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 137449759055994) (lf 1564855) (lf 1564855)) (node (lf 119311307530389) (lf 8781559987581718446100) (lf 119311307530389) (lf 119311307530389)) (lf 139104933028053)) (node (node (lf 12215107736) (lf 7379535385880762466334) (lf 12215107736) (lf 12215107736)) (node (lf 4228309039) (lf 1157540563961659428) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195859) (lf 7231871364596804927524) (lf 67626341195859) (lf 67626341195859)) (lf 138004481663163)) (node (node (lf 28590255439909) (lf 9298086849239174463532) (lf 28590255439909) (lf 28590255439909)) (node (lf 117661167575234) (lf 1157562557281550418) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 8781596026274342125606) (lf 778273) (lf 778273)) (lf 3440925)) (node (node (lf 7449468967) (lf 9298077857433082495048) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806795) (lf 9002902897670079692812) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389238829) (lf 9224480053213180903534) (lf 8389238829) (lf 8389238829)) (lf 3441023))) (node (node (node (lf 774704907479523466) (lf 6862999529118679597084) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639129) (lf 725164212334313492) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834291348) (lf 8560027925209495666714) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827109511255)) (node (node (lf 50031738740763) (lf 9298086841542593069086) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 1157533967026012198) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 9224254832549881741348) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606975676)) (node (node (lf 29689901285415) (lf 9298059828740921819182) (lf 29689901285415) (lf 29689901285415)) (node (lf 128107132035269) (lf 6051198665889813790732) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 9076689904751377694788) (lf 1777825) (lf 1777825)) (lf 3506491)) (node (node (lf 7583703081) (lf 9298122895628379537484) (lf 7583703081) (lf 7583703081)) (node (lf 16040714439) (lf 9003083041655174840332) (lf 16040714439) (lf 16040714439)) (lf 140203907735759) (lf 918844288233209928))) (node (node (node (lf 113261375897744) (lf 9298077833243826683932) (lf 113261375897744) (lf 113261375897744)) (node (lf 11585104751533025091610) (lf 1157532866709061658) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577650899) (lf 7748515301152875118618) (lf 16577650899) (lf 16577650899)) (lf 1144050111280234678)) (node (node (lf 85837127663781805736280076) (lf 7527172394363048755240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 1157536168062566468) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 9002956954059747770404) (lf 14832853197) (lf 14832853197)) (lf 140204578889919)) (node (node (lf 128104984289447) (lf 9150503893848021368884) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206375243915) (lf 8559982881516640485388) (lf 129206375243915) (lf 129206375243915)) (node (lf 15369543845) (lf 9076897070334237114436) (lf 15369543845) (lf 15369543845)) (lf 3490127)) (node (node (lf 133053390700724) (lf 9372062995410194464846) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948557) (lf 7231862348601457147924) (lf 16174948557) (lf 16174948557)) (lf 7584161873) (lf 9371657637358869921808))) (node (node (node (lf 46731190542357) (lf 7379472335485979164702) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 1125988427864424474) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 9002920919765170602010) (lf 14564384969) (lf 14564384969)) (lf 2056315)) (node (node (lf 10551960982613844549658) (lf 7600842279266732589100) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125908377215173) (lf 1157559257941311558) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 9076680881059448520742) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 401453) (lf 8855355991966666555450) (lf 401453) (lf 401453)) (node (lf 5436448837) (lf 8560036924712169029644) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803273) (lf 9076870049835984470086) (lf 136905372803273) (lf 136905372803273)) (lf 3539313)) (node (node (lf 12148056213) (lf 9298276025712291807322) (lf 12148056213) (lf 12148056213)) (node (lf 1089990970954113218) (lf 7305793440084505690132) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2023667) (lf 9297870665461944008728))))))
set_option maxRecDepth 524288 in
private def p29972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190e39486f50df6043437c8a070c861eec04b88cf09fa03ea3a9c6f50df21bec50382330dee282430586eb0f0619bc3398713015620140f38a210162293c37b86f90c6a14f431e876d0ea61bd437d8a0909b604343e48a070dd614bc0018e7d05de156c2128a491d2a0bec4d888e3000e1fbc1e98527065e1114186846513e13a5637a86fb0f921f04183802900121fba73eceb71cfa3ad42ae8e9494433adc0588a20815708cc086847b00fa02aa763c10f09b601f474747318ef61cc271ac6f90dea38d2762c6f90dee1094761c5f70c611c563c387148e8f1d1c1624ec19d0e1f0275fc5570b0d3af61df85d29d77043c057806b1d731c543c3870a9d6f1bec37a87c91b651ce63cd87389c47388c06f4eb58a8214dc01083909d671dd438c4da79b4e2b1a758c02100053abe37d86f5035a173a756cafb16160e8c5904eab8452196a747c28101c1238e37d86f511c6159474748e38df61bd447189b09d533a9c3b547018e021c32753c79b0e4d3a9622e83fa9d4708343254ea18df21bd42f986591d3f11041f64e998df21bd474c4e9d8bf2080c74dc22303c13a4e3e08dc11d253a6623186589d2f02c40514e958f823a4e4b98e869d130c4c17b4e878df61bdc37a8e871d122822748c4a707e13a3e2b588f69d1b15740994e8b95da0ddc58848e38ace238a744c59d126d3a1e37d86f50b32167c4984e85868e0c1a741c6fb0df2058c2c447118e0a1c423e0c91b0dea1f046d94e818d4639fe12781789cfb1be437b853d0a6e18cc31a85f7086d39ce51780f29397156437d86f902b6162248dc2d705c21bd437d89cb0dee273c2cd81951235398e23686728ef31c043bc403585c20b5c0018973024e004c01a819492e70b8416b819292db1bec37c8589001a161a3abc67306661e2431dc77b0ead18d631d85490c69241e03d843e8f771bd437d89730dee25d42cc896d0b36241c3dd8e731cc539ee1848e1b0ab62c8a73cc01d000539de01180029ceb01ac38586ff0e2a02b2739c03b000539c60e083d500d539be2568b069cdb043c057478f8f221e3a735c4190ee61e0a734c6f90df6162238dc7050e35399e517826e9ccb02c404f4e638dea1bec4b986f712ea0b8416b859b032a241a730c60304da079272fcb0307462cd26e0c55d0bf237024e1c6fb0df2270c2cc89f89cbb007c06b4e5b84da033a72cc10301a138e637d86f90dea38e42e64e5788ba393a72ac01f0005394e0f681249ca305f40bb482f905e09dc1398834905f20bc13f88549c9f0ba419040c5818a000a726c01b008539262938e490dad392e29386db1c931e643b54e47822a0a1c15582e49c8b15640994e4383860652517c01b000517c637d83e30be128b65168a2f05c93906297853105c938fe37d85f09c7b1d141624e3b8bb216da71cc54d0cb138de17383089c4338841624e358be6196a719c2e9000538c62c985ce9c5f165c2a94e2d8bfe078a715c551000538a600d803e9c4f1c143bb4e258dfe1e12711c5270e3a1e443b64417899a13c423483e90a4e105c3b687738f221d8a381c7030ee6149a710c7430f331e6c3cc4e1f99c612a466c4e1d95222a341724e1b8aae0c2270cc47308350876134821d1c2f180c0f24e158b0a19f2709ca2b14520b92708c1cb0516049c0c84aaf955e2ac41724e0f8bf6154a706c28b03960b92705c55f071d37ee1738dfa9c13157c2a94e078dba197a39dc79b0e7538162c8855286370ba418d46db8dda1b6a701c6ef09b60b1407087451c031e4438e4dff8de6178c16287790ef61d226fec6ef0de6168a6fdc42707f937e62ae85529bef17fc2a9475b8f361d6a6fac2090269278637d86f70dea27842d689d89be71bdc48189429bdf0e6c1aa48d7800a235c2c886f70dea180c35084910df617341cd83bb077e0d5457b4deb8bea18c26dec5911b6b1bec37a85cc91af1bdc37a8dbd11ae180c35048d79b7a1bdc37a849111ae37ac6f785490d46093c6f88b1915d2379c597855d1b6937c61278da89bdf14dc29788d709860bac6de8dec9bd714dc29788d709860bac6de8deb1bdb180c2a94deb9b7a1bdc37a85490d46093c2af8db49bd30bac1c4830a9bcf10341f74de581b603026f1c44107e1378622383f09bbf067c0bb4ddd881a0be26edc63f07e10d761ae80029bb3053409148d79b7a1bdc37a86010976235c3514dd7800a2bda6eac37d06a5374e06d80889ba305f40bc4dc5803201726e1c37106a5370637c86f7040218ca6dfc3a306a9240e37d86f71b86240a46bc24f1b520bb42a98b0d0922371409b86f905c20b7416b8b3106a60ddc574855f0ab6155c0c98aa502e22cbc59081830cc6053446b4dbd8dee1bd42a685951b7e1a946e08491026e0b3c17081b10a9e0d4c1be8dd1033e36f26e8cdc302ed373e1bb83529b9b1be437a845b0cb1372e00c8dc980da01726e3c2fb071d371637c86f508be19626e1c6fb0dee16742cf89509b8315342a38b0d033e05dc0be818315320794098820d029604fa481c9030b3224026dfc24f1b52093c2a78179030e36f66d98a369b770df46dcc0db006536de2a78db29b6b36a40bc8183154936ce00c80029b6329dc58684a9163136be0c3837d122536b62a7854d08ba0ffa6d5c59d0b3e27ea6d4c19f02f5369e0cf8b209b4b05040b84da38a8214f46d0c3190691) (ReplayFast.packedGroup 6 0x23ec404879b0eea1e1c00387270f161c2c3f8809b012e19ac03589f711a6036c22280fc8e3312a4501466d8dea1bdc43b86f70dea1be4505866d046e08e447d800d101119b619c880501c2181c37b86f50df2282c02886eb0cda202423d87c90ace23ec00587f103820f5438c866f0f96273c17d89e700fe29243ab8a448f9704340148e748e3301441ea81c10dee1bd437c8a0b08f604343c2878b0f0e1dd4385871900d602bc014807f139e0bec4f347c98dee1bd437c8a0b0cda202423d87bb821a181c37586730f161dd438c80ac8cdb0ce4402810d0612181c37b86f50df2282c02886eb001200343f888fb03820f542b38b1515f61d5c592866d0be61e14318878705f61c2c4e7802900d51d5e37b86f50a7a14bc31e844708ca27da317c3d10aca11dc3ab441786121be437b81e70bf218ca184c6f70dea15741848973126d0c2637a86f7082e03843e582e30a6e0b5c73984170aba15540be855b0a8214dc3dd838f003a00fc37b86f510ee0c24317896901c21be450580510f9226d42b28aa31496047403e88fb000e20223e4c55d0aaa1bdc37a86f914160144005830911f618bc2b38969023a2a8a3ddc6f70dea01442ce89ce882f156c3e488371d810c262ae86f70df215542ad86f5141601442a0853d12e624dc1848549082e1bdc37a87cb1d49105e2aa855b01c21bdc37a86f9141601442a0853d0a6e10dc4f3835d0aca159c4da88fb0692003400588090fe2070402883d50dee1bd437c8a0b047211cc07087cb05c614dc16b81ef004a3aec03f8e7310ed0d765258ae7081e2c52070c6f70dea1f2c2a085371d2603842a385490ab61eec73c838e81c31bdc37a87cb1d2603846d9883686130d244da85650ec9038643980e11d2601ec37b86f50f96014437c86eb0a7a14dc29782ef100a10cc4f38631061217d42f9834706ba119450189f707d2285458a85df082d0d761ae84c090e721cc74985410a6e238c219839891c721cc37c86f705c20b5c31a8209032123762f988cf8aaa154a439ce9300761c7e37b86f50dff1f2c00140e19d2607bc01286f70dea38cc00e803901c224dc38f87450dfe1d960c18aa28e8b15746fa471f9d261bec37c85410a6e15542c38337071d1bfe37b86f50df2282c74980510a8214dc2b289b506720e3a070c0510dea1d14749807b0c0e014437c86f50a8214dc08684db0502038438f859b0dfe0e3c49a876505de10cc70c892283df07bc719485788ba02823eac2e90fa920de2a08537073120162ad8ec48e471dd439147ef8be6154a3ddc5410a6e1eec2a947e98ab6154a38ec71d10de215c05f88288e3b1c7445880bb13251f5619c83068f930b8416b855d032d1eee2ad83988ec728d453980db14951d4e0ca8ec08e5b0bec1cc41ef85c20b5c0ca81ee8e0b1c1439641ef804207ba3a2c59b106d07be2a0853703dd1cde19c80128e53014437c86f51332159c46e471d817a02e4465471384ba05e237ec6fd0faa00b43f446fd805200ac41b441b85d20ce418443cf86720042028c2d71d6e14dc17186f50df6014443980f50f920f3c00141f194ce0df451240ab85ae0b3c2ca826e80a3014475b86fb0dea0b8416e82d7059e065c49880ab0306384a055c6f50df63adc16b82e100a2065c0f840518156014437e87630dee1bd437d8a0909b63adc37c8a070a8214dc17082d70e260e6417782fb0abe27943048473083601fc402800d032a04c2389c7c11d6e0b8416b81951d0d1c261bb8a2c8c87157c18443cf8a8214dc17082d700460a7e0ca81ef872a3b02055c11b00a21bf439b86f70dea1bec50482810df2281c05583cf053e2594305823303dd0f3e75b86fb0dea1f2437c8a0711c6163c51a80db1caa29ca14fc6f50df63adc3e481271d0e246c0018eb70a8214dc010839481571bd437d86f71412014437e86f9140e0a0439b811b015625943e480350dee1bd437d8a0900a21bf426d810d0e3a3a3c0f8c187126102ae305823303e1014637a86fb021a1be4503871300a2201423d8239015901463c18eb70dea1be437d8a070dd60f3c4f8846d00a21fbc52780b1000e002447b858f046e28d4525867101b6190a028c6f50df21bec50380ab12ca1d4c02882370e1223da028c6f50df602ac4b283cf13e21d1408686f70dea1bec50482810dd61d4c162876d0dea1bec3e480030dea1be437d8a0708da1bdc50484db021a1bac02888cf09fa0a942938953079601544ed40518df61bd404b87bb053e01444a947098dea1bec384810d001a26c41e98068879f1bd437d87450dee2824140810d0df2281c37580990136233c3dd822d05420b1405886f50df602ac4b28729021a3adc37c8a07079e1d4c3f78007149e163c5258a3501b603e23a9ceb70df61bd40de81bb11ee384449843cf8df61bd4004800d0fde06f447b40ab8e521c4c37a86fb021a1be450380ab100a0f3c28d846d13e2026404d88cf0f760a8408043cf8dea1bec37c8a070e2602ac40282330dee282430587830e1204343e486eb0ce61d4c04189e50006288452787ef079e39f403543cf9d6e1bec37a83cf07a6246c4d882fb1d6939f637d86f5037a23dc00689b107a60192527c0070012238a510c6f50df61be45038713015620143a982330dee282430586eb0f0619bc394810d01b6190c4f880990136233c3dd82a101f1)) (q (ReplayFast.packedGroup 6 0x17ae37d85ea860b0b9c182430b85ce0c2a1fdc2ed07f50fe617683f886070b9c181431f85d20c7a18ec2e906390ff617683fc87ff0bb41ff436785d60d9a1b7c2eb06dd0da6175836886db0bac1b646c38dee1b0a33ec6f90cf91ba637a86e88cf71be433d46798df219e233bc6f90ced1b9e37a86e68dcb1bd437246e38dea1b8a360c6f70d811afe37b86be8d7b1bdc35e466b85ce19aa397c7870e5d3b2e35686a89c4f175c1cd85d08e9b0b142938e270e993b26220844706423282762c4ed071d3b060c181769d7f04e409047438e860b1275bc2c50e9e1d3275ace9507e13aa6081805a9d4b006403680429d273a4c74ac49114413a4e1aa8e87873624da742c5910d4e1ab42d18e7d8bae173a73ace7306430ba41904e73944230e2737c9371871398e2eb85d09cbb001409f8cc502963866036873686430efc1904e11877e24da6fac183027705dc09d81209b9b05346d7c18302412bee0368058926f007c49b479b894e0d5239ac79b0e69297e1bb8adc86bb0d742c34a4f89520d52525c49106a9292640483f0942b1be437a8a14948b1abc5914a218206397217fc5410a7a0bfc1a44a158bfe282e113865a9413176457e49a38cc61922470c6fb11c2268c2b585671341268e37d86f913ae15a44d14a078c6610fa501c4bd06dd238637d86f911c127d658189f5167927de0c1817893eb111c58f49f195fa111c58c49e793ce39bc53749e78956129c53348f38df21bd40288a010ace23ca4f2c6fb0dee01444fd86831319277e24883f093b71abc34649cf8d8e1a3a4e2c5990f8126d658886c71d811e1629b852f098e1bec37b8b0d0f0a21cc3a949b194e62c2c4d6c4ad06a926ae25583f091df1bec37c89ad13f215ac477494593be25142d689d6933306040bc49818df21bd402889f50aca26aa4bfc19902f525d65858ead06a925b61cd89698332174a47fc6fb0df21bdc47f49658206029a4a4c5ad02f523b637b86f51292251c475c68106a9238647588ed0aca23824a9c6c70b7124de081806092632cdc58e880515d9248e127817a92031bec37c86f70b3e167447fca0511ea15ac4d748098d0e1a1400347f184ba05ea3e5c37714bd07c648085ab11fd03861a5853705ae03842a083950df61bdc29782cf04de131c3e588090fe207c448dc97f121f166c4c041f1869607c425687c88fe31bec37b87f090131f2c2a0834b0a6e0e5437b8173121e250c34188088f970d2c29b852f098e1bdc48d81f10f9212b43e5491b869614dc29784c70a820e5441b8808921f0d2c0f8825d0f9123ee1b8835091ef375c56148e3864e0bd243bc187146d21ce1be8a36906f2424343891290130d2c29b852f098e15041ca8a3d150236bc0c38909017e22023f8c98d0b3626423e5c90b0d0624a23e4c37d14791eee2d885af00a11e1653b84ad16691d8e53b825d16691d660ff80948eaf12b41a94753938a27042cd89128ea31f0437d86f7136e1c9e2d5890f0b3626e2057c10d00fe08d405746198c3218a42a9471f8a161ba238cc21f03ca0abc04f470f87ba137c2a245e38de6178a386c6f7048e188433c40f7822a03da0e6c1cd0329064617281f3032119b62ff83fe8cd7155c742462f8a5214b41ca439188fe143c1ec854485c7149c7548100853f01cc0b28012800f001c00c871e800f14dc2a08007053e0e44010871e853f0b8416b875281c3150429b82e105ae0a7a004c3470b0d001e0038347000e155c00440078e3e1bdc37a86f914160144171853705ae006400f80f510ee043431785650ace26d447d800b01c200343f8880907aa08e423d80690e1a1dec38b80af00fe01f400389e712d20bec0938ec08c5f1bdc37a853700320b5c171801f01ea21dc1708a350ec619ac213809503fe2a8c0c8862e8cd70084585801f14e61bdc37a85370a5e2c5426187188c5f060449b44378df61be419b8ebe882f08dc0a943098bfa37320dfc389003a0102003c0070dee1bd4171853705ba0b5c03d80f7041621dc03e896881c3014437b86f5037e070447d800b0fe1021e3be806b8eea1c3a003c0070ac60c2407086070dee1bd437c8a0b0df61bac171853705ae021c20b80f710ee10dc404823908f619cc3c287870e160d7408680510dee1bd417082d70fe2003c0e083d502da01aa21bc007061225b220bc00706121bdc37a841712da202220bc025000e158c30386f70dea1be450580510dd6043c11c847b0ce61e143c3870b082e39c43f844178df2001c04383090df60d76005858880131be4004406b80d6009c0cb893681fb17cc32c40878df2001c18480098df6161a003c2d701c214dc171800701ee03cc00d871e800f001c37a86f710ee043437c8a0b00a2150429e8009047211ec04385650ace26d447d8349001607bc3f8802503820f5473a40878dee1bd437c8a0b001211ec11c87bb10ed002600386f70dea21dc08680e10c0e1be450580510dd6150429e8809010e0d24004800d03de1fc447d802503820f542b3823700d603f4387845d0eea27dc3c58e62810f038437a86f7000e105c18486f9141601444da856501fa17dc3188401010e292a07ec6f70dea14f429b843706ba279a003c6f50dee21dc08680e10c0e1be450580510dd60bbc402866d136a0f442b2847714962c543178333057a0b0c116823704721d443ac875512ea) (ReplayFast.packedGroup 6 0x380c7db8ed31f653ede7b285910c063b2c6e68f3b1e82380c17485530ac23edc7dccdb316a53ede3018e611dc209b4106862b0c961b143514f418882111c7db8b6919620ddc1a984a91e8230e27dbc6030b220ba47278553073615841aa8351092212a41bb8c371dc209b431586a89e77180c6e685911d963edc7018f3a9f6700147d94f3b9e763b345a94f3b85ce398410689a31e753ede3018dcd0b223b2c2238fb11f6b3b345b44fb39b9a30e27d8c4411f5b0ce418f4f658b223d947d68fb1088e3ccc7b44fad9eca16447d68fb19c063b4c7d7c00518dd3eb630184471d963b345cd4f659eca0efc727831d08820c8c7018ed5196e31847d4c1831cf63b827b2c5910c063b2c7b28e031f513b2e0c3837d1d963eae24883529f533b4c7668b5e9f4f060c0924fa58c92191437682a31e061b627d1c06d00253e8620083ea9d9705e42d3824f1d953e7e254835307de0dc42008ef69f3b0ddc7cdc3511f330e6c7cbc31d1f2b0c8c76a4f938882393c1cd835506a212a47c8c37d06ee318c76d8b909f1f198c332866716561d327c6c35107363e2e19c831c9f1309dc28f4f439e8605e27c2c55f02fa3e147c3c14b02613db60be8f6c9f0b0dc42ce8307064615c27c1c59105ce157c6f64f818abe0dc477b830708020c8c7644f7f8cc618527bec117022602827bdc2e91ca93de60ac81469eef007c7bac10300b13dce1bb8ddc9ee310041f64f6f84c6078a7b6c55f1ed705640984f699a7231bc7b0c37704d712a41a9426584ca09aa799c4471a723d847994f67835a05227b2c44106413d8e2af813484d709ac1724f6186fa0ddc5cd8f071a713d7e7018c8f0c06154c1f6855f081a31823c1c7830f1e1aea0aac1a702aa05121c6c38d06153d760f3812e9eb705640974f5983323d5e0ac81449eab0ddc20682f29ea7080c7704f51835a3d1a7a7c6450ade1b142eb859d1e9b3b5c2e64f4782920514106864b0d8a17542e783db1e8d3d2e324820d028e052c2b9856f064616747a4ced70639147e32586490dda0a74333825f0e761cf43a1879d0a3e1b627a3c1d31c7d3d1678b819902f63d0e1278f149e833c1c79a8cb09e7f0ddc20782f89e7b066478b4f3b8fd228bc5b94ea38d8a3a8a73ec6470ade1b1473e4f39945e2e7a79bc20d02913cd61bb8f3385f20fa41a94f3183063c3a797c14b02413cb67018ef586aa110477a4f2b895237bc18e4f29824a093c7064f27835a0512792c32305e93c8e1df831c9c4f05dc1a885a50332389a790c41107d93c7e1918f1d87360c72731c1770b4a06647314f1b88020c1278cc40f07d93c5e11181489e2b180c11181e49e270ddc1a84f0f82423c260bb814b03320512783c01b1d6b0b9c00147e985ce17d43f44bf58b220ba46fc4a0397ea280c75a8f0718a612a41a983ef06e20ddc2008ef719f53c1e2c88f070c063c2478783ec9e230a140ca4f0f9c0610047878c550cc610443248bc9041a07fc0f04f0f8aba080431c86ad0b4e3c360be81349e1710341f64f099c060ddc62482e71c113c1e2238f0906a612a47838c4a9e13111c1bb8f0718963ba667984a90abe3ba22f0c5e102fe1692783c4410b220ba46fc831f1c9e0c8c1cd835506a212a41f48ec918a93c16058808e9e071c0c3d14f0186460c72769c6031da53b9e35685d70b413ad67738eb4924724dc510819912453bfe1008ee09dfb08347304efb85ce395275ac26d1d693be6322856d0d8a175c2e64ef78abe0c2a773c441088e3b9c6848edb1dca2e0277ac39b1c9d3b9e2238ee71dc2079c10081ff1a162fbc779c6631de3104430a4eef8a9628ba776c37705f13bae0c3837d0b4d3ba61a983ef06e20ddc200830b19e53b9e2c8844105d237e4727831f07360c8c1aa835107d20df476d8b831d93198c30885990ad9280e7678ca9140630d42548e0306aa1104223839b1c9e3282501c6030b2209b4730820d1d92280a772c37d1dc7393c76bc39b06a12fd67678ca717ea3b846288ed71c053b86301826d03c52fd610081ff1a522fd42088ed707d93b7e248824f14413b5e22084471a0e393c1cd8ed7149e31426fcc5f51bf13b7600d80e301a93b6e1748a2e9db30df41a84ed785d20d441be8a2f16fd3b561bb82f49da709b4730820d1405295e7308a569d0b164474285d51da312446f74ecf830605e4092824f03ce3a3e30181e29cf7079c0924e15824a38360f381e29c0712a41f84a038c960fc436284910d551e462488eca83230a2c0c84787821a380a3bdc2e71cf51dde0118a02815f11d40574775821a3a3a3b8c2431c191d3e37c8e148ce71bc433946718de219c206fc10d01bd037608680dc8daf1bb436b46d98dda1b62369c6ed0da51b5637686d480cb0444032466f8de219ba033c11100cd02b608780ac8d771bbc35d47418e9e1d02392c74f0e491d7e3ba875e8e571dd4395475d8ef61d723b3c7870ecd1d563c387548e7b1e4439e45278eee149a3b7c7710a4d1db63b785268ed71db4293474b8ed6149a162c74b05891d263a482c49d9b0b9c6d940fb821603ea07fc10b01fd03e608580f880d3044403441018216040238fc6f50e3d19b6176866c9ce304447384e1b85ce386a4f0c7bb13c103ce08a80f2860f0b9c18340f1822a03c2077c11501dd03d608a80f486d70bac1b545ef8df617ba2f6c6fb0bd9))) (q (q (ReplayFast.packedGroup 6 0x337a7f6c1b31fd70df47f4cecd16d9108e21183fc9cc70e6c7314fe7892211047c44fe580fa39b27f1c6c50c963f8610681e49c2b060c0bc824f0c0238527efc35306e20c2a7eec0051a6d3f6e25984b70a893f666d98bb09fab1aa436182c70dd13f4e3258fc7841a385a7e2c42507f53e2630083fe9e9716442ba4f3b81d2033a79ac30d06ee29447eb8f4b1dc719947e84ebf87460d42673c58707b617b2528c17702f206641278149041a192c36285b10b5a29441aa4aa999ce2a9c5548fd09ce70d1c739440789520d4c2548371080d3a8e7e183509ce7100470d4e11835a2b260b1814495430d4c0bb81790b4e12440cc824f0d5a052475186a4950f16443f441b39e8a06ca528c4910d4a1ab42d14a418bb215c20d3c1a702be0512467c0d1022a03ac2a245758bea233a26cc3471c35124e25483ee880f0c2c197c40107dd06ce26c832f0366101c33f85750926067c5438e0306a60d440bb817b092205fc0c38185049e1a9c37985ab0c960844107825f0e7638443a18f1914a2289c76e8a40950f11047718e7289b306cc2ba832f080e124c543837715162a3c2208447088611146588fd11f9a32da249ccb906ee3c4c1cd8353092212a44918c40880f06cc0c1817702f2093c20383530b4e124435686a50d8a3afc0d9840706a2060c1cd8177033e0cbc2ba8441088e3cd47278d3a880f060c0d98177033e0664197857506fa0ddc5c8801900da017402c839b06aa12a40818c6283670cbc0d98c9f06ee3f1a0f4c5a50b42061435d41b3865e15d40c181b302ee1d6c0c18179049e0ddc0f48cf30746111c7018e9483d3060c0bb837715660df45bb837506f605e4127819d034237f47eb84931c0631240f48bed13be3b720f4c3ed024a101c0f482710e99124e7eb844108863cec72741b38306280c5648cfb0ac60ddc4fb81770532049409082f50b4a09c411781b307a237fa197c575065e3b3c26c849315422a1c739c19f06a20e8c7394aa18926067c2238aa11ce70d4c0bd84910952093c7394ee58bb216d41a9817b0b421b14248824f0d5a1a92550c447152a2a4c222844305de0dc47e8866b19890cd619a831c8927124c0cf8e0302f6093c543835106a60e6c24886a70bb22a846e6c33706391a9e2d085b50d5a1b14352c6a70a9a1a92550ca21187d2a1e0cf81770b3a3f142db44938882067c0bb817f030e06147b8844508862a1c37985d90bb616745b78aa106a639742498e74950f11042db839b06720c6a26ccecf09b22a0e0028cc689b313647678e0308e2310433f8ce51cc23c1c1068b71030e0df477581790bc23e2226ccecf08823b947668b7088e3155c19b831d07363ef41a8432f8aea3b3c654832f1942111c1d183511c060df461a8f0716c90cbe2ba8ecf19523f5418682ef065e3734653432f8aea32a47eb8a87150617647e9847109b23f440bf818506a20d4c1cf8493065d3f5e24e83a506a911c6332856d08e20fb27eac30d150e2a0c1778441088611147b88ca71f8e3f462ec84d91fa605fc0c28fd09f8f0d441a9839b092212a47e34fd186f63f427e9c1a10da216d226cc5d902f205dc2d185a50532067426c82771fa30dd4197c74d0ede199c31d832f0ad93f3e0bb84471a123b345bc8fc986fa1d6a7dec3710fa93a161d183169b9b155c19b831d07363ef23adc3510b5e169239ec6630ad915d66e6873d1f921d6c2ba8e851c0605ec1278fcf000a32c41bb8fab1ce53f3e1df8fcb867a0c72708ca8f15161d0a3adc5751d0a111c220817b049e0c84658837706a612442548e728e571cac1624575800a3a143ad81871c2206647018575196230e4737ce871e2515d62c882e9077e0c742e885751bd938460cc8441088e0c845b48cb11b930064789839b1b911d6e0028e850b221d6c0bb81991c2232c47898e03073639ba708c1990b22380c71383771c2230da3adc44108861114190875a9f9337347ddc5911f7539d6108820f0e991d6e5498a950b5205e4713824f06f60dd43a5875b07520d5424884a91ce93a160c1817902ee093c7e48e849d273a4c62d4e8583323a143628ebf9d7e192a7e4c5910306389c1ba837b02f2093c6fe85a90882111c22184451e6a3f247e58fcd867a0c7a7e5cad90e961d6c1d48355092212a45108c5a9f9316440c18e271f870dc43354fb787521d763ae876e9ee30cdc18f473d9b9a3edc39e8fc31ee2327c1bb8f1307360d4c70184911f8f248c61a4f719b9a3edc1a38f711c353f0e2c881831f86380c0bc824f1f8e3a5678983551d2a31227e1cfc3030616442ab8fbd0736398c1b8834d1f420c0a7e1c1830b220c8c1a38fc31f8f0e6c7318fc5869a0fc27e1c3171e2633ca52bc40106151cf67db8dcd0e7a295c18e839b1e26327c52b831d0736155c7de4a5786460cdc76a8c9e8e7b060c701817902ee37f412781991d0a1b143258645045a083414c867f024a048413881b304be295c39e4fc18aae386c183847d09ca15127dfc4810cf13ef61a883711ee20c0a39ec73d1c793ede6e68591088e110c2228fb71e6a33cc7ddc6031f653ede220831f1c9e0cdc79dc39b1e76060c1aa83511e6a05e40bb8dfd024a04842498375156609c414c81b3045e1d327d9c2e70aae154a7b2c0b100293d062548c489e773c4c64f4dcd8b52280c30185911eca3b2c6e68f3b1e82) (ReplayFast.packedGroup 6 0x2c5e0ea819900e22c5c70a8e6f200237240028e5c9cfb02c40494e5d9eae39726e4c1991732372469b4e6f9b2635cc8068d4e9cbb33dc8068d1c9c2b075458b8a8d1ae638540028d1e9c2b3b345d981871e85329e2af8a88962f2c5c6538e151c42111c7018c8d201a318a710cc711ec234ea70acca7162e06647a28a03000a339e7378d3a996f34ec79f8c12994f2c5c0388f4514063bec7cf8b67800a31c258bca8d1e8a280c0cc9001154e2c5c701800515512c5e2238443088a2aa4254835306aa0dd61bd837706ea2b6456d8fb695532d646e48c5a954f2a9c2c88ed2954f02dc2238e6f04da3a4a54ecdcb16b12a367c1807083ab075454e8a91162e2c645468dcd1ee20cdc1d783bd1f812a760ea8a911539067619e819d053e17b41ed831c953b11c47c98e0315360d441a9839b09220c741918ed51246318a54dce031f212a460388559151f0ba4514c5911bd9199e0ad814483ab28a40ea8667151b3e746a74a8b9c421b620eac19903a92a2609a81e302fa39fa514c1991ef607543338f9d18c63e4c701466780e2199c7c645f1840207820eac591077e0c7472785d10be2074c0ea800f0133026402f4a2789523cb2333c55f1f791996038837719e63e7c3328c4a840b156476e826502d60814099466585ce0df45178b788aef36cc5bb4455882a3bb2018c187006106ce34b8638833b15640b6833d0b1501c60ce857700e206cc3008e1508aa0d441a983a3092239f46584455833a06cc1768e1506fa0ddc5b3419d8aee01c470a819d145106861a8859d0b6d06762bb80711c2a06741a8875b0746061c7da419d86fa0dc42bb80711c2a19ac22a8a89036618042bb835509220ff42128f890882289c2ec85b30dda1b3c2bb85d906ea0dec0ce81a1033238540a28a51029606142b786670cc61994553874c944f15dc0388e15144e28a60bb818714520d44544c3a31f6928a60be83710b3a16dc1d18ea516d1289e2bb80711c2a067c650846787462a6c1a8407180e206cc2bb815f9fe228a40bb407180e206640a4820d0aee289c2bb8071033205140a5815f036638541bb8a8f151a2a445458467150b0ddc18685d9148215bc1918477063a3f441cd86cf0b65057e0d98ff10aee057c0bb81b3145316747f785b682bf15dc0388199029208340af8a2786a20c0e1cd85b11c9e1104325415f8c7a06cc0388577033205140a4814b05de0c343008e150b520df40af85630bb229042b7832308ee198c18e839b06aa16cc24886cf07fa1094554415f8c0211542ab83371ee2373418183f30c020ff47c4841d084a0c6480884550aae057c67344559d9a2dba038c1b300e20d4c248901880e301c42bb81b31c2a0ddc64f8a8d1522067c0bb859d0b6e0e6c1d2845508cf0cec65b445586ee2a2c547830d1ea1112e3328f010ad901c62bb8e1500e205ec0bb824f030e112c1a88ee5073637346538b6f1f8e3972225c57700e205dc0c3859d0b6e16d41cd83a50dda373470a8ecd16de38540d98ecd1456289c51482ef0aee0c347e88467066a112c210845480e315dc0d986011c2a06640cf8a89150a2a6c1a883530eb60e6c248818707fa2d94210841d1b8a01c422a4a9b86fa3fda0d9ce150aee06cc54d8cc307463c4c65a8feb06a12a6e70a81b31ff615dc70a81b3061a2a6c54e82ef1dc611c466d85d91dca16dc1cd83a51ea30c747e883230cca15b2771c2ef0aee38540d98f51194a0c3454d8a9d033205140a4814b041a403c22086490c9616c4367835108e23b8c66d500f9ee20c7c66d832314813d4670a81b31ea23fee7ce8cb49ea338540d98577033e05dc0c38b6d003205f419c806d1ff6010a70ace151ea13fa60c18f299e5205e27f3cecd16fd3d462bb818302ee1d6c1bb819f03663d447878cf69ea315dc0c181770eb60df40cf81b31e1e2a0e7668b7c8aef403c2bb8fe90c023ffc5418cb89cfb0ff4550c4011dd92a0e80785771fd22a0c7668b71030e0df45508fe706a50cee22e8e57063e0f6419d457795063fa430082ed201e39f48008f510aee124480d83fc8aef180417685910aa60d541cd81ad028a15dc2e84f5185da3d4480dc4011dda2d9e6d98b669ea318042c883fb08823d4273eca83201e16447f486011f661fa480081ad1d9a2dcc73e8b6e86770c7c7c4833b1fb5406622e8f88889718041fe83fb08963f6a22acfdb0a8a11547c450178d521a8c15b871ea02b1aac35082890d85404e14786c2a023090433c500f9e622a0a7f4ca8303663cc466e8fe9196a3c4c1cd900116da06b46e5500d864e3b527f4c1b320023fa2805ce4f063e0e6c19183510b3a15b2802c7d506723fee1b88f489cfb198c0a281490296083473e4a83a00a2a0c7fcc37706a63be624886011ff52a0e7fc8ef91d9e2a0c804c00519612a0e7fc8ef91d9e2a0c7fc800520110c0e1fe83030922370a804cef91d9e40047da500785da36ca802cff91df23b3c0d99003800a330a800c591030e0df47134ff99d9e06cc6528ca90c023fe464f8fff86ee3ff61a984911ff70ff420082f89ff306cc6528ecb8b2218047658ff79d9a2d9277ccf9d1d9e3be27fac4251c6d3be677c8ff319720ce422e831e9fe70efc72b4ff186a23fbe1cd8e569fdb0ce47914ef9836632d40d98cdd0b223fb41a8839b063a393c19183370882336c77c86630fd2)) (q (ReplayFast.packedGroup 6 0x157c12781850bbe05dc0be81350c020ff47c48421084a11048098fe30d49177e1a8835309e612442f0824f02aa06140b982991bfa169c2d286ad09a209dc2ef86a50d8a18041fe8f89084a11047c7864496570fe40aa818500e20dc41be8f811dee1094546cecd177d0fe60aa81850c020fe47ff8d56951314a437443f987f20554544817687f305541fc81791513061c3c8cecd17750fe60388155030a1804176817307f2323465381ff000630ac00c8dbb17750fe60d3818483ab157c0be813503ce0dc42cf8ef70802185a0aac1850c020bb4038859102aa15642a9415582aa06140ea879100e216440bb817b049e0fe4800860105da37e454482ed0e7f36cc5c943f982fa198c1fc849106a616742cf856f0e7e2afa544c37706a6124435586a90d8a1ab454485a087f3198c1fc4a898c023e241fe8441080219142b282f287f3180435586a90d8a1ab43228611088210041fc4a6f897e3e220aac18502aa1e421e3c6010d8a191c322820d0882079434e8f8882af05f47c341559ff20bb40aa900103aa000c7f98019000a2e220aac071078e06642c8860102aa0ddc7898353073612442ea8f8907fa1b1422084011e8e1914179866306460c9c18e8d0a82ab01c4176800315f60754800819914de05540a28157043a00645164a6f80322dda2bbc2ed0aed29ae2ae8a888f2306140ea90011ff20bb46d98b8e8e773fbc789464b85da28ba1e3c59105da37e20eac5910c020bb47048070834f0bb472a418580e207540c281a7078e147c6c944098516070c17243c7834e06140ea807102ee05ec0be8187049e2ecc2048d1f1d9a353c1bb83530922192c1e3440980e2069c0c281d502ee05ec127817d1eda353c1bb8353092205641e3c131025e151c2a4855d03ce1aa46cc86ad157d069e0ea873b078e07540bd824f0c9601c40c281a7078e07540bd824f02ee05f42c88131025e10242a4855d03ce3f741bb835309221aa43568791157e298e0028d748f2300146b8440980e22fd40be8591026204bc2a483c90d8a1024789839b1c9e11047e944099a9a3544331900b088219120d3c1a702960f1c0ea817b027e093c7e341a780e2157c098817d034d0f1e0ea80710a3e2a340c281d500e20f1c0a5817702b21022332cf9d1a99102668e8cf706ee3c4c1cd840911c63412204c59117ea393c69084410cc90f1e546818503aa01c40bb817b02fa093c2c88131025e15242ae81e71e4e0f1a1e4c6ab0d46138480943c79a3a348467b866306ee184c3c8835286eb29bc53582e4834f07540bb418583aa069c710837500e200140bb817b030e093c53182e9079205dc0c2818702fe05f40988135029604fc1008a9b06ee3c4c17c82f506a610342018409078e12745958b2d1ce92a6e6d98b90879338841ba8177030e00140bd824f14c606142a385491f26380c54d835306a2124424e83c89c4301c42af837502ee05ec0be824f196f192c09841ab8ab206aa2b9c6630ae5298e69d8e21196e2e741bb8fab1db9069e0d3800514c534e62fa862d0d51298e0ea83758e760dd2530c16d0ab204c20d3c1d5034e1cee038851f8ab208460bb820f82fa05b409841a7951a069c2c881d500e219fc531851f02ee05ec800817d02fe0614127875f06a612442548d39029604fc108820f04be1cec5108a609a7334e4098812f0a92152c0f386a90d5a390479c8c729c83103430b4d399a722e2469e8c5b0cc63b740978bff03ce3bc23afc17d06ee167c2ce8d391a7a198c2b786130e7f052c7ae451f83aa069c546817702f6093c28f864b82963f1c09f451f830a05f42c880710a3e0d441a9839b092212742548e4f08820f242a481308793093c33f86ab0d521b14356864b0b4208441e4825f07521d7c39f451f830a05fc2c88377077e393c2208e03049e19fc7208fc70a3d39067018ed318c12afe331861294c701c42fa855d0356052c0bd813f049e3f82530ca6114c61d0a332c6631e9d11c61ef8e3e8357394409841a78b220754038834b06ea156455f84710cca069c0ad89cb035604cc09881f30516180c72182e50aa614e42a18115023200047204e5d8a72150c08a81191c830e3c0204a91830e05da332ca910cca33cc0bd835320023cfc127849109522de45f78edd189511c655f80710ab218f472e8471034e056c4e581ab028e04cc098828b047639041728117022614fc23280a0957f01c42ac85910cce39745478abf157619946798f13073617441a990011e7e179424884a916f22fbc1028c4a9cbb01c42388a029b9310345fc4b1786fa0ddc5bb4afb8c0607e47b74a039f3e37221bacf4514050756038837503aa2c5c57d81990cce347c0028d729c4f073c2f64afb83322bec00280710cce3eec67b8f1307364004673cdcb16f92bee0cc8fbb1a6e3c4c1cd9001154f372c5cc437580e2066458b81d506ea2a9c00284470cce2bec67d8f131c060e6c49b8c5295f7111c3338efb1c06314a553c199154e339c7104aa780e20b9c72a8f9f18e12a261008a8886eb01c40cc8b170cce3eec1ba8005088e380c2c88071154e31241bb8f3f1c4e2f240be874507da103462a4aa7a00206647438a9d9e262ddc00d844582062bea1bac1d5162e3eec8008199154e39741cd8a9d0952380c1a98443088a0dd272ecf1306aa12a462d4e1584da28826e4cefb1895) (ReplayFast.packedGroup 6 0x2362570c6f90dee27fc341898e92f70b841678147036125e640486f70dea25ec340897895b72c841938afc95b31bec37a82e1059e06c455dc3bb0b992ad6175800295671bec37a83b30b992aa61b882f4954f051456a4a9d8a7a14dc1f98434951b10341f54a8582da39a2535c17b0f760d5252ec80902f529663c7876a928b100417b46678cce1bec37c86f5128925462d5895094a320240bc46478cc6191a4abcb15081a2c8a4a7c463063d248e005831c92430cf42c34905963a1b1c58f485f96521b1c592475f813a017a0f8c6fb0dea07c239ec1811e1d1a9e248824f0d49199e3dd86fb0df21bd44a785ab12ad19965858af7064e2b7a2dbcb0315de0c9c59441f18aee07c448245b385c20b7416b82cf146a28c41938a2c8aef1eec37d86f5123a16b4490451f83020482161c2410cf50446088876f0eda1c0438a8069058639b2078c0f101ea0a34049444b89d20a1c07a444389ba131a1d2c6030bc10c0e148819483d322e405c885e834317642d2415f834205540ce82ed02be07a40cf83f90746000c00c8a91171107a667983a303d20fe20afc1a1033a05540af81e9833e07a43ad81870aed07a61be8576834301c40f4851f03d201c42af819d0c0205dc0bd817d049e04c40a581a11fc204fa0d0c1e902aa05dc0c38071033a18040d08ee51fcd081630084bf07f907a60f48155033e08141d18ecd16f2061c7e4420580e205540ce860103d23a8c10242118d8a16ca102c19f033206841a8875b07360e8c0c38dcb16f107a61a58071033a0554546819f0332157c300867f03420d443ad835307360e941cf85af02fa061c2d0813109a2052c10281e9041e372c5bf420f8cc615ba0f4c5a10dde34a40f48acd148215bc3ca84770e0508163008a6a83430dc41be8b2d034205e40ea8f851a5106861b88ef708022cb412781e31d9a079c5bf8f7f1705067603881a1033a06ae0ad8667033206aa0cec071034215640aa8205033a3c4c1cd83a3041e067c108420f9f2e34120cec20502aa01c40d0820f0b5233dc0ce8fdc840b055403881a10ab20c0c1bb8f131e7e0d4c1cd83a3092212a4102817702f605f412786a70b363e7409a81e71c82248c5e6874518e50816181837702aa0d4c25484911e260e8c1cd8f3f034201c40cc819f0eb61eec0c38f9915762de45f78c4b1b8a01bc102430380e206842ac821102aa083c0cc819f06060e6c1d18cf31c9e1104701893718910c0e1a88ca706fa2a720d0c20f02aa0684221844b06ee3c4c1d183031dca16da181cf1307460e6c1bb81990eb6061c1818aa68b6f19946b8444b8886055410781a100e235345718ae10bb23d642db8ee507360e8c1d28fd1089634da221c155041e068439e83771e260e6c1d184431dca05dc6b8818705d23f6239ecd4d19ee067c772817706e20df40be8ea51719110e1bb8199033e1d6c0c38ce686070c0c0cc8f368343083c221873d02aa01c47a181870ebe06841a88353074612a47b48aa903323b920d0ca511eb20682528c3771fae0e8c1a68f6915b22b6c5c7475f9e86061c0aa82e90ebe06841cd8e4f0882380c5288ee51b662d7a528c37718c2296452e8f348ebf06640a281490296083418183510b3a0ddc1aa85b309521bb46308a5915091cf6221820f02aa01c47bd873d14a206841d1875f1dca3ccc769801f0a9e000a528cf5900e11d7e77f875e8e7b02dc0aa817702f229440cc875b049e111c1bb8e928887055410780711776110c5598155033e05dc0d083a300e2157439e875f1dca3da2559c19f02f6093c0bb817d196e01c239ec2e9033e05dc0d0839b0a8e157472784411ebe0fc41a68ee48887329c1cd83a3088631446248c4b1a9e17641bb873d1e1a1692221cfd70952380c1a9844306ee2acc55a8fd119f1353e62481ff1e7e2f2239ec55d1c9e0c7422083231c06314462a85d90e79329e7898f4106a92eee0aa820f00e22eec0cf817702fa007c5fa813102963bf409f4bf58a96000a5ddc15500e23dec5dd83a319e63b840ff8f3f17dd2eee05b826d1d292e3e1f884431fa12d8628a83c295070c8c18f420f96c20554038855f041e0b9c001801f0abe16a40bb8199033e1d6c333837106fa0c1c191833715063f3c7cf8e8518952d860aa80710abe0b9c0018bbb02fa061c09a81310296007c00c8b611f3e2ec42ec856f0402198c5da4b61971e08042ec856f0cc62d825ddc07105ce000c0aa81770eb60df400f801917763e7c5d88f810c06329c1008bb497772e3c3018ca71f0208045b04b918d761e3c71e4b8f803e2d7a1fcc1a102ed0f1e200849107f905560aa807107f215641078178830b056c0a34155849e01c41fc855902aa06145c78b9106a612440b6813102fa169c2d286ad0bae1a942c48661078d2e46176837d06ee2a6a5c7c07107f20614335837106a61244300834b07fa108417d8ecd072a05b403a8012965b109477b4b2b830e05e2546c55905da373419b8643060e10841eb8a899d9a0e522efd017056e2a2436143f98bbe0fe22f0c1ff03c5177e1bb83531df206121fcc155030a0bb42ef817902fa061c54d83f902aa061430080710abe2cac09a835303ce12441fe8401084a3dfc54645df87f205540c2860100e2093c2ef8a6b03c607946ad81e7041a198c3248615088210041fd45df87f22cac1a9849100e2)))) (q (q (q (ReplayFast.packedGroup 6 0x664479c6f70dea05ec353835491b71bdc37a817b0d4e0fc2438c4910d4916ce37d86f50b220efc2e6403590e216cc01a802d0646235446d88eb8bf63a6246dcf7b11ae2b546e08663194d2356589831d07360d4443ac3710faa09f2438c5650b66158c17082dd02e215ac37d82d70326235435a80350646150429b890111ca38641c747ed85c20b7416b82cf03062aba064c5fb019116ce2d98323006a0ba418e8011009a000a2d9c323006a0ba418e85b302921f2e02a80028d6b060c0c38a2a8b670c8c01a809b063d168629b82d70032007c07a4035942a00d20bfc80511e500d62b28051005a0c8c2b180350b6e2cf471b86630c7e100459c880507da2c7a01ac6030dee00d424886f50d4216442a0852f07861bdc01a84910dea1a9412783230ac605fc0bc817b060e061c0cc8dcb0b650fd619183070cc905fe2a08537072a05ec0cc8dca81fb0b8416781b10df62bac5688b2f06ee067c4a040358aca014423b802d06461bec37b86eb05c20b7416b82cf01fa16842d18371079a0c1c35a827d02fe061c01a837706f628b41aa84ff0a4e1c44033806d0fd900d62b1832306e20c1c37d86f713f6199456f82f113c60c7c22083f3006a2c1a07ec02d0646158c07e83710b3e0c1c13e83f50f96200c56f838314660c7c2208035160e1804433cdb70aa5200e1bb817706aa0cbc3dd8ae88f9719941bb8add06aa0cbc1d18ae887eb1bdc37a854f0aa23a0213ecb1306ee2bba07ec353005a2c4c2b283230a8214dc07e838f1c6e100413e8b0f100a0fbc583427d88021be437a86630c162c442fd865b0cb2110413e83eb160d09f637d86f70dea0fcc13e86a481fb00b458985650646158c37d86f90dee2704183866515be0c7c2208035160e180418483f30c62032646d8b10806b1be437b83eb151a10046f58b0e805b0c8c37d86f90dee150429b852f0cfe00d4028802d0d021abc06487cb01fa0e3c4e084c107ea0d4c7618b0e87eb1bec2a08537071e14bc4e084c100a21be437a840107ea2b8432c89bd0c7e0be457640fd9c6e219c401840105de201407e844107d60d4c58340fd80a21bec37c86f513d218fc07e83ef1261219e33f85370a5e1304402880386a62c3a3e5c6fb0df2150429b852f13f2271c26383951e0e0e3a064c02d0d5e00d419186fb0df20dc42cf80c9125a0c1c17082d70326370449340c9805a00d402886810cfe14dc29782d7059e032405b84c704de2792116c6c7165d0326191803506e200b41838051019213fc116805111d62b7a116c56306460dc418383f706ee0e0c3328edb146503261918371005a0c1c1fb86b508ee0f3435986eb0ed60324700822c8d6b28441bb8a1287ef1f2c533422d8a6e19fc2978323006a014401686810d661ad411684c10d5e158c37c86f707ee0ddc3328b0f0bee18c4570831e87ef14dc29784c100a21bec37c86f70dea2b7c575837d0bee18c406f8ae10cb2219c31f8e8a845b0dc437d8869060e037c1c1837d15bd032601686b308ee1bac1e6874b1d4e1c0c1b886af006a0144340867f06461bec29b852f045a032426089e5060e030c74588c50d9603fa064c02d006a014434086fb07ee030c06488c5055203fa1fbc371005a1abc01a80510d021a0c33f83230df61be437b89e5060e3a2c31f898b07ee2b84318898705e22baa116c78b0f46014433f85370a5e18f433782bd045a08cc36d85a91006130417685fd1c5d200e37d89e512de09f60eb8962805b00d4028867f0df61be437b86eb0a6e14bc502847710ea13044fd880909ea279c4ca80b70b42168c1e684cf005a21c40618803119900b6086827d005a388a401c10b055224d2320c6fb0dee14dc33f852f098227ec26789e7016e014427a86f9140a1bac74586cb0c8218fc4b889ef0136027440188cd021e24d607f87050a4d249e587837715d521d637b86fb006a19fc16b82cf10ea26540d3826e90eb1bdc37d80350cfe14dc297880913f6069c2634035806a21d42b285d90b361abc2cc89350d02270c33f86f90a8214dc29782e105ae37040c98927122e0e3c40284c0926b1be437a82e105ae24d40c98dc113870f4459746458d8e191243ac0350aca19fc19186f90dee150429b852f10ea17642ce89cd071e38dc4e184c113fe129c4b68b18938710042a085370dee1be44e6838f100a1844597896d8df61bd41a88353073620244bf85d290eb17642d3837106ee0c1c57483d194a20cbe37d86f502ee25b41aa403d824e064a01ac5650ad20c8c2b186f90dee150429b803d0cca2b7c1c782e9063e00d44e6859d05e204843088a991b822c3a01ac67f0df21bdc2cd86af0b32245c58787c10d02270c57080350c6900f6509856507a219fc19186f90dea1bac2a085370a5e32dc2cd86b30d6a1abc2cc832f161e24d43e088051c6e0e5458384c10802009401e8a0110ea12ac24f80df07da3804235876a996f15941918e3708021844587830706e2169c6e0818315310cbe34086af161e2014583832f1c6d329e56888d716712eee37b86f5171f292c3504b5f86461be437b88ff0ad2159447c4b2d83da048a58ec1811ca52b8e0908a9895c314dc29783f3098123ce7508b1e91e3088c0a348db8cc62c3a394c8db0e52202447948db8df61be437b88f110121a044ca89970ace236a478c6f713ca2b842b388f10d06) (ReplayFast.packedGroup 6 0x1bdc4e488e90ace2732022c01b01c60112439caa50306258455288e7166a2c843348b0d1cfe1ca4248890d06a63b3443948e78dea15242a386f70d4604b612789f6823b258459086fb0df20b8416b812d0abe156c597866311ce04742cf8599032624b208ec12d12c22c842af8aa50ab62cbc33186f90dee23e455f811d12e624ca473c961164204b42ad8b2f0cc61be437b88e705fa256c59a86af16be26ca4adc669161a15242a386f70dea3eac35048e792c22c84096855b165e198c2af86fb0df21bdc17082d7139a256c4e3412d92c22c843348b0d0df61be437b85410a6e2ba41c78377121a15745978663139a239c4e3859b0ad2245c179812d0c1e257a486c669161a2ba41bb85410a6e0e3c4b08b210df61be437b8aa50ac23bb417a840116be18d40f381250246166c2b589c691b7236c48649618aae2ba437d86f90b1e0c8c3348ed51619256e2cd8193122d25462b4812092830ed472749358dea1bec55d493183062ab2493c0070df61bdc4a88946921f038c04a49018a921bd437c8de30cb123c60288599000d23ae02880070bb2291246fc1a1164a169c2aa86af166d235637c86f51415131605b86f50a6e14bc16b82cf0cfe12ac12e84c504de264c4a489e48f7f1a0445846a7803a0e241b546698a963ac2197c59d121d0bfe0118ab482ff16a42a085370a5e0d2c1e1817f05fe0e8c3dd832b1c16157c52f832e86573b0454b42ff8b520d2c0bf85410a5e0f0c2ec85630c0e1bec37c86f705c20b5c4ec89d70c12182c4e8896105fe238471d812b0332064c2b081f10602167c4db40c98d4e05fc19580c90cd20e6c1a886d38df61bd41be86d3147a164448085ce8cd31bec37a85d30b9a06642c886690f921b4e1e88f850d6919a65488a3d14ba0d4a0bfc17f0192150429b852f07861a9c1ca839d873a0cbc1be8a30873b0b8416b8195073a0e8c3338750873b0b8416b81950df21bdc3758a3710e628641a881870f820e741d089190cd2245a353cecd065519a635786b70cc619a478186d28ccf1bec37b8666865f1bec37b8a0915fa27244db86af0f763b9472f417f819205fc3df8541019205fc57f86fb0dee14bc1b8837d14720cbc1e18b2f0ccf17641d189d90b3e199c71d432f8dee1bd42d4801900da010c0be89c302f20cbc3538b388f7f2bfc37d86f506a20e6c1d18b2f12da17342c88b38865703240bf802d0ac61bec37c85410a7a14dc1c783490f7e11041958aeb06ee266c3e0899d0bb218fc5978b371dae38e2195c5410a6e0e3c29e856306920cac46f88058dee1bd4401849102f2093c40486a504f91efe01685410a6e0e3c29e8563069205fc06487bf100a0cac1bb8add11aa237e37d86f711bd2356401834d062d0cae37d86f90dee0b8416b899b133e267446d860b0ace2434195895a900b0bb429e85410ac60d2417082d715d60ddc46a47bf8a7a15042b1834905c20b5c4028aeb06ee1efc46ac8db121a36cc0ca48058a7a15042b18349100a2be47aa8adc900b0c5c4028ed515c9201637c86f707e20fb41a6899f0c1226720bfc02d0ac61bec37b85410a7a14dc0bf88d5100a0e3c1a488db11bf16742cf89ae91b71bec37b899b0b36267a46ac6f90dee17e4318840111aa38d41148ea115f2001456248d582fe17e437c86f70c6210040c18dc1152e2ab454f8867888e0fb23e1c59d13c905fe2fc80c902fe0bb440285530a8214bc0bb819910ce0f0c3e18fff15d1219e37d86f50b220f442e9827d1dad05fe37c86f70c621004064802d0df61bd443383d102ee05e41978199049e12442e986a507362c0c1a8831704fa05fc4fa48678df21bdc3188401019200b42a0852f07861f0c58c8179049e219c574887186ee0bca433c6f90dee18c420086f505ce154c2cb887107dd1f0e0bb866785c20b5c0cc85771b960652195c03d11bd032657b80c907360cac58686fb0dea174c00281ad15850cae0168a41029600144788ac281932bdc01685630df61be437b86f50a8214f4297832b07862c342ec80511342275c3e189d906920fd4064854d0cca2c4432c8441062d19260cc819f0c91199631f83168193154c3f480c887eb2c3458985970d8e1abc2a98b110be62c3a195caf7000a2b0c194c1ad1e2d00b637d86f502be00b419485910b9e17340cc839b1d5e23cc47b432982be00d42a0852f07860ca401685630a6e0cac3328a8907e90cae33381990df61be437b85d9140a3b942cf8176865315040af852f078600b419185630a6e2b6c5868ae9060e0e54194815516610ca637c86f505c20b3c2fd865b1b9601b40d88141002500b60af8035005a0c8c2b186fb0df21bdc2a0853d0a6e14bc50e85b716060b9c1958329060e0e5443384c1142a119459e89f513da27cc4c089eb0bb2134427a8fa490cf1814433415f864600b446a832311d61bec37a85910b9e0c7c2208db5073606640af88f311b62c1a475c8eb124e0c8c18e839b1e26401457448eb806a0c8c2ec8f1d027238ec2b78199029605140cf88eb15a9249e1918035161a3c742ec8e3b0ade06640cf814b0c930514561415f8b6600d419189270272055458641398bb23c7418f8e3b0ade11040cc814b0c92051409c8ac31e26057a493c5b30612249c2ec8b30924f0ba43008309006a0c8c2b78553029616445988f1d1c7606640cf8aa69203)) (q (ReplayFast.packedGroup 6 0x1be437b86f50dd60cb417e89b9128623a44e6831900ae08dc32c89bf117218fc23684fb02160aa455686710f021e343cc8eb70dae062446f42fd8cd2150429b82fd071d0cb609c8007023a09f42d683810df21bdc19689dd12aa013c009432d8df61be42c78139000e047413e85ad0702152c37b832d134a1f2c49f432d823a09f42ec8a170272001c2ed838106020c343758477066218ec4398b29069e1b3424b876e84fb04e41c08301061a19a42a486fb0df21bdc37a8a0513b223d411b827d0c7a196418c858f135e23fc23b8b0b0ce21e2431d832d11ca2722196c3cd06ee0cb213ec5410cd21bdc37d81390702276437c8a05000e0c040dc853704fa156c2aa838f13923a2c31f89ef0c92368c1bb88ff15cd09f633486fb0dee0b8416b88e5139223bc13e802506fa065c54c818b125d23be37b86f90df6281400386690ac23a2c2c7863f063227ba13ec33904f9239633485410a6e0e541c782fd004a09f62ab88ff126504e618081b90df61be409c827d128a15822b5c87310bd09f613e838111ca0c262cc835084fb09f4472838112dd09f6028855511ca1504334853702720e3c1c08301023a1bec37c830910be09f433486c70d023a2c1a7430980a215542a086690a6e0e3c37d852f061213042b58ae716520ddc34089c08ad714dc334852f061213042a486f50df219640288541071e1bec477868104fb2bbc13e856a91df1bec4e9831911dd239647286498aaa04743348b0b0702192471d48e58cd206e454c813915be1bec37c88e482730c04334811d0aae156c4808b0b161e1abc58989611622198c19c813892c31bd437b85470a921a8424886690df21964184844107e22c1a480c96100a2156c1c08301023a25c4480896f167124063638681166e0c244808b1a92e30e044b086af12de06e418087ed0b4a38643e4496f8dea1bdc2a48547171d258e37a86f70a8e1524351824f0d42124453549618ab6155c1c08669023a15242a386f70dea17642cc8b0b16461abc59486a109220d3a1c0c38107363e2c18049339d9a28d21c0c11d0cd21bec37b85410a6e0e3c1c087c1126616ac4e443818702257e2a582e105ba0b5c167895b86ee0df46d98a2c926704742a086690a6e0e3c49981b907360c0417082dd05ae0b3c18e832312b60bd470e495b8a8219a429b838f0df60b8416b819312af060c48a4945867a163a3bdce250ed90e0608e839b060206e433486fb0dee284c54c877b000e16ac27f88f5063a0c8c19c8adf07020cf458546d18cd2251456f43818df61bdc2a086690a6e0e3c4e4837f07021be450282370ac6053c2b089450c0e1bdc37c86fb140a001c37589e30c6a11cc0f387030a4e1e2c33786d1024a062475b477b87360c047c5811d0cd2150429b838f0ef624ce2d589c48ef719a40dc8a9915be1bec37c877b11cb2c3c2b0858f06460bd42cf81250c1e0bda3bdc66915be150429b838f07361bec37c855516161dec2cf856b91ca271c2b582f48ef719a456f81b915320c0437c86f7024a079c31a84011e020bda180c1b90cd204742a485470dee1bd418086a3049e1dec3dd88e1030605d2470ca9907462a5a3bdc1b905ae0b840c986690a8214bc1e1811d0df61bdc29b877b123e27642ec859d13720e3c2ab87648ef706e416b82e1032619a42a0852f0786047429b877b0b3e1d441c782fd0aae23843b2477b8dea1bdc2a3854906021a8424881b905ae0b840c986690a8214bc1e1811d0df614dc48e85d90b321d441c7855712e90c060dc82d705c2064c33485410a5e0f0c08e82cf06022a640c181f112f6088c0d8432b8df61bdc3bd43018372047418087bb07460caa3bdc0070b5624ba180c1b905ae0b840c986690a8214bc1e1811d0a6e24cc2bb89e10fda167c3578751071e0bf418088e10ef524ce1fc811c921b103417b48e79fde0d520dcc6690ab215742af811d03722c2c2ec88e711f32c2c5878adf0df61be437b85410a7a14dc50288ff0cc60d245888309160e10d420689e291cf19a42af8adf0a8214dc705855d161e156458585d911ce15242a386f70dea167c3578b130d46093c324817491cf1bec37c88e7138e2394304856b05e506e62a086690a6e382c2ac855d0abe04742a485470df61be437b86f503722c8c57383770f820e7c13f8b250d8e2ca435088731392271c47c863f153a26f2439c6f50dee15242a386a1092216ac1a7439f8cd21564756835084ff152437a86f90cb211042af855915ce15741848b1512ae0fb20dcc55d0abe19a437d86f90dee14dc29785d903720ddc575817f073e28143318e8b061209fc5728aef0982129c4fd439f86ee157c2ae8aeb0cd215242a386f70dea167c357827d0d421244401427f8dea1bdc2a385490d42124437c8659061211041f88ae48373176402885410cd214dc70585590aba157c2a486fb0df21bd4375853d11ce271c47282370ad6266c1a48873143624344dd847309aa06e459b866f0cb21e2c6d189b709fe0e7c38141b9846e1b1c36881a104fe06e45c8490d95d6100417948738df61be44e3853d0a6e198c47c8609086a0c241798aec823b19a42a485470df21bdc37a85410a6e2c344b08b21023a2cc432c88730abe15747058ae9165e0ddc47386af166a1a843518a9d049e23e42cd817891f31bec37c89c70c1226ea473c6fb0df2) (ReplayFast.packedGroup 6 0xb8416781b10612002c37d86f90b1200140a58daf152d0c263b283d116510c0608586fb0dea0c046de85910b9e06641cd88f2860306e446b81370a8214bc17082cf078606c449b42fd80161bec37c835c83df002c54241b9837207bc00580c904ff042c1cd835104fb042c1bb837d12662b9a0f7c00b019206e4563827f03de002c064810b1e262b9a0f7c27f03de042c37d86f705c20b5c13e8193123e0c2448e427f8016032437d86f51d5a06b42e9427d80160b8416b8f6b03e33b340ca41ef801603240be8f6b0ec906e60dc810b00161bec37c858706460d1c76a8ab68373002c741410b8016042c0dc80c916161bec37c89cb153216240a58dae8373002c2a0853703722b7c54487d4837306e40f88b0e83730bbc0dc8b0d03de2c2c2ec8051001600b417486f90dee0bdc17a840106fe18c413e85f507e909f637b86f90df628142a08537071e2724005840108e618c42fb85f30bea190458941f185de06e458681ef16161764005802d0c0e0bdc520856d0c12052c47c41ef886e2b7c08589cb1532002c37d86f90b0e0c8c2c4814b0dee048409182f505ee079c2ce859f080218d4502860d161d06e60dc810b0292088c085c10b05c20b3c0d888f7021606e60cc83bf0b66393c58984411cae05ec5248b068257007c754410b9586375c0858ac30256067c586412b8df61bd475e410b9586375c0858b0d0256249c561800b05d206e458585d900a20fd449b88d683733f2c095c10b161a002c37d86f90a8214bc1e1812b12422c2a095c39b1c75042e56186fb0dea174c1df8dd6809f264405c886c801719a4027800b0dea151c37d86f70a92042c3518b130b9e06640bd817704ba061c5338eef1465042e37a8547049e1bec005897f0b9d013e2a386fb0dea002c2e6839b11f6151c37a86fb001617341cd83510216151c37a86fb001617341cd85490b9e06645dd804f0fda05da027c12b0a8e1bec37a800b0b9a0e6c33489ad009e156c0dc404f809e155c37a85470df6002c2e6839b135a04ac33481b98a9628bc1fb404f8dea151c37d800b0b9a0e6c4d6810b025615840278a5503060f42085c55f12be042a0bfc1b9138d013e16b82e10abe064c2a386fb0dea002c2e785cd009e393209cc6fb0dee1d4a095c10b01fa155c37a85470df6002c2e6839b06fa1b4c51a410b8dea151c37d8f4d001503f617082dd05ae0b3c1be8708801704e408581590cd2002c07088d71586258c56540e18a963952005c66901fa0bf408581390252152437a86f90a7a15042be855f0692002c18c86590a96056417082cf036207bc001801f00a61e14070817e801704e4085853d01fa15f42a0855f02b20b8416781b100160d2409585491c9e1d7c0f041ef8272042c07e812905fa3a9209cc0fd05fa0b8416b8193027203f416b82e103260bf4752853d0a8203f4085857d03de0d242ad86690a5e0f0c16b82e103260b740b882fd0a921be437a827d03e2050432d827d0a8214bc1e182d705c2064c37d86f9065a09fc5858b0f16221764331892c84ff0df451a8667146109f62a0852f07862c34590839d165d07be2a58e550cd2042c0a580fd064615f419c827d03de290458541ef81fa19a437a86f70a92151c0f786a10d46093c2488323067229ac13ecb0d1daa2ba20f7c5491d3219a416b80fd05c20ce40c982fd06463a9429b852f098e0b3c16b826f05c2064c35a81ef0f0a05fc13e8aef0f920bd213ec6c71d1620da0bfc9b516250476111809e81fb042c0a5866901fa04740be812915c5047633480fd161a042c2a08537023a157c2ae85591c1604ac56f8b0f161617640bf83831d4a28ca08ec66901fa047454c40fd8cd2150429b80fd0aae15542ac838f04fa0b5c17081930df21bdc5978aa515d20ddc0c1891904fe245a13ec0fd06020ddc2ac82d705c2064c2a086690a6e155c1c7827d0ab21ad4198c01917e90cb63e086fb0dee150429783c30ea21c9c4ab88e0860303f42ac82d705c2064c2a086690a6e155c1c782dd059e38740c1827d05ba0b5c17082cf1c3a060c334880484ff182417c427d8f821bec11bc915031316ac1a840fd81fa15742ad8189154a08dc574418984fa17640c4427d81fa15742ad8aa3046e2b9a0c4c2e105ba03f42ae85410cd214dc2ad838f12e60b5c167818906ee0df47528a2c846f03f437c86f7154218d40f3810b0296048a0c4c6fb122a04e675286b481fb042c33485410a6e04e42af8e0b025603f45908b2315ce0ddc1cf87c102fe09fc2b540fd821604e409585410cd214dc70581290abe03f40c48ae906ee05fc0dc856511b506e637c86f7139a166c48b418981fa042c09c812b0a8219a429b8e0b0abe152c17082dd05ae0b3c2ec895b02ff1bec37c86f71392271c305895c81fb150433485370272382c2af810b165e17640ac80fc827304745528aab154605fc18e839b0a960b8416e82d7059e0d441be8db31c2504760c18f2f021719a437d86f9023a0e0409c800704fa17642d6810b0b1e0fe4585410b84fa047409c80070b5a0e041fc832304fa042c2ce811d027217641c08301037219a42a486f90dee2a6458585570aaa2b7c58786d105ee0494206860d160e277418c83fa8217047413e85d90cd21bec37c810b1616155c2c78f2515bd042e08e8139000e09f42d685d90bba0e0418081b90a92))) (q (q (ReplayFast.packedGroup 6 0x3fc004802d05d61be437b82d7059e1abc4cb8e7704dd03fe004817f16621b243658157006a093c404868304a609742fc81751bb603fc0ee81e70c2503fe598815707ce00d401686f90dee07644b380ff13e625044f840ff94321be437b86eb05c20b3c04e809b0446234440381b1159603fc118895503361caa0bfc0090d8e055c1f384c514fa0bfc0164175845a2cda0abc0350c0a05d401a85ff02ad05d60038009006a05d435785f9163505d6302803482bf1abc5974157920a2c6209cc04f1191042e0c5812481fb02ec42a40ab927624f43408938806b02ac01a802d00160bac2a9802d0b2603f443b817881fb00b4064c2eb1cf102ae01a802d00160bac2a985931cee1d8a01ac02d05d6002c2a98009006a02ac340802d036e0d7c55a802c8157002401a88090b5200b417082cf01fa02ac0d880c906b237cc0be8174815703f4004803510121be437a80ab1d56042a055c02d05d61bec37b89951caa02aa085c009000e1b1c2ec885f139624c40ba40fd8012001c3638199033e3c5c46a8ad4806b235401a40c993c2249a01ac009001600b4175855301921b1c17082d701fa064c49880350aee042c341817482171bdc195891e81fb002406486c7005a0bac37d86f71b822cdc35780fd13f60d9400140fd8b5200b437b82e1059e17642d685ab10be272c0d8894706c2252a064c5a9005a1bd417082d7059e014400381b70b360d641ad89d512561eec0c9894d1b8206c44e588ea806b00b41ac83610271002600586fb0df200d406480091651032601a802d00160b8416e82d7059e0324085832302be2abc07e81570bb22cd42c9893482af15c40ab85a481fb0b8416e82d7059e057c55780350192042c191800b01fa15c40a581f1026103f617082dd05ae0b3c0af8aaf019200d400580fd16720c2c200802d0df61bd42ec8599166a185c2c981e70b9e04cc0ac8ad882bf032401a800b01fa2ce4085830b08020c8c17082d70236060c0c9815f1d92285459e415f8df61bdc0bf89151232159c305811e8217002c18340c9806a00b437d86f506e20e2451e818702ee06840cc8e31166900d601a80fd16721bec37b85410a7a14dc57780c916520d242db810b163e10d420682f3135216644d3410b95de00d458180fd1672150429e856306920c9c01682eb00161bec37b86050aa6164c59a85d90ada26bc30482f681fb17e407e40c98df21bec0058589029607bc55887ed024100d601a827d165100d6064854d006a03f459c866311aa2cf207ec00b0df21bdc6e0863315621fb473d4035805a03242c98b350bb200d2064c02d15662cd42ec82eb0016154c2fc85ff16722cf433180358ada0c8c1da831c805b03f401680c90a8214dc01a838f086e2ca41b8810b0df61bd40af87ed06a206841cd8b3512d205da0afc10b01fa00b406485410a6e00d41c7839506e23b6c0f48350806b032407e802d006a002c43a403581fa00b40af8035061208da0afc0fd02be0c2401680fd064608de17a8aee83d32a041cd8f9f1cae2c7a01ac0fd005a002c37d86f9064600d42c38b2882ff1bec37c817e81fb0c0406482e90216002c001801901fa002c06482e90006007c3018553065e0b8416b8019032a168418081b702161bec1f58e571b5a014c34f81e9144a29dc0c3823687d703241748003003e180c74c832f05c20b5c00c8195060206dc08586fb0a6e14bc26181391b6208dc0c3810b033a28ea1e8c06d007d0e7e20883ee873b140c1548e4887030aa436c415f805a032400586fb0df2161c4ce815f16510dfe42d88b5017225f20f4c6fb0dee0dfc48d86fb0dee07a42cd88b7017221721bfc909106202e4440435d901a220c05e887c865f16cc064432d80da0042180c5410a6e0e54766838e84ff037c73887010e4109f600586fb0df224820dbc8f10f8104e637d86f70272244c4948599124904e60be86fb0dee36ac09c402d8df21bec005802d0b0e0cf406440fd8faa03f2016c1b704fa002c016867f019209fc1968301067225e2196c5410a6e0e54184c0c900161f5213fc27d02161bec37b85410a6e0b8416b838f04fe03f40ca87c10d0224644e483510b5625b443b427f8a8214dc1c781b704fa2024005802d0cfe1bdc0bc827f029615c4197830181920ba416b82cf1ccd09fe0db827d092219fc06482e905ae0b3c733872884fb042c33f80c90a6e14bc13e88e7098109f6085835304fa09fc08542fd86aa0e6c6f18e4e84ff06e4401824f0f8509f613f80c900163ef20dcc1790b3e1a320dbc0c9001606dc1cd8e4f088206e413e82fd06e20c2c200830107d62c52180ce5701910bf60dc827f86a6042a13ec1b90216373c57341b98216129c2568809162a29cc595864b146906de085835106aa26c41be84a7146a192c58a40c98df609f40cc86f5037204dc00580c9036e369c13f85d284fb002c0648301036e2ca40dc81370216150429782e1059e09f41e181b11d5a23b213ec10b001603240db8301165209f44b641b783de0b5c17081930016032408586fb0df2150429b8309065a161c17e8347071e3a9407e86b511fa1f8c3e08915036e16b41ea85e3010e01a2196c30905ae0b840c9800b01921bec37a8765065a0e6c2e98eac865b06e400580c906022ca409b810b065a0f446d3432d92060d42184c301037204dc00580c90216) (ReplayFast.packedGroup 6 0xa943e8883b07aa1704428425b8232044c3ec83d5079622ac2df88a284ab044c08a81170fea02ec3fc4213857a0b04252849b021211ec381878b042502ae33f8531059a0194372863d0a720b5436081190a860b7c08b80ab1c7e1cac12a87eb132220044c7898d047211ec27e87110e3639c406d8e6c84ab0464089810904aa096c09c80b9118e23243ed86b311891cae08c8109022a045c427886d10d61f4c3fb886904aa096c359c6ef047211ec0e08eb709fb1e34109c6af0cdd02ae33f8531059a0194372863d0dce14e416a86c1022604542b180ab04aa096c359821310d602e44634213827218f408c8109022a1bc411c847b0ce21e043c4878d0e721de475b872b02221d2405c850109fa1f4c4308865042606d42e5865710711d262d4811902261f6c31d81b5118a1704447472b8b52046408986db01721f6c31d83cb118a16fc45d46db8b52046408a87d30c760f2c43485bf10c11ace29c82d50cfe1b0408981150b021acc43645818172136c46441398226045408b87fb01721fda088c6f1047211ec3bd8670815716a408c81130212045408b88a90fd626444278801131e1bbc26d823908f619c43c4878b0ef218ec4c685bf130614041e5870280cb14e416a867f0d8204640898109022a150c16f81170e3a1bb409c880311521fac4c8884f1002140c26d80ab0db607040de898d11b238fc2c08583131e25dc23d83d30ede044438080db00c91b6e08a884f0a720b5433f86c11322136c14081131152140c1548117100204643f586ed0212150c16f872b1d6e1e943c686db0c7a1d244c68e3f0ac620144c7857f12ee0f4c23c874c900b14e416a867f0d82264408b880108f61abc339474982123adc3bf8117100204643f5853f05b60f5431d874d0ac611ec33d898e8e57044c45485030552045c40081190fd61bb429f82db021208d41158239046223644b5898f12b204044c683d50e5619ec3b2863d0ca6261436d898908d23c0a395c5630b0a178c4bb877d08f21c0a080c54305be160471f40ab8a720b5433f86c10226045438e81391006213c4c882811152140c15481190fd61bb42a182df0b5217b44c685ad03820f540558117100204643f581131152042416f82cd036204044b5814111b208d403487010e910406115872b020104e608981150d0e1a0c09c48038226045434080fd81fa22ba3f6c2d505be064a3e5ca6506fa288a3e4c4471e411f0e1918e848f833a7c72747bb8f762fa42078cba8f7710342088bde8f0b09840f1447388e61824337477789c603d23b8c6e51e961ba23b2c2470c4e19f23b1c42b085e00b23a9c31f07b2393a3a8c36d07ae0dba3a7c55f084e0c2a394c4010129146628c86e48e4f10347bf470f85d61ddc25e854d07fd0fae0f1823b03c90d8e2ca901486c30d841ab83630ae10cee155813507d63a320dbc3d70c0206dc3008f8906760ff2384c41d1c351bee20783ee8df3164c1b7464385ce190a37bc3370aae162a37ac1b100b11bae08c81150081173636e85cc8da7052c2c646d18232044c02d46cd8232045c00746cb8232044c1da805a8d93044c08b88568d6b1abc2d3469f9cda1c543a3466985021aea333c5f903c1199634d86e68c97090c11d81468c9307fc72240f7803e040c51080cf09c603da320c1e10506079231fc2d905a208ec0ca812e80bb00040e881c500b918ee0e083d50bc518d611c847b015a3ae4034461b88fe1192306c2a5020113ae17382eb09d60e3a2f7c2390cdd177625583ee8bb7121423e831e8b7b06340c7800a8b6f0adc28886570dd116ce01083b506d516862c983bb06d516762af81328aef1afc361852909c21ba4355430f861e0fc22bac6a50d5617d436141c98b9a17540e48e3e8ae3157c77b836d060e121428484dd07b200b22b6c31d1c9e057e283815e8ad70de417a45618d5e185a2a2ca590d75150625383ee8a7b13b407b453782d204c2297c169026514961f185ee898b05641cb4497891619f223bc4e500590e5e098828b0265028e23180a287270e5c29a839288db196c32f84810cf910de28a86e68813092404f43f7864e0bda1fac4bb1f11057e23f815e87d708f41c8c1cb050a002a1b2c41505ed056e0ad858c86bf046408b835e823b044c08b811c86bf0564007435b8c0a0fea19dc47d065f143c016432b8dba1962184c4bb06d90c0630181e085e700640368ea500820a4407942e5804216541b642e18ca6404216ec4810cf50b5e29085230a4a1a0c14e8b90859f117c2fe83fa84fb092c3a742338466182c33742658a220adc32b86e484a715f42a942378b7a17b2116ce3f0bda07c6360859103df15d436140ed81da02320f4c48f0cf9076630d828f0aa6164436041b789be13941fe4007800e10220cdc0070675064600388ce82ff001c7ed4175800e09920afc0070e1d055e003839081ff001c0c84051800e1dc201ac0071c8d00b600385448017001c1724009888e0c5a003c02d000e1654175800b1bd9001e01680350a9a24d401a85f9001203fc003815f00a2002c37d86f902ae166c4758589029605dc0cf8ad113960484555415781fe001c357800881ff00d42ff8157001200d42a6802d00161bec37c817f166203fc2fc81751bb6198c24884ab164229dc2c3802306460dbc1cd86651c662bf207fc17f006a03fc2fc8b2e81ff)) (q (ReplayFast.packedGroup 6 0x4640898109022a04e405580b904ea1ed43ed82370a36148c290847508de11e423d88c1118622cc463827306fe1c741d485c11d6e06f40e0887b0d3e23122e0c53f022608d4118887b112a189c13e43a98a7e0b6c08987a50f2e1b5c31e86790c0e187c36a437f8a7e14c416d82cd0c9e19ec3b8867884e7044c3da8115052e0a7444d82570e3908de08980ab017204643ed87b504ea04e403282db0212045416a823710f606f411a82730e3a170446286f307aa0dfc14b889b04ae231c2b383a91d76019c03d807d0e162254712872f0ce6105c303811b04150ea611a81bd0226045416a82df004a009c06d835d1cda065c38b811b0e62105a1bfc235037a0b141bf806b0751170608c81130a860b7c2c0c5ed09f716fc15ec4ff00bd09ce09c82350232044c05c87db037a09d4084854305be1bb414e837f1d6e0b1406d87a500d6019c28e83d50db223142d485ec846f044c05580b902321f6c3da813900ca042408a82d50a7209cc11b82bd045608e4118889b118e225408088c507aa095c38e85c10c7a194c46184fb0dae1e8c38185810ca3188436145c18226045405c87b504ae1c7408c87db07aa09d429f82db02121c3433d90110b02232435285630c0e2cec35d87930f2a1de438186cf0c75095e29f853105b60b34328867b0ee2404211bc257046d13fe2a182df0b8217b211bc0ab017209cc08c81130fb60194084811505aa150c29c82df0d6206d40e0888f118a08dc2f6869f0b52170c2e088b311761c742ba83d309fe1b0436c85811e051ac605580b904e6046408987db04ea04e4032853f02123adc3a382c50f2e1c5403584d511661adc44a86b1118e09f430386210b021b5635d88c88d6302ac05c81130d6e225409c81190fb6042413982750e8e1c54162806b09aa22cc34f88c51d6e1e5c16a85390d621b0c31686b311811ade08480ab017209cc13a87470e2a3f9409c46b380fe39b2358c0ab04ea02e40328113022a0b5416f858111921aec305859b112a00f41ae469f8a860b7c2c18e3e89ab0f4c239ce6d0753036c033427382261bcc37888c50202231a055c1390232044c084811505aa14e408b88210fa60a6c055886d0d8609cc310861f1082024443182710462020423a8a0d06fe20b4080886903821a7a1bfc1bd0d3d09ce29c82d5022a02ac43686c10d8617d4089882105361eb409c854305be21ac11c847b04e638fc434837f0d260ea413888410c56154a1d4c11502321f4c1ea81c104721bc408482c500d6045408c80690fa50dfe08a81190fa60b7c2a180ab10da04e4435823908f609cc71f886903821bc429c82d50d86181c089882105360194084871d0a06094475b87a50f1a1b642ec867284e7045443586f10a720b5436086c30c0e044c410829b02321f4c3d681090a860b7c2b18f4b0aaa19cc2f6878d10d2070475b827304e220cc420803d0b1106ee29882cd0d2623743b840ab82260454410829b02321f4c09c85430d5a09dc055886b047211ec23986a506fe158c1d481bb036a0704419883d10d2170471343a98d5a1a9423d82390dde045408988210a6204241668eb70e861e343b0877f0e6a19c431e86e90b521b6c6ff88690b7e1704430883d0a020ea400281a286ff1ab411c847b08e61a94377811502321f4c29881090a860b7c1668e3f10d207041ea8eb7058a1e340358eb306fe19c46ff863d0b521ba21bfc6ad0d4a045416f85431c7e21a42b288590f2e1e3408c87d308f608e408980650b320dfc26a86bb0c12182c7388dd31cd9135623d853f0a6204542a18539059a1adc26a85ef10c618f417d86e9071e0e641a4801d07661be2239c6ef022a04643e981131042019429881090a860b7c16684730dca1c7428186b10ac638fc43481c10bb22a2a358c113022a208428186ef02321f4c08486b110d207041ea8eb70e9a1e3435b86728d63044c08a88210a061bbc08c87d30212150c16f85ed0b521b643cf87a30f4a389475b8673036a1adc41e87030b860f2c43044738dde045408c87d300ca044c08485430c7a11cc2b186710f021e343cc8eb7037606d40e08833107a21a471385c10b521b5438e44738c7a0194377811502321f4c29f81130212150c29c82df1c7e2c9c43485d9038215942cc8eb710b20dfc3d2878d0daa19bc239871d0c0e218c17d8435094b17fc0f286570cd902ae13b86ef0d5a044c08a8821053604643e9813900ca14fc16d81090a860b7c05586a50e3a126c71f867b0cfa2c9c434863d0c0e17640e086d50f3a1e943c78eb70d7608c426a88410c4e218a24dc119022e11242c2800e8893046408b801084b704042bf801681571ab429f853105b60b3405586e90dca19e42c885f50d5102ae089811704b501962988113059a045c33f80650dca02ac12dc6510c9e0292109c76d0ece1122055c0650a720b5433f86c1022604540558213017e02f43428826842719fc29882cd0dca18f43738119022a13f4109849b04b602ec3e883d5079621442df88488937095423d82390a720b5433f86c101fa1bbc252849b0232042408a854305be044438185630f1638fc33786b10e9a0b0405d87d103822142160c11902261f640e088aa842714e416a867f0d8203f412a8531059a1b9c372863d0582084a27ec113022a22b405d885281fb044c08a80fc8583046408a825b0176) (ReplayFast.packedGroup 6 0xc645b0859502a3237436186a88157158c01e82c1022622ac027825500fe13f423d8239022a205426981190fb21ebc03285a903de18ec07e877d050201ac0f886090c1616642cd88a511262284055835c8177150c16f85bf0bd901fe0cb8113007a1ebc02781150176054403f84f109ea229c1bf871c832f044c01e87af00ca045416a85430a720b7c37986ed0dde287c455871d115e38fc0dd86c282a3044c01e8115102a1ebc02782550a7e0b6c23a846f08f22294453889f06fe1c7405282c102a6054433d867d0eca194c30f8893113203f413d807d04620a8c3c34151814a0b0408988ab017604643ec82df059a158c2c28879046a019c385806b0e5e1df40a885e3026e16a42d681b11119054e08981190fb2045440a85430a720094014872d114102962a182df014902ee08981190fb2150c16f83d507a622ac44f80a58afe38fa03fc04f0226045401e881509a604643ec82550212150c16f87030ed6149c3ca87331c021c4438d807f115638fc080857f10f2227c0de823509a901fe0278113022a00f440a84d302321f6412a80650a7e0b6c16a85430a72175c0e080a50c0e1b0c33e80fd0ac616642cd88a106ba01fc45280ab112608c476384d5004a1cb444f40ab822604643ec80ab015f009403340ab85aa150c29c82df032e0e642ac812705f6162a03fc113022a205416a82df00fe183c3ba8893004a065c08d812710f208d40a940a58226045440a82d50a7219a445786c30c3e1884452889304621aca01ec04f04aa04640898109022a0b5429c8117017613dc3e8803d0e3a1bb4052885107aa02ac36086c30aea181c2ca80af09fa187c310884b107e0244266847501021dac523877309521062057c53905aa02ac360803d0aea16542a386c30c0e046408a804f01761f44052885107aa044c38e86ed09ee09542a1823908f6096c13c8565108a02bc08a804f0176029442884f7022600f438e86ed02321f441ea825508f6019408487030f462524139427982122c2433984990ef5096e3308119022a1f4442883d50212150c29c85630b0e19cc3c58703015f133c26688471b8e212a055c0af0232045402780bb0fa2029442883d50382044c01e871d0dda02ac27b825500ca042407e86a509a22ccc2ec8b27093613f411c847b0e9a1c0c35c878b0ce502be08c8115009e02ec3e880a510a20f540e08113007a1c7437680ab09ee0954032853f05b6042416a85390b521b643d087a30ef2178c2b181390d8203f4268870308f613f4057867c82730b5429c85910ae902be303879d0f1e1e8c084811509a21aec381827b08ea20fc313884a814b044c08a803d0e3a1bb40558119009e02ec3d584f704aa01942a182df022e17b471f85a90ac607bc36c80fd0f3e1e8c3d284d11c4a029412d84fc814b046408a87d1021208e423d86730e061ae41e58eb7109206d42e1883a807b046408a804f0176044c2a182df007a1604428403d822a013c05d87ab0226045c01e80af014a13f2057c119022a02ec3e8883b07aa1bcc27b8255021211ec057874b1d4e1832057c11505aa14e4268885502721b0201ec0ab009e02ec2988115059a02bc37486e70c7a09e427e803d09a2215409cc693027100f6027825508f608e408c811501761f441ea81c10de602ac27b810905aa14e416f81110e9a1c0c2b3878b105619bc30386c301fa20bc13d803d107d09e608a80bb0f56044c08b80a584ae0dfc05240af8232045405d87d107aa1bcc3d584f704aa04242e38139015e13f41bf884d08de0b8a057c47b015d04e608a87ab05aa14e426884cd10aa212c05cc6190d8502be08c81150fa20f540e086f30212149c38880688157046408a804f01761f443d5825502260afc15482a505421c7441d884309fe095c42884fd07aa18d2027c113022a02ac4548139131a013c15482a50e3a13fc49c404f822a02ac427811311521ef42a182df027226342f68e3f03de013c14084db0b52045c40080af131e11ec11c80b902321fac032810904f21c7428186d90f461e943818eb7079606d44c185c3127109e62a182df0bda04643f581131152042427f85bf1272260c0da850107961d32139c503070107c63c1867283df0b5429c81f0827302ac057898f02321fac0e083d5022e200408c86350fd502be05c80ab0f7a045c4008115109e04643f581131152019429f82db02120b5429c8279015e08d4115823111b225ac4ac810104ae263438e83d50a0604e4361867904fa013c31e897709b611e41ce4139822e200408a884f022622a408486070c4e18844c2804f09ae11d42a240b981561ef408988a900ca045416a85430a720b7c37986ed0dde287c4c6871d009e1a4c0f78e3e815f02ac1d482790172045c4008115109e04643f581131152019429f82db02120b5429c82df058a38f43a3806b1d6608dc3c7872f12ee09cc46c80af130a04e4361867d009e158c2bf8153131a046c1ea859b00ce242c012819684e702ac1d482790172019413943a98f7a044c454811505520a8438e825712d509e608a80ab109e044c45482d50a7209e414089590ca2013a139c1171002045442781190fd6044c454853f02120b1471e8eb30f1e08dc4bb827d0272261423a86b2846f3acc035847909a904e6303861f009e136c35d40b982321fac0de81c111b204044c640ab80ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c29c82d50d821644361811502261ea408b87f301561864408881d0122020451f406582260454410881501a600ac356868514fe013e2c8803d8c061aa2015c53f05b604640898109022a0b5429c811700ca013c01e80bf017a1fcc3e6807f10461bcc0e083d5014a00ac2d480670e3a04e414e86c10db2209c3ce87a10f32134413b878f0ef21d2c35d85e308f6181c2b1867d1049019e01585a9014a0454027803d017e046408980bd0f9a01fc41183d50de61ea408482d50a7201ac033863b0efa1c0c26884cd104e207436086c30d261862033c04f007a02fc05e806b0056029408a811902261f3403f882307aa070437981170fe6019429f82db02120b5429c82df0ac6019c31e86dd0d82209c26882770b361dac3b6870306ba1e3c71286bb0c0e19f441282390ace08cc162880b10220a5c0938813044a05c2033c56300d6045408c81130f9a0f540e086f3022e1fcc29f82db0cf6209411c8565102e045408c81130f9a045c3f981090a8614e405687170e2a1c043b68067099e133401288190e5a2072015c0a5022a013c01e80bf0232044c05e87cd00fe208c1ea81c10de61ea408b87f300ca14fc16d82d50a8614e401586c3104e134413b80af0e3a1a9414e8b330b3216ac2ec881910362c9c05c847508de11e423d881d103e205c41282fb0cf215e4326838f06b2154a05cc113022e04543f9853f02121d2c3a68799045608e436b8813104a18f480840af822a013c01e80bf022602f429c82d50d86209c26880a502321f3403f882307aa070437985310212150c16686e90dce01ac2fd86a90ede16543808599103202bc1ca406b822a044c3d481170fe611bc23d881f06fe2092015c0a5022a013c01e80bf0232044c05e87cd00fe208c1ea81c10de61ea408b87f300ca0424303802b104e134413b86bb0f2a1c0c23a846f08f6207440f88250c4e0dfc408871d04620b5a015c0a5022a013c01e80bf0232044c05e87cd00fe208c1ea81c10de61ea408b87f302120b5429c86c10bea00ac310862d0c56209440e8553047211ec26686930e061c7414e8251058900ae29c82d50d82029408a804f007a02fc08c8113017a1f3403f882303821bcc08b87f30212150c16f881104e208c405c871d0aea0a742ca82c500d639c40128395032a2064015835c8173045408988110a720b5436085f502321f341ea87a9022e1fcc2988109059a1ba4349863d0aa6186430e881d0122209426680810222176452640a5809e00f405f8115022602f43d4853105aa14e416684f109ea128c25084f3103e1c7440d80a50dd21b9c32b865503e216542a986a90d8618ac0ef40a5822a013c01e80bd017e044c3d482d50a72029413b8271104e204436180ab8c560762052c03d009e02fc05e8113022a13d438e84f31036172c40782990b8a16a408b87f30f5213c440f837f104a08e408c87cd00fe208c1ea81c100ca04246ff8565102e0c6405c8265160205240028ad680ff013c01e80bd017e044c08a854305be17b403f84f509e61c742df881a80ff013c01e80bf017a02ac03f8113022a1ea42a182df0bda38fc0f7882704ee134437785630232045c03281090e06149c3b687950e661c6c3aa86bb014a205c19982ef0176209408080168177181c0898117022a1fcc29f85390472182473689071039029630380ab022604543d4854305be17b471f81ef104e158c08c87cd022e1fcc16d82d5014a1a7c412880b0472182c0de8417102239b408d807b041502ae0898117022a1fcc23c847b102e0294412407f807a044c02780bf017a04543d4854305be17b471f81ef104e09dc37785a902321f3408b87f300ca042428e83cb07a6206c40b80bb0b86029438e880f104a0a740da8239151500f602780650232044c084811505aa150c29c82df04aa00f43d788150fb2065c03f84fd047202ac28e83d5079622ac45185ed0176170c11685a90e3a223407e82a7036a0a0454540ab809e095403f84fd08f608e40cb8113022a00f440a84d302321f6403281090a860b7c055871d09ea1c0c29387a302a617b42d486d9057e08d20a9c04f04aa01fc27e847b0212044c08a803d102a134c0cb80ab0e3a13d412d40ab809e095403f84fd08f608e40cb8113022a00f440a84d302321f64084854305be02ac29381530bda08da0a9c197009e095403f84fd08f6044c08a803d102a134c08480ab0a4e1c6c38887030f1608e408c87d90f5e150c16f82731c7e13fc2b181ef111a19cc07e81b50c12135403388a502a6227a139c113007a065c027825500fe13f423d8115102a134c08480ab04b7149c11c81190fb208de16082358e361c4423940ab809e01fc27e8113022a00f440a84d30f5e0954032853105aa14e416f82cd09e2128c25084f3114e228c05d88ab015608d42e2823701721b043728b2701fa166c32a856706ba154c43c8129032502e636e80b8846f044c18c83b3113e159458440b98a7e14c416a853908ca180435480b907f908d623d8113022a20543d7853105aa14e416686e90dce18f432a81f10b2a1aa42a986c30c56181c31488930bde229403e8e6a83e314c42a183c308b62c12055c03d0226013c27988a301760b0427888a704aa01fc27e847b047204643ec8115102a1ebc29882d50a8614e4166856301561ba4373863d0caa19c43c58237113e) (ReplayFast.packedGroup 6 0x44c08a80d3005600a416f82d5032a288c0c381190fc21f94032867f0f9e09d4269802709ee0a6c1a584af0ed21d0412f406582320b5429c86c114fe1a143f340298056044c08a80d300ca019c532802106e20b5429c82cd06da0da42ca85930d8229fc21b86eb0232045416a82df1446065401481870dfa20cc340883480cf0dc408c811506961f2c00c804080cb044c08a80d300560464027817d030e288c02ac019007d013e0158113022a034c2a18539009e0154532807f072901560bb80210232044c035404f8056044c08a80d305aa0b7c0238195122624240278a6505ca0b5429c86c114fe1a1448c404f86a201940bb404780321baa01ec5550cea161a01dc4a706a5009e0158113022a034c01d805500ce009c01e804705d6013c349853905aa1b0c08c811503de01f40be81871446007401f407d8a7e1b7416d867b05d637e4538811902260b5416f81930fae221c2b2887f015a288c01487e905ea296a027c53905aa1b0c53a85d9037629c2023c113022a034c015805500ce009c01e8a65008e16a436e815514f5011e34886930a720b5436185d70a62046408a8543059a29d437485d914e2155433a858700fa013c0be8183030e294c5118df909d6011a03eca6506ee3ecc52d404f8a86029400c86d11cba0cdc5b0403d807600f413a802700ce0154089811501a600ac29882cd009e1ba42fd86a90b2a299403e80910b32029403fc01900fd029608982d50a8614e416f8395032a2202048c11902260b5416f88c90fba22242698091032901f613a81190226166c0c388c90fba134c13f404f809e019a01ec06700fa164401e80a500ce01f42c880270dba044c08c87d90f5e015401d802b022a034c29f82db05aa14e436181ef14e219ec4568565113e02b4511802901562282056c53f023204542a1801d037e0dbc1d983488157150c29c80250fd20e62052c06700fa044c08a80d300560b5429c8a65014a1b0c05680ab114102b62c883770fd2296a055c5910a8614e43f4838e814b00ac089811501a62994033807d0b22009c36e805502321f641ea803b1152134c08b87f9141e14fc16d810905aa150c29c82df059a22bc35482810b3218042fa88a106ea19e41ca849d115a009423d8e2280fb00ec08988a909a604643ec87af004e019c02a811501a600ac29885430a720b3453a86e90bb229c403e85950d2622bc140859911420e54048c02504fd01f62fd82d50a720542013c06700aa00ac089811501a60b5429c81390aea1a9453a8595004e22c42d680a51119009e089811501a600ac02a806702720b5429c85750b2a00ec08c82df04ea0244269807d0fbe09fc0128027032a222a03eca6500fa29d2052ca7514ca029436880190f960622052c2df059a06c453a85d914e214e416a86c30a9a151c2eb85310a860f0c05283370dee161c0a0862103bd02965328a5b06ee0622048ca7514ca044c465807d8b5a16ac1fc40678056044c08a80d30a620b3453f806700fa1b9c04886850d06232a048c7bf115101f6089811501a600ac53f80670d5e29e402a859b0a620b5416f82cd0122029445487af10fa2234340807d11610296298811305aa0b7c16686850d061ed4441888f119601f637285c700f90246089811501a600ac53f80670d5e29e402a859b0a620b5416f82cd014a1a1434187b51106232c03286e5012222ea052c113022a034c0158a7f00ce1abc53c80550b3614c416a82df059a22a43d7887d0d02019445888a30dca02462e2807d8be6154c2ae819280cf044c08a80d3005629fc29c82d50d82015401d8a0f119222bc269868704ea234c0338259022604643ee81c102120b1439180df004e00a42d34067822e044c3ff87b9045608e444e825711a101960cc811902260e6c02f40558056044c08a80d302320b542a1853905be01543608a7f00ca17b403388c9115e1a1c27d88d280cf0b7c2a181130a720b5402a86c1005604540698a7f00ca38fc2f68531059a1abc53c807d11521ebc3408067116101f62988113059a1a1434187b51196019e37285bb11b9019645588c50d0a233202ac05500ce00ec0158113022a034c16a8539022e02442c88065014a1ff43db88cd00fa1b0a052c1130a860b7c71f85bf0f6207bc45f409180aa019c0158113022a034c1088a7480ab019c0158113022a034c08c82d50a8614e416f81390aea17b42ca88ab117a0154448805902e600640ca888480ab299408c811500aa0d441b880410f95019e01d802b0226045406982d50a8614e416f839b014a024409c85750bda165403388c481230e6c08c8113057a0e6c08c8113119a1a4c02f853905aa044c46686c30f6e045c3fe86c5022a06642da8a7500fb02ac30c8897012201f451f40a5873600ac089811501a614c42a1853905be0b3435686a500ca17b437488c50bf61aa42ca806794ca0d3445b839500321b42032c6ad009d00ee0158113022a034c08c854305be205441087a90076208c2f68e3f03de209c3428a7f09f61a9201dc113022a208440a80d3005614c42a18539059a019403388270d0a16642cd8a7f1032203435286e90bf61aa42ca8a65072a00ec03fc35107361b42035c19900b1019e089811501a600ac0328a750bb229c43d482d50a721b0436181bb105215d42d685ab0b2a0fe45324065822a044c01580d300ca)) (q (ReplayFast.packedGroup 6 0x60438944318042016c21880588b6b14fc16d854305be0d242af85b48b87155c36945c182962cb216ac113022e0b522ddc37d030e1ad22bac5310226045429c85bf098204a600f80d0824f1fb41af81290fda170408b8119001e049c29f85310226045c050805508c90b56113809e83232b040aa8ad28253044c08b809f0b7604a40c885c31ef9064629882d50a720b7c2c881950aea06422e1c11905be0b340d885310a8617041e1875e825318143f685bb0002154c09486cc8b77170429f85310232044c08b85c300b21b442e4809f0142089c23282ed0c0a16ea2e3caf3000a2b022e1c5310a8617041e186d08b83046408982d505be0b340ca8019077e1bd22dfc53105aa14e416685be877f046408983bf00b516fe13784c7004d16ee3f682d505be154c0ca855f1cb916d60b886cc847317ec11c4431877606c20c8c0270a7e14c408982d50a860b340c8826e885b10b4218802c895f156425745b38bfe07822d6c2b104dd16ae2fc85f08873139421c459f8aae16322cdc58102920ae40054599844a16022c3c6bf0d8612cc27382568b03051c0e281488aff1ba438f851102211206241848907f509e62408278845b17fc116457788fe36822bac01b003a131a131c2631d1d11ce2ba8c6b08e635922bac5711af212b463645718952129c63b45358a6a03ba063c0c7000515b63d98002831317e410081888607072c181456789de0a5436145658162023210bc21703ea07822a2c55103c2078c11e80348a6b023404984e901e914ce2fc81e28a53155c19f858a8a47148c29484a90956352a294cd55095a350a291cc6918be129c62e45218a42311c61e84a71875148670f84ad0956333a20cc1d302610d861b08d25189e12b4688436186c212ac2538c4c86c3106462c42578c0a0ff2108c21104ad0d5e1ab836108863bda1abc4df06ae131a28ec6af0c25146e113865e8a33117c281c227014d1406123865a89ff13f467b8cfd08222fb227ec4fd1b922fca27ec415081e3482138c215048a027a117c271045d13ee30281e089ef17fc0f244f589de03d2117c22f0e8506260c481e289d717dc1fe425788fa095a11cc5910471057e71b830b02be0ff223bce37060e11f423b44db8406243a26ac16d0c91134e1048e8c81fb165407e447b8aaa11ea268c5fd0459132e1748db289930de45d144c587c6389a257c16d0265128e1758eb08173008405c44a1888e3c62178c3a307da3a141788350893b111c785449b880218e2087c10d021e021224cc3ef094e330223dc5f30cea18c223cc4ab095235ba23ac3a3149d11ce2558d6e88df1444371443f8802374a21ec37906a510ee2538ef51d2110de2538de6883312a468d44178a221b9a204c1831bbd0f2e25583bd84ba273a1d9c6ad0c7105661af815884ef17cc13b43af881e1f021d4c3b5063a393c191844107e21244554836884ef19d431b4159898a3d5c0ac8f6b028e04cc0e182b304ed0e760aa8c26871f0ac437442dd8c7218c412382dc832f164c0cb43818a92118c32e437f881a07a21bac4151ba50dbe1de83af00590db61bc82f885270a4c351436b87ce06720dbc06d008106b619083bf035a3d9c79389230ebd02e605c85b3076a06da1aec2410cf901861cd806086b30d742ac835886bb30fc2aa8c4286b31574647431186220bd21a7c40d09250d0e0028ca28677001462643338aba156c61b432f800a3292195c32b19be157c6a8432b8aba156c65a43198dba1aaa187c14d0a3d0c2623f801485f7061c6dc429783020e0c14b42e587060be2171c40f05c33a241f642d7839e38fa162c38311c50b062088dd2857f10341fb41b984ba06e20dfc415037d0af60028ca88577001464f42a983061c4a153c2291ef10a963578e408547079c0914297852e0bd2150c229028d0a76294853507850a6e20a82f8852f25442d242818aee405a13fc411092500fe01f804309da03ca13ec45d1f9909ee145819284f3091c33e42778c96002a13ac0d9018109ce2548e03062a0d52132c2271cc10956155825484bf0ddc75f425b86ee1d5a12bc36f0ea20cba10cc2190812051a12ac2ad02910946294852b087d08e636e86a084670fec11983fe846f058c0a34235822e0454046423389ba10fa118c4e10d7908b611281e0845709746d441bf83da06fa108c4dd09ca0db20f8c44f07f507a674f81e8836f15b41b740fd897603f40db836e83df0c8c17b41e995060bda0efc33d129d076621e8533087506fe17c86170b3e04920dec4a706ee0d3c18782f48377129c6e7419787660c74727836b02be0dba0c8c01b032106262ae833a82e715c41b5406b87ae01aa0adc5f71f89054e11e863e82a31644707414189b619a209cc55b086638da088c60507fd04262c885cc82030d0c38440fd8b2a0c22069c55902b502fe2fd8e06817b17ec19540bb8c0a1782023c2b1008d02e601086ca815f0aec28c40ad849a07a2055c48105c1029630281e48123157c183407f8c0a078a03ec64b03c101ae29a853b07b20c1c182855b0871019e265852909910196114814880ab17fc11381e0809f17e431b40478d3a142c373402b8bfa117c1ff402987761be2013c115004e0464014817d00a900a6027802706e2011a013c0290056044c08a80d302320b542a1853905be288c0ca8187004e0e543e587e2804f) (ReplayFast.packedGroup 6 0x162319c4b1005900f61bb8eed05ea1004191803c858718cc31c84870585192612a81e48c7f17942c441c78386071c01f45b383c614f42d94625884e386a28dc62504f1084e234821284a70ce412945098bfe146a062c4330189092e284824a8513155c144457787b215da13bc55504ed18b62fe845a8aeb12142ba45d5864e021a2dec38300610f6e1ed85d489eb1b742364483800a3052228c50f005a11441e1409f8906027a279c19f1809133e02d83c109e913360c38dde874f13cc1d343d3857206c20dac3d30369084e26682128893060c22443a7874e133c3ae458582ae3e2227ac3b1005913460028cfa871f14441c74007855a001a252c00518b511ee0028c6c807b11ec773803c8433109c302815e808f089c08c845f008e08621abc4d1044a161210cc6050cbd069636e85ac81cb0ba411385ff023216f42a940cf8446007c0818219019e0d5c133800b09ea06940e88058819f039413080ce83ef07dc0fe800a840b12fc1028ee104da39843168d390d4a0adc2c884a50afd10a61018429012518ee2ca84bb06cd065e01081968c6f0df40d04635801606440b2812e86230de4188835080bf0c8c02f45b98d0e16e2318c0b100210d7e2ad835e8c5700cc17c80d90e5118a63768e4a83a7074c0b8448f812e0162126c48f049a19ea30ec18316d5186630282230c3114b60f68f7e8a5700b4295852d02ae180430e4623870a00b2310c32706c9187e1d281ff0a7a0c0230ec45907fd13ae21284ea8c3307842c2c2550149105e32e865b0562105a12ac28304aa16042c2461383f6098a306c0e3011903f601080fc8c13108401645f58abe07fc29e81e08b0b192c00543df8c0216120cdce37007a0f7c0cd45f18a92197431281e08bdf180414842358ab63fd210bc54907f505ce74b80b1042e08d4277861b1c6d007600e817284a73eb4129831c89d3080c02a443589d210d22f6c2030ccd179e1cb81948bc707fc71645cd83fe01522e5c507098d171e15582b5019d171622082f08b7f002c0c881670261166630082ed1c09144e0f980068503151c140416382c6144a116c019020608b400581471e7508b600c81a900de016210bc5ff042e08b4112859903ca14e40a4445b88b613761ff83fb1c9e1d4c28484dd0bb600b22dec54d1c9e197c28a82b10b8a1992245c48b0cf10e462ab8fcd09b21f547e5847d09ca143c1c8802c8b57007407e453d855604d4099823d02fd0cd62af815880d701ac19a4513828a0b9c1a380130096000a27ac1a50285107e1c181870b4d0a267b88dcd066e094e28782528393107c0f840d1897a0e241c283870046109c20e802d01a2144c28b870e81a3035c06882870a7903162fc855b0c720b9c29980950512031427a41098dba164408481c90bce11c2129c3071c6e0f5c12945a181620f9600a800f07ca0d222cdc38305e904762a4845f023a0b3a078c45f08ba35b2047c0f1011d08d60588549046a3a6a2c2c4bb07f90846088821104ad160e1be86b48afb078c1f580068af71b742c885ce885b108418584210a920ff2043c63b010e10b2013c0270b5514960e985830a4911de0c18476836b06d4034421387d213c4109457589ca0f740164543891e093433c442d87aa10b229fc183030e2da222bc5fd08ae0ffa29cc283055a002a11ac64b044607ec11a809e8a6b061c77585318d0a05e20b9c593071205ca286c3d9005913de289846489df144c04f44c38952375223bc18716a511260c38b3e874f0f141a683a68863040c067442d838201a2148c42702bd00de058808d006e0a4429a43e382060282066c51908be04640668110877f14342898110852b02c4050415d82ba058400540f389de0a5407943198bf6164418c439187ae0cfc183436f8a1e0c1c1eb82cc86bf17dc212815e867b0cf400943579c56079216fc47d08c90b6e2ca80b882bf057c1fd42d587b20f8c084418983ca078412a82830015009e013818882bf009c0af42cd804e11da129c0270859084601382108497009c1ab4235804e166a0edc02706dd03f601380fc832f009c0cb419b804e1d8a0c8c0270b7905fe013839082e7009c0b94007804e001a0bac0270335055e013817e828f009c0ba4129804e055a07fc02701fd01460138050805b009c016400b804e002a08ec229028e19742bd824b0c46121c33e4119844e13da014c0210051045e1d189ac822b00842d04113830205da02fc3710121009e29f85310232044c16f82cd022e028408e82d5004e01640d883bf08ca0bb400140278862009c2618115023a044c08b809f03b6075c16a85bf0142017c29f853105b6046429c82df00021124007823502e20cf41a382530b0a15f42328697140e095a08ac113022a04a2093c40f05c9017e1af8127098614fc08c81130a86045c04f8449001e05b4050820d0aee052c1a482d50d92046408982df059a017c2ba8199036216a409f8190824f130c093855f026a10c40138113022e075c04f45b58306169a261c11902260b7c166802100b2016c1dd811d036110c608c811305be0b3408e84310a62044c08a85390b6a130c260801f1cb516d608e86c90b8e044c08e86c9022e02841f9860505da124429f85310232150c29c82df059a172c0d88def0da2007c26385910892003c12983490b6a3f7a2e5c113092204646f7805e8b93))) (q (q (ReplayFast.packedGroup 6 0xd6c22c84c709c63c12298c27d0ab614c4002836f18d914c61d9827d08ba056c1dbc0a10a6219ac1b883b706a514c61c8866c88bb0ecc0508c4708ba10ec33244878ab60dba16ec3a30f35056e212815b09d60b742e5445d8cbe30f21d9c27d05ce0cec1d984ed1922053428f8db316c510262008f7e86df3eb419c836f06390ece13e84ed0722160219dc0a100e2311213ec0a108120cec6338c6904fa117425382e90765117636b8c5a84fb0cec6338c49186e317c13e84a4876f060c29885a687670d4c1be83b684fb09f4630814d090e117418f85f7064615cc632433b88120284339833b18ae160464e84a7087a132c5b1433b881219cc050833b18b21b5c21d8c4a86771af420486730142061419d866d094e1b5c6378dd90df6079c5e6869307dd0cee050866d094e1bec36b8bcd067615542fc86b704063bb4127840107661a3236cc31f08823a4235ec4090ce60f9c0508c470a421af461c86d7888e3a4235ec43d09962d4a2dcc3a3033e05ec2dc83548d430de414d469986f2238a32fc6050cbd19ce05084090ce61a647ce847a8d330bb46fa8c471b9e14d47dc46738a5a313a336c00518ed197e2438664881310242f1c5e30141102620480a109da32441bb88e31f3631d232dc3791ff919666d98b588a5b0ddc2444409814214b420485e380e2319a204c0a109da31142048f731931102662b840905d216060028c748a7b0014639452d814213b46338ff91911102662b8f4b0812325a0bac00502ea316a276c0710141122617c83530802124412b446182963d9219dcf7318e506167ce80a08157100427640a18142118419a8c5d014202ac153846081570cec640848918fe1034055886718d502ae19d8c81091231fc2068461014202ac63d8f7f03ce034e7ab8f5b03323942055c1850156243419180d2891311842ae8159014108962ff82250c91118661d8f3101410b3e08380588273093c08c400d841204e4006853c859b1ad4357837114ae185a059c5ff0bea178a035c33900d502860508c4d059e00143298c6a802b3d9400a80b3087101ae18f806b08c20b32229c337129d0efe23186a101c90c6e2af825283b714ec1ca40a1859e076c19d82e7189a0f9c00180270a5a0efc029c55f0672106c21c845309120c6c02980a08a5b0b9c001842b83fe00dc7b141db989a0efc1678c3b0b0231ec640833b0c762f3c0ed852d18fd076e16783390676156c20d8401085e10ac1f6844103b518ee19c84428b0331341678391077d14f6219809280730b9c2ad82030d6e10cc04a8287061600e4001435d80ee05bc007433d82da3f2c026833c83a318c40e88f64859f313416783bf18ba0cec63f835d064624321aecf2306ba31f2221c6311eca110c0e8c1d1047a05c2221ce3307030e0473242cf888631741678c4c88870cec62e8401081e161c5e742cf867600140f48c6a823b17f417682cf04520474336865f0aa6142c34c84428a33088c7bc436783fe0ee205fc11106b6011c1138519017e0d9a276c1e71cf90cee19d861918f10cee276833b18d5145632d869b0b59076e0ed831a89db31e426ec605090f117426e425184a2110a1dfc00518d50ee627d853d00fd0d760cf835d000a132c635435d95222d6a1acc229046d0d1622389a28667052c2b942c58c0e0d641a28c3906660b141988b52868b0ccc2a380b91f3a30ea0aec3450c75050e36e80bd090e0d72025c58102ba000c0058143048a012a1dbcdb316ad03d612a81e0807313b401c80f4820b041402d43ab8ce633d20d0c5150dc5017e0d0805f14810d9e1df844284631af4118842104ad0d7632c835d0cbd085e2c9836707560eda094c217084e04a418243ad875a0ee210bc427042e0c2a242c48508fe0d6a216c4b108591b5620e86328da730643578c148da335e412e8c6c8c1311f430446cf83963c4216ec55b0bee0b7427084ea871b10841c6438fa02a0e3c7ea463b868200b2286c623084218ec28683068c470e1c31146cd83322b22365c4a707de10041858371007510a605884288093117c7d5866c802307842a880b10006399402480108d93082c0f04633896a18ca360c1870e251afe20a82e48d7713b478242419c8606540e785d0815702ac120848b063d09de73d82768d6f080c29946b3833a309a21cce3708720c1a358c1c51b49125e2bc84968ce734042538cf68caf19cc32b411f8306047a354c48706b509e613c865a8a5b104429646a5863a38cc02686308d43089c05145db84c61a822dbc14b039110d60028b9e8703012431840ad812602342ed84348147028c05683808b0f080c73e404b8096003a147c60303ca1aa435285910b6d098e2c3828f04c5031610180c48d3f111c4d545a183f61e120e4c1c90b411a7620682e08d2f1bbc37886108d27100473e469186463d92343c3791f351a06049867d8896023203ec22300f9146e2a5854900aa089c28d46498c92078233dc2430a7119ce11e824309f519c62a4823f048a0782337cdc3008106262a48547202901f62c0854900fa062228dc6dd017e054428d865a85f70df417d41f58c26002c0fa8215060119a6191839b06350ee61dc802c8ccb001461c465782de002a1dbc3b7005919567d88f208ca7118c7d6464d8c9a32ca328ccb90aba356a327c4111a8d19362ae8d468c97061c31b42af855e) (ReplayFast.packedGroup 6 0x158c6fa82e705460b0e0388cca83a7001425183f90766180c00c8ecd0ac637d409b8cb1198e16441168de7199201b45fa83b717c202c435b85ed0406003c11382150586074c35886950b9d10967bd803c87f337d41fc842380e233821fcc3f90ac602f21fccdf520050b8630182e087d300146b243db9b662d0a1dfc39b11f63a920d9c1b307dd0ede207849300790ece24884a91c2a00f21c5ca2700790dce1b980f700790dce1bc826a86bb001469a40f784da3b8400f810301ee0a3472d422d9cc23b8411d821f045904ee29f813a869b17942bd433b888e380a19bc1a900150c666ef8c1e85273f0c135428f8b2217ec36e82930615081653784bf040a09b4131828e862b164436e83db0af508d6300823482eb180c0ba87e886171b742fd859106320c1e35184e10d850bc62c88fb283eb180c058871906ba07d2170c3c903c5094e19b8f2a80d7094c03542c5881e103461042ad85ca2da2151c51b02a109f6301822104d2079213cc601070a139425d84eb07ea182413bc51106c509c629f8dde848f36cc5cc41b388023f7a0a6c40f06d905260c081b2823b19e4808824703c1013e19c8fad063a11041cd814c807b0474138804f007a3cc40a44213844619220a4c0a1007a30e462382dd06523102027c04f007a084c30c8223029206640898ecd16b909c6027803d049b01f41b74213807a186461e411d9e8a00f2027c04f044a00f2027c04f07ce04741098c67088e093429183f0849b013c08e85e30427028401e8213049a327405084a706aa0c54748424d888e219c785840f1d222f6c74e8c9a842700f40508071201a324412f821280130c9c471834d0011084e7088c96830b0e8c17882e107d20d5208ec04f0142047462d81850ae2373a0c2c4ed18e9047602780a1030a319c038843b18d1013e027811d18be00f41ac8c8301423e74636863d04520c9c5368a6907ee238c1b98f67190a0e8c742821306a90476027803d01e7117c08e404f8142013c12680f318bd03d607a8f14849b186401e42358966108a10dc183036705e41278e7b00fd013e0278f310079056e1bc8488809f00f40508c45187a0cec623804f1872056c7088c4082b70e8c3668952809f30dc39d80a0807b00f40278c350273060c072c13902f10206173855b0fdd00f6040803d009e028407281b302b506f6138820a82b7056c2ff8055023208d414185ac82b706f408c851b049e27dc0ad41bd85ce37dc2ff81190d3608d20d9c0e5007a013c04080a103660284173855b1bee165c173855b1bee17fc02a8119044e07f42d6826f0a2a0b2c156862706160dc42388ed70ba506ce5438df502b505d62ad8433040606cc35b415b987231040cf83a307f105361f6835106e23c6a072c04f010202f605e83be81570e2c1834081810200f402780a10156110c229866c8157155c173815101ca114c05540e59882067c1fc80050736373461c4015868e0052040c04f007a114c05f847a809317fc20b81e4807b00f40278049186e31840a682a300a9012602785ff007a012407280a10102056c2538119046a093c362868e82b7324c64d840d077e0fdc63b4081807a012402780e5014202040ad84a70df601540f382031bb22f4a0adc0bd0cd902062ff83e7188e148416286fb178e080c35b824f0d1a1ab424d83ee807b013c01e81df094900f602480e5009e028401e81df010210dc0ad403d807a02820adc1bd18e502067b98c9a8093013c02484a50c5a317a024c0a101020124079cc83201a3e746364081814203940278049187a322c1bb818301021ad464340e5809e03cc6fa815a817b118c11385f101c9028e231894f014602f410d849682b7028461b815b187e0ddc7b98c4302ea238c61c4175858a0ba40a88c41033e05dc265847682b702847b9803d188503ce079815b187a05d423d423580aa089c13c850882eb320c0a6851f09962d720adc15b094a0126050804f06ee012205fc45f017d056e02785fb08b503ce0798c5f030a11ea091c463129e15e405e40f3809e02840ba85fb1ffd02ae0c18ddf16cd020e147811081032a8413b404f8142013c0418c4f010231641b08c5705fa1b5c6254083809e020c61a827d014202ac0ad8c5518a2315c62c8459179207b43578abe815701c462b4083809e315c13e839109b2312c200808310ce313a041c04f04fa13642008347186a189411a8bc918aa07b430a86610b82167a040c04f09da315a027c0a1076602ac64e8c4504fa013c64c8081192205345968bd908b232242aa8580810302840408443191102062ab821917b207b41a384d90802185433085c30245013e0508c9d0ab617e41db8c8900ce129c221803919222f640a685410802048c0f380830102013c31c824d01e61fda1dbc42509b2056a055c3b3076e117413e80a10a62121c2e5866d094e02ac23f814d00760dc429e839f0ae62f3419184471f420c1223fcbd318de1f2464740ab8c76048c05585408703000c7328e97070211fc27b463b829a1b5c637438183a20e022e5c531014209f41d983b7090e18ec2aa8c9b0caa2f6a2aac3390db1121e2ad84870d9619b2298c27d076e0ecc05083910cda110e7398540876f117413e83b3076e14c42aa8c83190e05342b98323165a2f44221847a8aab137422c8faf029a00145e68b2d18e5116630284271bf6)) (q (ReplayFast.packedGroup 6 0x26b40bd839b0b5e066418e89fd0a4a05120b1c73d177101867988061035a013467780b91ef608da030c225094607dc0308d791aee05cc01e847304ba273c1948d7280c30ca425181f702c601840b9803d08e609742e4821304ba06ec10e89cf173a3b3469d421d97423b3469f42139ad2273c6b64061894607dc0b18d6f183205cc239839f1b0217e41118e9b03ca19040f3824f04de042c08380611745058e194816283ef3cc4194804a83bf05c46d941d39b7e367a0b9ce5502e31544109412780da003a07ace870f3503be22e858a809b013426e85a9009603bc2518cc1017e0b0a077c04d09ba16a40258ccd01ea30e4077822b194103d60d3804c81df1864026c04d03be333c2d480ef043a02f4211404d8b52087405e85a9043a0ba4077804d01ea077c09381d302e636cc0b8837316dd05c62d4821d1f960e6c07780f503be013409383b306a9049e6598be3081e067c30182e91b662dac07b803d02f6093c7068dd281eb16a410e80ef03be013409382e91e8a327c0b0836d01e9049e7a28ca2809b16a410e812701de180c75a839106723eb41b7831d0ab6013439b83cf049205c404d82d30d91077e2d480ef05b60872093c5a91e8a03be0778ce3055a30f4093822b1949049e07782ad043a02e4093822519c1049e6678ce3076e30f2077c1f7043a0ab4077834b007a049c0ef822b02c217720efccbf04d60de42658b74824f0d2c290803d024e194c12e822b139e32b2093cecd16ea094c3258ce881df0ab40fb821d056203ba05ec1df017903be15d80ef0996049c11582bc824f12ac5e38c37024e2d4a15ecbc70df630da077cbeb19b203bc65f42bb995e05842ee8c348563087432982b10576128c115803c857732b41e58c348563128c66c41f783ee0d2c10e838b055b3dec10e41f7843a07dc150c0b919b208de01e82299e7a1fc20fbc0b91df607dc2fc8212817302e42a68212843b012c66184a31982058c1148ca1043a2f8411b8f3f196108de0258c391986074c1498cc4843b33045f083b3043908a625181630096330411282c2843b3bec37d8cb082c7012c6618ccd17c2058c658840f0932012c5f08cc302c632c42078ccd043a177461c421d8096330c0b18cb105d62f842078a2f0559058e0258cc3199a2f840b18cc1094e0e7c25f8cc882c7012c1738ccd1986395461c816304ba12ac4ed8cc8842b3cfc5f04061803201820fbccb306fe33520c2c18716d5058e2ad8c39085e14fc389416197ba103c64f40ef876a0eba032c2c905b20854077404b8096019430c82bc81e70bb4758404b8096097c0b0404b82c20d2c032804b02c6069c0028c9f01e605ce0388cbc82c70e8c1a58cbf034e26b401e416189460d0c30c8064828f1004172406580ca0af40328cdd028e012c65c816106b24034672416199da1b5c0aa8cee828f01942518cd281eb36cc5b2406580ca0cbc0328147187a088c1128ce10946333c1d183b7043a03d4671414780ca0bfc667804b04be32d2032c04b02c6019412f82ba80cb058c1d1834b00ca293c01e406580ca05cc0b182290b8a2592032c17300ca0a840e2816102c60e8c025879b197e293c61b8147149628820b9c04b02c60e8c0c28cbd0f3601c465f41638096128c6598343044608dc66882bf05c633542f68be281df07dc333404b82c603bc02582bc82c703bc66e84a319a63bec62084a91d9a37545b840ef82c603bc002846681df03bc025c35f0c0a0b9c74d822300fa190410c820b0592012a0b1c0ef09460d0c1af8cd502c60d5c6688cd70c0a3a6c03e844281df0c0425184e1065e0e8c77d821d061a05cc077421d8c0613aa077cbe5007a3b345b680db0446089467082e71d360794320804b01de08741588ce30a42019c363886e82e7088c11280b102e63a5c27782de89d714841aa430189460d0c66782e702c608941118cd119ae111c2758cd50cc619147908cd917c6184c180821d009513ae1128cd704460b9c2fc86670c8207941278e550096087466c8521139d138617383a3149e10ea26fc2e71d6112f635785a2885f0e246f4842f05e5105e33a841688fb10742c2445f88be128c660445f89460d0a1b4c3710d6904460cf8db315222da2068c22712c9008e25e8257022211f4011842101a20da21d6c00519810da61d68368808f181422f804707fd12fe2ad81b2896710341b644a58e7a2e52229c3390d490826104845289370df401d431b86f200ea029c31b00a5125e20682e489130dfc68b44879e16345a1fcc3f91bea336a0dbc01909be138c0db447f8d0e2ed2060c0db095a030223dc4ad1ba911be256825d1bc901860bd8355033201820d0c46f0342393a23bc165026111c61bc8756842312f4011821088c717f42a9445d89161622128c11104a20d6a22dc55f0bdd114e04a830382660c0c09a444382be079c204443d962e0d420a1c5fd02860fea216c55f06dd0cf6174833d00050e9e2a6851484c710742864123878a0e9a051c1230145050e2fd8142838f0b4c0e342318bfe16ca066c263046102fe06680be801b00342694387870e10b21dec1c50cf50a062a4828082e7088c0b9419b8aae066a1dbc4ad0779074e0e982e909460edc21dce5500790ede51383f883a7074c0028df505860a8e6f8811883a7074c00284a307f20ecc6fa8cc716d20a8c21e8cb08547) (ReplayFast.packedGroup 6 0x137403f8b45183211c42518c0c80ff00140c2900709ba01fc12d826b004e02ec25184dd04a2359c6b780f1088209740bd813d134509ae25781e706e9096e2518b9680ff105480384dd0696096c6e981e700fe093c135425ba00e137412d8ba2830b401c26e8b89030a350416f80fd1a690b7e26e80bb200e2e2417d8bfe830b061412e80bb01822ffa041c2690105057613482de82af15641dc81f30b7d01be00c819100de002a055c38d096e055c0ae80aa860b002c0c8847686033054369861685bf087c05242cf84ce0792164c16d0bce2982143cd89184e0bec644426f82da29841a38397039a004a11ac35f03bf18040ef83de835f06bc19b4219882a07a2015c4bb00550636619831b184102ee0c682ed1b66063405d824f09ba00dc10c800516562e2210cc005031a02ec0ff84fb0556093c26e8235043209bc14387590802128c1354219831a07fc27d815301760aac1278261043109ae776826a840f04c41cb81cd001d06e61768462831b128c013818d066206e20c6c1b903fe04d40be813302f2093c0c6418f840e063c09a4225800a35020c6c1dd031a063c11e821f001506e611a82c90ab20894167837705be06e45dc875701c22d720dcc03b178a2ef42068871064e06e45d142df8ab208d416f8301060714d41a943019b2e40343438d7885bf00ec11a800505f21a1c2068d80859f08d41678ba517562ebc20685dd01c20282167c187070607fc3154225806e08d4164811b059e08946aa832b05ab16ec5c642258a9208d401b82d517262e54253822513b50b562ac8547046a00dc24d8d59030e0df432583511cc63572167c549006e2e2c5958225849e1782073ca21003e040c21880e7044a1302147c59506c614441c7426b96562e5a094c6e1025108d630181ff0c260e940f0824f04d205e40be812f047a05940054219801605946e8812e83a707fc11841b9881a3c2c2208f130cd221c20c2c4a31a6905d62fd84f4828b35ac24b8b9682530c1c3554111835e0b3a084c6dd0bf616441e4828f026903162c484c50b190256226815707620b540848304806f00dc6fa80950bde157c3008dfb096e1244213823509ba04dc22f835306e205741824095806e025425182e70222395401e80c5099604a451383f88253128c6fa81851bbe3fb466941119bea02540028cc3006e37d42518cc1152a2a4c173817519923bec01e826b149e380c24983c508d213e420581111f6d03166fa8095000a0e4466183910aae128c6fa8145198102560478036801b003400a408f8c060b3201bc2e71b6600dc04a84270c861d3c1ee808f084e0c0a04ac2e71b6600dc2138257011e069c01e849109ba04dc04a845f000a06e46664095806e109c047821904ae069c1ad8507098e138c04a81e70aae00f424884dd05be074c38980c4811f00dc0478387035a04a2047c03705fe0e1c21382570c0a023c24083010c650b7e00282de82530e2409486a686071aec1ca430186820e1418242df9bb20b7a00bc58d0a86005a16fcdd5173503165d7830f1b1900de6fa8036807310cc06284db00710b762e98596859b07fc16641b39b52334a01bc03703650b362fa81e2846f00146bc40378abe0b9c0ff8003026a00dc00d82c8802b157c0b6801483670b9c7588237059a400c1d684a70366129c07081b900790b360028ccc846f137c1738e55007a148476682370372097416641b983720d4a11bc23719c50b360c28178859307fc1818564857b00146b742bb800a35aa158c1330262079c0be82cc855b157c36542a1800a3602140c2ef162d05ce025817284ef128c05f406b89ba01aa131c04b198d094e0308ca48473157414042298d5e276c1a983550d1209641bd83a10c5108962838294842709b417042118b2608420fbc4a7073d04b609680a483131b74300818907f900260048de083bf108425d83f504ee098a0e9c1810c39062611c84e7031106b62a3854d052106860268be682e7013466341719b662d1a030cf4500c101be037803e82c70e8c76c41459d6a007c203803c819f013466e40b9809a32e2030c0cf00c202e426581ad094605c401e82250342019c0b1825d03a61cf45d98145176d05c60678061094600f403380b9035a338c66e8ccf044a06840a28ce0817302e40678061094600f4194817303be09740b889991731074e4cc8ba482e7077c0b141718b922e9408b8bb28173018419481f680c3033c03084cb094600f405c8229144e05ca05cc0610946033c01e8a27019e0a84030c329019e128c05c806102e2074c01e81df0425074e05c8061019e05c4251803d03a611cc6f38e9d1b01074e0ef822503a5093612e87bc82e3012c61c8ccd0956379c11185ed199102e60678171099602e401e8253049a129451385c91715094e067817101720e2c0b880cf054105c606784a304a600f41948225055a0aec0b88d351a760edc69f417182e236cc15842bb9a82352c23a8d5c855b089476682ad042712ac112825d0562084c15d899917410aee2e483b717390ac611282b10b921a7c16e8bc08563097434f899917590ab60e98d6f08f201f40d941d382e612a419d81d284a7033c25182250a42094c194803d044a012c6638ccb076e3302129ccf11bc2333211bca2719b1033e0678060843b060479441f78096330a0b9c73d175d0516256825d0d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x385a06fc4a904fe1bec6af40d18b2204a2060c0df01a2079c03f80bb028e043c07d80a1023a05ec0ba80c1031a374c162864e831b2eac7798ba682f72d1c2668c1e823b363c2668bac81f7043c0a380df01a2021403f836b017603ec060817b031a104408e839f06da12a4633418d9e7e357a087c14701be03440f981f903ce021405d810f001611dc0be80bd031a028418c82bb0822377c6e98ba8831b02ec0c68ddf17aa130c5a5418d800a377c5ce82fb18e105ee6188c2d0c962d3a07dc005174235fc3258d7a81bf02140fc81f301be2a3c06881e70176051c07d8175000a30320bac0a1000a2e5c1608d6a81f702ec1b580fb17b209cc60b40fb81f6400408e40d183e602140fc80d1060a043c33b817b059617ac03f81751b0e360c6c28d890cc6176400c87c7000505d6042807f01761acc0b5c16b010a01fc0ce416b80fe02146ce8d951b3611540cf8ddf1aa60754772410f8c06088408740d1817605ac0bd807f03ce0214068818d033a05d2068c0bb01a2350c06083e883d730942668b48831b01fc002818d017a076e2668d72831b02f45cc417b82d607cc0fc80850c06164406f817b060a09a4094417b810a2a3c03f80bb02ea06741f44175850e2eda0b5c0851cc207cc0fc8147060a0adc109854f145d051e04280bb01ed043e36f846c81f7326417d8bc281bf0c2c0eb817481a302846c38c1b06ea2e92060c3390faa106c21c84e503b502a629d833f0871021625180270152132c04240a981a203046c88147017602a4162808505d20fbc72a84ab014103060a380a906fe0212054c14701a2030405d8c011a8e02a404240d1810a051c05d80d101be03ec0c68b4c81f710341b6854116a1037e0dd8219081e0db45e240d1810a051c06080d101760ba472a8a27179503460548b931ac20ba472a846f18c902a603f82e9073e39542914085828e030405d80fb021e03441628085181a308417b82bf064605ec60e4085828e030407d810f01760344162807f02d635ac5788af51ade00947858de705360bdc22084f108d612ac24a8473079a149c39282a503d6037c04280a907c505ae06882e3028d034603f80c1028e043c05d8d351802351c208839f10ce0fb429180d11a91043e08780051ee606ec6c0410f8176043c5ff80bb1486302c603816b080a129c2dc803b0f360f147488447045105ae2a08c0a821f0894208810f0a823502087c41100fe07dc43383ef07da358c29180d18882034207dc147018202ec0b5822b01f6303434e8c2081f703040a3816b0576051c05d80c102d608ac162807f03b20af414d83ef07da0bdc24f8495079a11ac08786970a4e1c141f784ab0142127c07d8103003e15b2115c0c1028e0d740b5c0bb02d608ac2418437000a3062115c22b05420c6c21a422b8d3a103c2a084c905f105ae05d816b000a2ffa0b5c16b044b001469e416b882215041124147828e132c0a3807f018205ac6c3807f08fe35420b5c0c100fe051c0b58d431b1602ec03f8c1b082a0ba417b83231caa3c8c050822b1b0905ae0608147017601fc174816b046e2d2461483790eae39545e84237882a0ba403f82f705f20c8c1bc8bb91caa3c8c5ae822b176505ae174807f01762e346018d5508de395462f414780fe030405d814702d6350c6b28d871836105417b8323064e360c0bdc16d1f4505ae03f80bb02d605ea11ac1f30a5d05ae03f8a6308aa05aa0a3c07f07d201fc11b80bb00fe051c0bdc005181d051e0a3807f0182298c25781e702f6061620a856082f701fc16a416b80fe3f720aec55903e605ac0994147817601fc060815d181e2d240a38c0282bb01fc531807f02ba2ec43508d4c82bb01fc7ee829b0c420de45cc41478d32308a060c02701820014173807f0176051c0018053181a35ac1cf8efb08e5051e060800500fe0b9c00180530abe02ec0a384071caa2f320a3c07f05ce000c02982ad1b020e7c77d85708183009c1738db300fe001417380c11aca014c00140c1800a0b9c03f80bb00063bec0298c6d0da2303c6bc80c11731047613f8b6280ff069c03f40f186fa0c0a03fd00700fe157c00283b903ce18140af8401004e137405d80f118e630546e98b9e81e301fc2af80f1046a00141dc81f303f2079c302815f083a1084200802709ba051c0ae80bf0a56002c63a811d1efe31bc19f85e902ce163a0a3d007000a137405d8185028e2d142668c12828f051c26e800500fe401c2af80f1046a0ee40f3860502be100405f8dd302f5061626e800500fe051c803855f01e20ee40f3860502be100417680bb02a206120a3d007027a01fa078c005004e401c26e80bb028e31cc6c08c15173e09746f284ad01e1051e002807f0abe0ee40f3860502be100426e81470ac231da0a3c00500fe157c1dc81e70c0a057c2008027200e137405d8146830b05ec6e98c111efe305a0bdcb9b1efe2e820a3c3011ba6185c3578ba2827b157c137407f80fe001409e84a3014104f626e8c5b004e31cc05d8bcd082a401c1b68b5880ff009c80384dd000a01fc69e8b9f027a36040a380fd1ad5051e01384dd0176305480382fb173d04f623880f1894635aa03fc0bb200e1374002818500fe03c45a2813d181a051c1ef413d89ba02ec803815b168903c607881850d7e401c26e80fd172d03c622a818480ff00140c280bb200e) (ReplayFast.packedGroup 6 0x19e03680010506019c29c82af0015019e1228243024d00661758013007a15440f281e30476019c03680750032002c14580de80330bb40bd82eb1a220064692806d0aa2079400080b5038e033c04b8058816b0bb40bd81191a460b9c17486b7016207d4690812700860ccc68e4075800201d2033c2eb002600f405a811909520bb40bd82e905d609cc686836b1a1e019c1264097812e049a05ac2eb05da05ec17382e919ea340c08c8d19031a111c35b848680eb0acc15a80588027004c0008444808733dc68283271a39004e2a882ed02f60004175818900260b641f581b104da041472c855103120bb40bd82d9036203941f5800101d6030c03a80b5024e0ef42a240138aa20624009800b04c203a42be808480270b9c00082eb038a01dc0e18013008638a41ee8ec4831b2fc467a8d190942340a0c4c2b3059d05ee2a5815982b201820bac55f056105ce0ff8f6282e33efc354867882d7079c2b0402b8c0212ec01583df07ea0e1c13c841d042e0a3a04dc481013608ca0a9c591031206e20a6c55703bd04de295844f026d051e68b8cf51a3212746814145848a0924099413f8162095c7828093051a1dda026c04d1951021e3e280870f4d04ee30c8060826f180423e83fa8257346c34f8e55014104a600b8df51979048e193844707da100c1f8831702460bd2073c63308ad033e16981cb007d02e60c586368153155c33584d9068e18bc272819b01520e52022cdf5008900660368019095a09740954045808a02e40108e328173011417480cf025236cc05c801701ce04ec35b824f0366039c00b80b902761adc1278da90172039c00b813b16e20c6c09b413b809a06845b8814d19a5039e00b80e716d6133466940e7802e02e409d814501ce067c00b8da9049e385c106813f02961a1c5b986911219039e6d4824f002e137451380e7007905165b884b319d504ee177804d0f762dc41b68cd2826f005c5b88cef1ea6130c01e40b98172005c01b80d1196502e600b804d0172013c6694129808a04a426580171e460c8c09b859b16d504de7ca8f228253011406780171e4604a419c8cb28253005c068ca270849033e00b804509ba04a406784dd002e333c01b8cb50996005c26e8b6d06f2034478f83508253011426e8017199e3c8c19181291daa32d2094cfed0089034600b856b16d901166fa8017010200140948cc30946005c66080d1199204dc02282c281a304dc00b84b316d2379c2548c3904da034209bc01703763332094c0050102005c2518cc10c0a0bb46d9865b16d1011666084e9042901060718045008201dc09440f7845a03da095c2750cdd02066fa80808253064c13d828503c504262a4821c820b019c0db80e50981020600b90091bea3b3400b8081026e042477d8129002e00f40028b69198211ec66640818946041409581390ab60b9c00b803702e60544040813700aa089c08c81fd1df614841d386271fbe117a095c12b1bea17fc01b801702e6015411381190506082c0d28500825700dc00b80550232040c14181bc80eb00b403a84ce820b128c082410f8c0a00a408a84b5070a188c36a81f0820b18140878fe90209043e13b82ed002e04dc77d8db3021e37d4094c45f000a005c6fa82c2821f00dc0878017000a04ea087c017007a005c0878005199a2da42378cc0821f2fac224871282130d2c00b813708bd03860f380e0820b005c80440ff8256016c0e383d281df064423b81b081cb006c03683c102090386200856081bf0a3404240d180da2884768812a810b00641e8407f83e6054c0f040798c06034200bc4a300fe01e403f8559010a02ec11a801700fe29840be80e48177156406f823102ba02ec5304079840212ba00bca6102da156407080ef0592389c2628079002d03862ac81670262073c07740df8c06057457d80c101a2002a060c55902ce18fc2f2848b0b1502ee2ac810904d2001c0c8834d01fd01fe01380c10abe152c03f80bb01be03840878129058a05146d9817a8253043c06f80c10abe0632087c0df021e02ec03f80c10a96157c070812902e202ec03f80c10a96157c08780df01c204a4162854b028b0fb417b82e308820c8c18f81448253157c05d811b0c9a30046a48f210822219c22083211a6903866c38c1b1a8610541728db31749037e087808501822bec2a380bb01be03840948147010a151c57d80e10abe046c0ea81751b52093c70b80fb047104a606f810f0182152c03f80bb02d636cc0f540e18c06398413685df0425037e06080bb0252037c07081479e7e3d847b98bd681bf030408781290abe021405d80e101be0dac60440df8a96037c800873f1e4209fc3e4844106421962094c5a9021e03042af808500fe02ec094839d1dda10540ce8d9c825305546a9410f8182157c0878129028e076c0c641719842125c0b841db8a96001405e81459b6605120c6c54b1a8a067c5488db31715051e094810f018202ec0a3818d03aa001405e8bcd069e30520eac55f0a9602ec2798a9107b506360878129028e001415180bd18e209fc6be417598c609fc328414784ca0212094c10f0182152c03f8005017a076c123410f810a146c060c0850c060304087411d849e3a3a087c235026a04cc08780fb0321043e36781e281a309a406840c1810a07e40f980c101f60c1206fc0df1e7e319a07dc269043e)) (q (ReplayFast.packedGroup 6 0x342c00a825f19f9015600a803999fa0ba426e8d211caa3d8462a4015802a00e468584dd1a4202f4698836b05b60032028c36b1a6100fe72a8c548073157c00a808f0c062fe401c8d21077208140af81e718aa1004066803f1ba62e0a01fc6030abe057c20e8afb046a02ac0418304807300e477d8c548073128c23a800c802b34cc00a8d2101e6003401ac4dd1a16069c08b8c54802b34cc251800d002a33f418d879b17060e8c2658d0a802b128c00682ad1a6500460c38b82801b003400a8cf5002201546884015802a0046008800d9946003401f4011806a33d403680391a0600d467a801117e2345c20881ed10ce34642ff861507da198422082270cb900e601a8cf500222fc4028803519ea00e402b8d13006a33d40088bf108223dfc02f4057806a33d40088bf11ee211040368f211a2d01460f6803980da345a01ac03500a207a201ac035001a328c681803905c62fc400c8075001a328c4cc8b7a80a310340288d16806b00d45f8840f00ae07a46814035806a328c02e840d0109017601a8ca300ae340c01380651a2d00d601c8d13006a340c1fb80518802103c2c38bf0806b00e401a80a11a260ba4517829716f500360068d1100320142006c33d1a06017403d8bf1001a33d40b684d3092e345a006c07b17e20f9c006406d80da009c651406d80322dec0088bf1163a345c0c0810b03ce019e73f853280a300fc042855916f60d9c5f8813d19ea105425781e700a2374c68d820501410196008837f19e9015601c85f7003208745bd4001800228ba01cc0671a2e00e4688840d05ee01941918461024100e6032803900aa344a032cd17037e2fc201ac019006a340c05b82e317e202c410186810d6d017e05e8d18806b122405b81e900da019405882030d6e17b40468093006a1004225807703de18c202ac60501621c6402a83231eca195c2d081fb01da04fc33e81e280ab004467a860505da0bdc200801907fa3c14063813e8073004467a84291a2e137468186050ac60c9c13b81c906663462008c011002b0104688401180be00fc65180151a320f9c008803900aa060c0bc8d1b049e180c19c81d103c9017e00a8d1907ce0a2400840158166017a008cd111a06111c01c8d1700322dec00a8d131346083431e82e700220e0200ac015068e328c230851e80eb093c35b406d881e2fc202ac0411a2e0154783806d19462dec03a8d0302120dba03ac04100ea3464688867f05ce04aa036c0411a2e015403a8d190abe021c5f881ff00da3d8c2ce81cb059200fa043cd171a2210444338d03072200fa02ac67f1a220d8402a839f17e101d60208d111a2e017c2af81d317e210440b5823080bf04e465140558cfe34441b08074807f344c02a82e7007e009c0018d111a2e014c0088d190b9a04645f8805f1e42028422080cb0a0500466818d110c7a0d143e4820d17e23a5c05881ff002213bc30d405580aa02160138d1680ab33d468980551a22137430280bf1a06346419383650ae616dc5f840558c0e33d4689840d010a01540f48146810b079c7bf8d19017a0fdc681403f804e345c2af8605017e00fa02fcd17016e017c0208d1106c20e7a02fc0411a2e00546898d1108220b9c02f8dd31b662dea02fc55f05ce079c7b1859d02fa052c514805e80f701ec200840f09b233d203dc07b004a0f9c171886719ea02a468c405f80be345203ac0a104ba05e41f7817d03061034651817319e901b600d80e303fe3bbc099860d026a09240c882670b8e077202bc3f71a2501460208cf509ba340c20a805103ce07b465182f7064e12bc68940518082061467a404180a2346c020855f004e016468b40418c0a014468d8ca300ae0d7c68b86af030608742da8b7b06e2394c00d804117e1015e02b805100da11645f8406d83da0494033c18b00bb00645bd40598c0a0ee4070815e80a33b34028805786be345a028cb7b00a2151c0d68bf10c02081405080db163a328c1dc815f03ce1004044405196f6061c3038601017e34640bc824f1fd202941708ca3041a1b142af826f0c8e344a01fc3b90886346200cc0011b65001e1bb8d108003152c003800102d20514093400180a20004036810700ea029c04f801880030004036803f02220146003854b03220c1406f8134807f01b4003854b000200fc02b805900a2041c02e405785d60ba401f829d00da066402b806700ea029c22883d71ca23a92033c54b000e0bb40bd80ee807f01b42a580070002372c02d803f057201760c7830480a30ba4175806d053a000402c851707860f5c7ba82f2807f0bb40bd800100da03fc6e5401985da0ba4000805b014e143c232401385ce0ba418483e4800f011400c80130002019c00381d7007e049c04b80b1038d00fe16c82cb00da000406781c502fe017405880591d4a145c19685750125001e042801900ce0b4c165806d00260b9c2a8800103c2001c02880cf00ba05bc01f8e970aee0cb2003c1e705b20b4c03682eb05da05ec17382e90a9600040938fa3007e12340be8007039e372c02c80b10a2e0f6410583c3069216a42b1863f0c4e021c0928160810b006403382ed02f60b9c1758cf71a2202d47ca8fa2807f01b4042808b007d02d6176817b05d6344416c82cb02fe0efc02e409780da000424740678aa2019c0f08097047e08f40934097855600d400582850109) (ReplayFast.packedGroup 6 0x13740618d071a1217648038b79012a061c2d240238c3200dc0198005004601f404b80c91d7e006458b4097808e006a03ec0230abe00dc002807d012e016602c8052812f181433f80c9012336fc75f849106e20ffc04884410f85008e0258183006e0014011800d00fa025c0298071006e0014025809f04ee34aa04fc0b9008e028a04bc583022e12f42ec80a6804700cc01b807d000a012c1a580c903061c4c01185d90979008e67c802318a101f603e804b002e025a03ec005002217dc7f44037817a0d7c03e8037000a004201bc0bd00fa00dc02580170abe349c063809f04ee34ba04fc409013d031e0f383b8813f157c00b864302be0c8c3008573013e014a01bc0bd00fa060c0638037029200645c040c79ca601145fb407d817a01f42af835f05da031c3028357059a0ee40af81e7080203346e98e55019503366158c2f1efe30c2065cc8d192e3dfc64a40c7817a01f42af86050772057c0f384010f220d5c1af8ecd17823dfc5df407d817a0d7c0258ecd0c0a05245df81831ca62d2c03e8290817b00cc1768a9b09a22cac1278223014901a612f800c8067006401882ed00663ac40228619001a0a0475f4033808a18645c04031830e0e0c03480bd05ca0bd42d38413082a1ae4018803301ba1c8438080c680d30e0c0c3803305ca02f420f838300d20bd40a087930e0216f4063c1b5152101a60c383830062169459586830d0a09641c182f5064a0f540e086ef09ae043454880690baa1c1c38085af1d4e1dbc07c83130a0902f630c8045017a056c00640bd8d8201140634081801a327c18880bc80bb0bbc26e83e701020172064c00d018f03f402940c1804e17dc1af813b01823fa405d40c389ba011467940c182760114296800c817b00645b240bb808a327a05bc4dd200e33cc0ad8b78816b062c1c182e5024a183c2d340b3890208ca056c4dd015902be1d1843c815700645be40a980022dda053cb7f00023142051c0191709027e0a58174812b0e0c5bc408780022df2029c0850c0a02140298d010946003432d80a280a70214029821b195d014e251800d0abe014a042c0851a4a128c00680871a1e3bec1398c58810f128c04f8d24810b34940438bfd1a0202141718d0e810b3404692808717fa103c04240879a0234940438095195d0286188800c810f02846928c59010e028e00c8b86810f128c0068273010d0286251800d00022e1c1888087810e00441018533049e266204fc00d1ef6289c62c408589ba0212043cd0f09ba34942068086812b025404bc0270021025620683e70d3a021a049c5f3082d023e2ac82c8811b0b640604079858e01e2045c1890af9022600b800c810f343c042c1e91a49014e17380851a1e1374001802700a5021600c8efb170e316404283b906ce18140f38bfd087e057a042c2731a49020e0b685590b161794164407b8966004203bc061194101d616c82d1032a14da037c0171bea012a033c33500c1006e67f867f0d8e019c0c38b77004e0044357868b0d12093c12e84911892006c06b80d5015e159c37f406799fe1b1c03380110d5e1c4c624868b1dbe1a22033c20100cd01b600880658bf23fa2031c1830e263b3c680405f9ec23ba202ec25309ba328202bcd351ad6359c6b687271ac901461868051017a2fec6e784dd17e6129c0388bfc80a32fbc26e8bf3004e01067b980108057005c013801100562fb400c8b4102b6125c5f9402b802e0b9c2af802b17e6101c72a8bc8805b04042fe8fb30abe07e40af800b0842059c09881cf0a2614a401680e708ae142c25b84b904960b72015c02b17fa01040068ecd1df62d0423d8bc8808300ac5fe827717f61abc0878bf70d8e1a2c0d3825d179100ae303804100560032020cecd168201040b18bf6808309dc5fd85a902a900fe1f98094807301140064035989e001c3ab402f8b22174200ec0471a1900460178d33003a348402a84a70022373c67e402f805e34b401a8d0b151e028c02a801d00a2348201ac01d1a42004467e8035195600bc6968acf159a00e46988123017634a201cc03519562bec0178d2d0b221b7413e8039046207cc00581a90b9e0c542f282d7083100e601a8cab005e34b42ac851a803b00740d38c55002233f40178d2d0b3234cc8038b83094611c4006401d89ba342c0088cfd006a32ac2ac8d29064e401c2cd8b8280230b9c01f80351956157c173802f1a5a00e4006801d00221c4c5148d32807300d465580391f3e348201cc0391a6611ec8038b82807300d4655845b17f2157c0178d2d0c0202dc1dc815f15f6079c0f9840100f2374c0378b82806b00bc69680351a1613740cb8d21001a00e4020804f19f9010626e84fd1dd900e60178d2d006a342c0cb800d007200d42298d0a806b00d409c8d30806b060c08d821b1a42111c01a800d00e2380c0bb8d3318aa066407a403584363484223802f1a5a277c014402f806a342c00a8d21005e128c513800c806b0054690802f094609cc006401580ae00540208cfd0b5218040ad804701f600342bf84bb0b2a176a00ac015195600bc699825d00ba00d4064800c8083137468580f300820e8c7668ed9170500be62a802f00022e0a017c01f00be06647ba8063002a32ac0c08179049e00bc06c843080bf00540898caa80bb26645c1405780322e0a00ac01500ab128c006401580aa))) (q (q (ReplayFast.packedGroup 6 0x547678052802b060c6d7801d002a01b4389814b081a1abc25e890d0c22175c2b483230cc2163c053401d800a00547f4860300a6021c1548c4e802b02d4036401380c63122004c005008a0054030801300a6341400484a70032375400e4013802a01147678012803b001400a806116f237d45b44015803e005c00a851916f1005628c80050046005400b800d003a3412011c005002e1464679855f1a0a00540068003080e1b2c625826500a5007e28c8005002e341400a800d0002017c625401586960022009c00500ed00262518009000a128c0068061066a001400984a3001a018400a855d054e034c0f38056802b001425181590019004e00a801300a90056002802c8027128c004c0171bea3302001c0050946011401880150052018400680031a1a2ae455e8ca100322de40c0851f024a05e40a7811303ce093c14c8e8f03ba14cc1178053041a004439a879b0c8e16c40d14003800a005401480610946011400680310006028c139803d0d323bec67f4003800a0184006844700063bec701803c800700142238061001a00642b18273007a007c0048b770206327c01180b1052a147c001814b002500a600a8031008a128c019800d006e009c008803900523bec7cf8c5680530afc0144039804e00442238345093a1f24701820d007231245f68e5503fe15440f040399d6a3bec2158bc8806f128c0228033001a00c400c8a03006d00560198015003200c402284a3001a00e477d813d0abe101c6284039894601140068015003200c401b80390146007467f4039888e009c008849d19f213547908bec806f2de4679801d804e01ea00ac005003200c402284a300c2003401b8b791942341c0c0803919e60de400e8353002a2fba01ccefb052600f201bc00509460114030800d006200dc77d803d095237840028061052634aa01bc00509460114030800d006e028c1888cfe806f00140308045094600340188273007a00140308045094600dc0028061010100de01884a3008a00347d486d700a500c602284a3000a006401880331a0a2df40508cf68067001428c80608063001401880370a3200ca01bc00500620184019cd23033a0032018c0051df600640188519001a2df4627847b00a500c6002806104a600f45be85c900a500760928e53003a05e2016c1ab00c100a60948cfe80472fb45bb8f210216266400ec01103ce093c299401b8aba082200ac005001a12a4253803d010a3d4c020400f800a019a005c151010900160228619001e002c00c8005002a006c00e8ecb00a5007630c8b6506be16ec008401b8032002c30c801516ca061c007835f0022001400680c906d2045200ac619001e0d7c0088005002a003406481150d5e0dc42da40158c32060c005834b003600f400a871300a500560078605000a0bc430c800b00e2006400a90011709006e77d800f8c32002c007821b0175003e00c801b030e18640028031016e00e406482110e26003a00dc0190c0a1864005800516ee2d94296800d0052045401083bb09620dc41cc83e1025a0be420083fb013a016a007c61909ba2d5462480311895002e00284a301820064005808f017e0232005c01b0c32128c06080110032003c2af80750c0a07e40af8421003a002c14f8341026e016200ec55f0c320044002807900b1003e30c80050946030400d800d034e006458b860500fe07fc0fc81af001e002c03c801d00a5003e25180c100e6059414f800f016615dc04c401b8c32001425180c1001a069c00c84dd095e006c011860500fe01e457d85910016059414f812f090a09041d88348804718640298b17003b00745bb847b1891007630c815b0eae2d5200dc55f077100561af800502a600fc0a14005805a029427d8255000a0074037800d00460e8c02382ed1db200546d98b84802b007400d806f00460054002800d0c0a02440384023803a006c0378047000a00340aa8d2e802b00740168015025a012a00ac005003a006c037800d005a029413486050c8200540ab8032803700142cb8605002a3ecc023803700360064011401b806e014c01680a5049e0074024801b13ee012a024c01d00d2001600e800500ba0044024802d09f6079c052824f0c0a15841e389da80930174024801500a616ac0a6802280bb00b427d81e701260072024c01d005a13ec0f3807d00ba03f4029802d09f6079c052801509be012400d405d81fa014c00e802d09f6079c052824f00ba1b1c34586af0022024e100807d9f4e012a02ec02d09f6079c052801d002a00c4051804980a6012404986610a3a0042016c01d005a086c0254037800a0072016c0150ab200dc1af815d077207e410f800b005a059c0b880c5026100de00a8559006e0ee40fc821f02ad00de01380150ab20d9c302816d0136081a019c01d015e008e00e8cfb00622e0200ec61909ba007468480171bea098a00ec01901e6007426e800d16f2061c1be875b02ed007600b84dd04e1005626e802300660d7c3028045006e157c1dc815f03ce100402e8d091a0e00547bf801c80bb146401bc60509ba008c01b8fe9198900de3028023006600dc7f4805c806f137401180331d9a14fc78484dd004600cc01b82631d9a147c5ce403786be137401b8cc91d9a05245cf40378bb215bc26e820f006e01741ab8cca806f060c08f860b0b4500ce30c80450046) (ReplayFast.packedGroup 4 0x1467b8001189212a413982fd0011006e002801716ee061c58b834b072633dc013801b17da13fc0ec82fb007624446248d0104da2bec301808b039a3dda00dc005002e2ddc0c38b1706960d4c0ff8179023a0eaa003c015003e005400e800700363cfc00b80510056002200dc015003a001c00b802100020ddc6ee82f90022100400d4021800a005400e8007002e02147b980110e8a05f400b817703323d841bb8f130b4a1d6c1cd85d7005e314a003c005002e02142518005002e0034010802700222bec003856b06ca2df45f983a50c3e07fc13480ad0ce218d2003c005002e003419180071e9100860028017001200645be83790ad63afc19180430106347a00ec015003a007e2518088803b001400b81bb003a03c4043401d800a06ec1a5801700690056002804500c200740068015193e094c1bb801f009a3dcc01d80111ea6021200fc005008a018400e800d193e0ddc00a82531ee600ec00880851ea603da00ec2ff002b00140308045186a0014022825300c2327c00a8f61001900560028253002a00141a5806108bd005601083a88027007400a8013003e0bfc006401f803a00540098fe90bf2180c00880530b7602a200ec01f0946003400e804f0011007e002801d0012019400881831ca6114c5f9401d9fd20c342ff8002802b)) (q (ReplayFast.packedGroup 3 0x3c2af801700060b9c002815100210016002800d0002003c003808904e60064005800d0002003c0038089002e31445aa864b18a500460298001001a003c0028007055a0222005c00d0002006409e4005800a003400b8001001e02ac000800d0016009409e400b800a003400b8001001e347400380890abe000c1738027002200645be864b0b76002c68f400d808a0014000800f0946003412980d1000a000400784a3001a094c173800904e610ea001c0450946000a003c4df0001000e00280070002003c001800904a6003477d838a800f000c004842d0001000e18680028003005428c8015003e001c00a80170036) (ReplayFast.packedGroup 0 0x8a00cc009800d0002157c001806b0012000477d800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29972 : (runProg 6 (evenMask 217) (s29972,get4 s29972 0) p29972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29972 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5007,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1342 89),Z5867,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2136,Z7249,Z2136,Z2136⟩,(R u113 Z2936 113)⟩,⟨⟨Z475,Z5213,Z475,Z475⟩,⟨(R u32 Z1535 32),Z6348,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z7466,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3108⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5427,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1755,Z6598,Z1755,Z1755⟩,⟨(R u48 Z2410 48),Z7596,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩,⟨⟨(R u21 Z1101 21),Z5723,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u54 Z1941 54),Z6967,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2672,Z7795,Z2672,Z2672⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5068,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u89 Z1399 89),Z6036,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,Z7269,Z2167,Z2167⟩,Z2985⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5259,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z6377,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2308,Z7492,Z2308,Z2308⟩,Z3152⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5487,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6660,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z7615,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455⟩,⟨⟨(R u21 Z1163 21),Z5764,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1988,Z7007,Z1988,Z1988⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z3884⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5122,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1446 96),Z6177,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z7407,Z2189,Z2189⟩,Z3006⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5293,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1631 32),Z6418,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2342,Z7531,Z2342,Z2342⟩,(R Z3208 u118 118)⟩,⟨⟨Z967,Z5555,Z967,Z967⟩,⟨(R u68 Z1857 68),Z6904,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2484 112),Z7740,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3596⟩,⟨⟨(R u32 Z1221 32),Z5807,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u71 Z2023 71),Z7032,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2822,Z4620⟩⟩,⟨⟨⟨(R u71 (R Z352 u67 67) 71),Z5167,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u89 Z1498 89),Z6313,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2232,Z7447,Z2232,Z2232⟩,Z3052⟩,⟨⟨Z697,Z5374,Z697,Z697⟩,⟨(R u96 Z1656 96),Z6541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z7550,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3252⟩,⟨⟨(R u68 Z1023 68),Z5628,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1911,Z6943,Z1911,Z1911⟩,⟨(R Z2574 u118 118),Z7767,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3688⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5837,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z7206,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u54 Z2853 54),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5056,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1353,Z5871,Z1353,Z1353⟩,⟨Z2141,Z7255,Z2141,Z2141⟩,Z2958⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5220,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1549 96),Z6352,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z7472,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨Z777,Z5455,Z777,Z777⟩,⟨(R Z1762 u66 66),Z6606,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2429 112),Z7601,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3393⟩,⟨⟨(R u54 Z1113 54),Z5738,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1957,Z6992,Z1957,Z1957⟩,⟨(R Z2676 u115 115),Z7801,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3862⟩⟩,⟨⟨⟨Z262,Z5072,Z262,Z262⟩,⟨(R u75 Z1406 75),Z6046,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2172,Z7277,Z2172,Z2172⟩,Z2989⟩,⟨⟨Z565,Z5263,Z565,Z565⟩,⟨(R u32 Z1582 32),Z6391,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z7497,Z2313,Z2313⟩,Z3156⟩,⟨⟨Z922,Z5501,Z922,Z922⟩,⟨Z1824,Z6672,Z1824,Z1824⟩,⟨(R u112 Z2472 112),Z7620,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3462⟩,⟨⟨(R u71 Z1184 71),Z5772,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2002 u7 7),Z7012,(R Z2002 u7 7),(R Z2002 u7 7)⟩,Z2787,Z4124⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5140,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1456 96),Z6208,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u11 11),Z7413,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨(R u96 Z1644 96),Z6433,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2346,Z7536,Z2346,Z2346⟩,Z3223⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5565,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z6910,Z1865,Z1865⟩,⟨(R u113 Z2508 113),Z7746,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨(R u96 Z1236 96),Z5812,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z7189,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2829,Z4720⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5183,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u89 Z1505 89),Z6321,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2243 48),Z7452,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3066⟩,⟨⟨Z705,Z5388,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z7556,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3262⟩,⟨⟨(R u68 Z1029 68),Z5652,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1919,Z6950,Z1919,Z1919⟩,⟨Z2647,Z7772,Z2647,Z2647⟩,Z3741⟩,⟨⟨Z1321,Z5853,Z1321,Z1321⟩,⟨Z2084,Z7212,Z2084,Z2084⟩,Z2885,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5060,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1378,Z5914,Z1378,Z1378⟩,⟨Z2146,Z7259,Z2146,Z2146⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z508 u73 73),Z5231,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1559 96),Z6364,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z7477,Z2295,Z2295⟩,Z3132⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5474,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1772 3),Z6624,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2433 112),Z7605,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3399⟩,⟨⟨(R Z1142 u85 85),Z5745,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1972,Z6997,Z1972,Z1972⟩,⟨(R u113 Z2718 113),Z7816,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5093,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1425 32),Z6068,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2180,Z7288,Z2180,Z2180⟩,Z2993⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5267,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1602 96),Z6400,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z7522,Z2326,Z2326⟩,Z3165⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5505,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1843 u4 4),Z6696,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2476 112),Z7630,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3512⟩,⟨⟨(R Z1196 u85 85),Z5785,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u71 Z2013 71),Z7016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2807,Z4224⟩⟩,⟨⟨⟨(R u71 Z340 71),Z5144,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u21 Z1474 21),Z6293,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2223,Z7417,Z2223,Z2223⟩,Z3032⟩,⟨⟨(R Z666 u73 73),Z5310,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1648 96),Z6440,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z7540,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3229⟩,⟨⟨(R Z1014 u4 4),Z5582,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6916,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2518 113),Z7751,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3652⟩,⟨⟨(R u96 Z1244 96),Z5819,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z7195,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2836 u115 115),Z4757⟩⟩,⟨⟨⟨(R u71 Z383 71),Z5188,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1520 32),Z6326,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z7457,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3077⟩,⟨⟨Z719,Z5410,Z719,Z719⟩,⟨Z1723,Z6569,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z7566,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1037,Z5703,Z1037,Z1037⟩,⟨Z1924,Z6955,Z1924,Z1924⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7776,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3761⟩,⟨⟨Z1333,Z5859,Z1333,Z1333⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7219,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2892 u118 118),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5064,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u75 Z1394 75),Z5938,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2159,Z7264,Z2159,Z2159⟩,Z2978⟩,⟨⟨(R u75 Z545 75),Z5247,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1574 32),Z6372,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2304,Z7486,Z2304,Z2304⟩,Z3145⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5479,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6640,Z1796,Z1796⟩,⟨(R u112 Z2437 112),Z7610,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z1148,Z5751,Z1148,Z1148⟩,⟨(R Z1976 u118 118),Z7002,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2748 54),Z7827,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3880⟩⟩,⟨⟨⟨Z282,Z5103,Z282,Z282⟩,⟨(R u32 Z1432 32),Z6092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2185,Z7402,Z2185,Z2185⟩,Z2997⟩,⟨⟨Z621,Z5283,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6413,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z7527,Z2334,Z2334⟩,(R u54 Z3176 54)⟩,⟨⟨Z941,Z5537,Z941,Z941⟩,⟨(R u68 Z1848 68),Z6708,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2480 112),Z7735,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3572⟩,⟨⟨(R u32 Z1212 32),Z5794,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u71 Z2018 71),Z7021,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4248⟩⟩,⟨⟨⟨(R u71 (R Z347 u67 67) 71),Z5152,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u21 Z1481 21),Z6309,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u75 Z2228 75),Z7422,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3046 u115 115)⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R u96 Z1652 96),Z6533,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),Z7545,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3235⟩,⟨⟨(R u68 Z1018 68),Z5603,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1900,Z6937,Z1900,Z1900⟩,⟨(R u113 Z2552 113),Z7758,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3658⟩,⟨⟨(R u89 Z1284 89),Z5833,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2061 112),Z7200,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u54 Z2841 54),Z4773⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5197,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1531 32),Z6338,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z7461,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3101⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5415,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6576,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),Z7591,(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5715,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1931,Z6962,Z1931,Z1931⟩,⟨Z2668,Z7781,Z2668,Z2668⟩,Z3829⟩,⟨⟨(R u89 Z1338 89),Z5863,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2130,Z7224,Z2130,Z2130⟩,(R u113 (R u89 Z2928 89) 113),Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5052,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u89 Z1343 89),Z5868,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2138,Z7250,Z2138,Z2138⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z478,Z5217,Z478,Z478⟩,⟨(R u96 Z1546 96),Z6349,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z7468,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3109⟩,⟨⟨(R u75 (R u71 Z761 71) 75),Z5429,(R u75 (R u71 Z761 71) 75),(R u75 (R u71 Z761 71) 75)⟩,⟨Z1759,Z6600,Z1759,Z1759⟩,⟨(R u48 Z2411 48),Z7597,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3337⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5727,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u54 Z1943 54),Z6968,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2673,Z7797,Z2673,Z2673⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5069,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6042,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2169,Z7272,Z2169,Z2169⟩,Z2986⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5260,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z6380,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2310,Z7493,Z2310,Z2310⟩,Z3153⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5493,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z7616,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3456⟩,⟨⟨(R Z1173 u7 7),Z5765,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1989,Z7008,Z1989,Z1989⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z3885⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5127,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1450 96),Z6193,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,Z7408,Z2192,Z2192⟩,Z3009⟩,⟨⟨Z647,Z5298,Z647,Z647⟩,⟨(R u32 Z1636 32),Z6420,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2343,Z7532,Z2343,Z2343⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5557,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1858,Z6907,Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z7741,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩,⟨⟨(R u96 Z1229 96),Z5808,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z7034,Z2024,Z2024⟩,Z2823,Z4636⟩⟩,⟨⟨⟨Z353,Z5173,Z353,Z353⟩,⟨(R u89 Z1499 89),Z6315,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u75 Z2235 75),Z7449,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3054⟩,⟨⟨Z702,Z5381,Z702,Z702⟩,⟨(R u96 Z1657 96),Z6543,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z7551,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3258⟩,⟨⟨(R u68 Z1025 68),Z5643,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1912,Z6944,Z1912,Z1912⟩,⟨Z2628,Z7768,Z2628,Z2628⟩,Z3708⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5848,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z7207,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2865,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5057,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1359,Z5872,Z1359,Z1359⟩,⟨Z2142,Z7256,Z2142,Z2142⟩,Z2959⟩,⟨⟨Z497,Z5221,Z497,Z497⟩,⟨(R u96 Z1556 96),Z6361,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z7473,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5459,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u66 66),Z6608,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2430 112),Z7602,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3394⟩,⟨⟨(R u54 Z1114 54),Z5739,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1963,Z6993,Z1963,Z1963⟩,⟨(R Z2677 u115 115),Z7802,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨Z263,Z5077,Z263,Z263⟩,⟨(R u32 Z1419 32),Z6048,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,Z7279,Z2176,Z2176⟩,Z2990⟩,⟨⟨(R Z588 u11 11),Z5264,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),Z6392,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z7498,Z2314,Z2314⟩,Z3157⟩,⟨⟨Z924,Z5502,Z924,Z924⟩,⟨Z1826,Z6689,Z1826,Z1826⟩,⟨(R u112 Z2473 112),Z7621,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3465⟩,⟨⟨Z1192,Z5778,Z1192,Z1192⟩,⟨Z2006,Z7013,Z2006,Z2006⟩,Z2795,Z4148⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5141,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1457 96),Z6212,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,Z7414,Z2217,Z2217⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z658,Z5306,Z658,Z658⟩,⟨(R u96 Z1645 96),Z6436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2347,Z7537,Z2347,Z2347⟩,Z3224⟩,⟨⟨Z989,Z5579,Z989,Z989⟩,⟨Z1871,Z6913,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z7747,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩,⟨⟨(R u96 Z1238 96),Z5813,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z7192,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2833,Z4732⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5184,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1508,Z6322,Z1508,Z1508⟩,⟨(R u48 Z2247 48),Z7453,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3073⟩,⟨⟨Z706,Z5393,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),Z7561,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3264⟩,⟨⟨Z1030,Z5658,Z1030,Z1030⟩,⟨Z1920,Z6951,Z1920,Z1920⟩,⟨Z2648,Z7773,Z2648,Z2648⟩,Z3758⟩,⟨⟨Z1326,Z5854,Z1326,Z1326⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7214,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R Z2888 u118 118),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5061,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5922,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2153,Z7261,Z2153,Z2153⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5236,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),Z6365,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z7478,Z2300,Z2300⟩,Z3133⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5476,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),Z6628,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2434 112),Z7606,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5746,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1973 u118 118),Z6998,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2719 113),Z7819,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5097,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1426 32),Z6072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2182,Z7291,Z2182,Z2182⟩,Z2994⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5272,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1603 96),Z6409,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,Z7523,Z2327,Z2327⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5506,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1844 u4 4),Z6698,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2477 112),Z7631,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3514⟩,⟨⟨(R u32 Z1206 32),Z5786,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,Z7018,Z2015,Z2015⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4228⟩⟩,⟨⟨⟨(R u71 Z341 71),Z5145,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R u21 Z1475 21),Z6294,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u75 Z2224 75),Z7419,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3035⟩,⟨⟨(R Z667 u73 73),Z5312,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),Z6442,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z7542,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3232⟩,⟨⟨(R Z1015 u4 4),Z5583,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6932,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7752,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3653⟩,⟨⟨(R u96 Z1245 96),Z5828,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z7196,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2838 u115 115),Z4763⟩⟩,⟨⟨⟨(R u71 (R u68 Z385 68) 71),Z5189,(R u71 (R u68 Z385 68) 71),(R u71 (R u68 Z385 68) 71)⟩,⟨(R u32 Z1521 32),Z6328,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z7458,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3078⟩,⟨⟨Z720,Z5411,Z720,Z720⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6570,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),Z7588,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u21 Z1044 21),Z5704,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1925,Z6956,Z1925,Z1925⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7778,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3762⟩,⟨⟨(R u89 Z1335 89),Z5860,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,Z7220,Z2110,Z2110⟩,(R u113 Z2921 113),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5065,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u75 Z1396 75),Z5942,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2162,Z7265,Z2162,Z2162⟩,Z2979⟩,⟨⟨(R u75 Z548 75),Z5253,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z6373,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,Z7487,Z2305,Z2305⟩,Z3146⟩,⟨⟨Z883,Z5480,Z883,Z883⟩,⟨(R Z1812 u115 115),Z6644,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2457 48),Z7611,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨(R u21 Z1149 21),Z5757,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1977,Z7003,Z1977,Z1977⟩,⟨(R u54 Z2749 54),Z7828,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3881⟩⟩,⟨⟨⟨Z283,Z5104,Z283,Z283⟩,⟨(R u96 Z1440 96),Z6096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2186,Z7403,Z2186,Z2186⟩,Z2998⟩,⟨⟨Z622,Z5287,Z622,Z622⟩,⟨(R u96 Z1608 96),Z6414,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z7528,Z2338,Z2338⟩,Z3181⟩,⟨⟨(R u3 Z942 3),Z5540,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1852,Z6710,Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z7737,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3589⟩,⟨⟨(R u32 Z1215 32),Z5798,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u71 Z2019 71),Z7023,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2815,Z4512⟩⟩,⟨⟨⟨(R u71 (R Z348 u67 67) 71),Z5160,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨Z2229,Z7444,Z2229,Z2229⟩,(R Z3047 u115 115)⟩,⟨⟨Z676,Z5371,Z676,Z676⟩,⟨(R u96 Z1653 96),Z6535,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z7546,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3236⟩,⟨⟨Z1019,Z5608,Z1019,Z1019⟩,⟨Z1905,Z6938,Z1905,Z1905⟩,⟨(R u113 Z2556 113),Z7763,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨(R u89 Z1293 89),Z5834,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2064 112),Z7201,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u54 Z2843 54),Z4779⟩⟩,⟨⟨⟨Z459,Z5203,Z459,Z459⟩,⟨(R u32 Z1532 32),Z6342,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z7462,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3103⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5417,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨Z1749,Z6580,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z7593,(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5716,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1932 54),Z6963,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2669,Z7785,Z2669,Z2669⟩,Z3830⟩,⟨⟨(R u89 Z1339 89),Z5864,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2133 u73 73),Z7225,(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R u113 Z2930 113),Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5053,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1347,Z5869,Z1347,Z1347⟩,⟨Z2139,Z7253,Z2139,Z2139⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5218,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1547 96),Z6350,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z7470,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3115⟩,⟨⟨(R u71 Z765 71),Z5430,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1760 u66 66),Z6602,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2427 u175 175),Z7598,(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3339⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5733,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1951,Z6969,Z1951,Z1951⟩,⟨Z2674,Z7799,Z2674,Z2674⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z5070,Z247,Z247⟩,⟨(R u89 Z1401 89),Z6044,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2170,Z7274,Z2170,Z2170⟩,Z2987⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5261,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z6388,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2311,Z7494,Z2311,Z2311⟩,Z3154⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5499,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1820,Z6668,Z1820,Z1820⟩,⟨(R u48 Z2467 48),Z7617,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3458⟩,⟨⟨(R u71 Z1180 71),Z5766,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1991,Z7009,Z1991,Z1991⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z3886⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5138,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1451 96),Z6200,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z7409,Z2201,Z2201⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z652,Z5303,Z652,Z652⟩,⟨(R u32 Z1642 32),Z6424,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2344,Z7533,Z2344,Z2344⟩,Z3211⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5563,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1859 68),Z6908,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2487 112),Z7744,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3615⟩,⟨⟨(R u96 Z1232 96),Z5809,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z7035,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2827,Z4660⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5178,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1502,Z6318,Z1502,Z1502⟩,⟨Z2236,Z7450,Z2236,Z2236⟩,Z3060⟩,⟨⟨Z703,Z5386,Z703,Z703⟩,⟨(R u96 Z1658 96),Z6544,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z7553,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3260⟩,⟨⟨(R u68 Z1027 68),Z5649,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1917,Z6946,Z1917,Z1917⟩,⟨Z2645,Z7769,Z2645,Z2645⟩,Z3710⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5849,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z7208,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2873,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5058,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1360,Z5887,Z1360,Z1360⟩,⟨Z2144,Z7257,Z2144,Z2144⟩,Z2962⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5224,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),Z6362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z7475,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5464,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z7603,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3395⟩,⟨⟨Z1133,Z5743,Z1133,Z1133⟩,⟨Z1968,Z6994,Z1968,Z1968⟩,⟨(R Z2678 u115 115),Z7807,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3864⟩⟩,⟨⟨⟨Z267,Z5083,Z267,Z267⟩,⟨(R u32 Z1420 32),Z6062,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2177,Z7281,Z2177,Z2177⟩,Z2991⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5265,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1600 96),Z6396,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,Z7499,Z2315,Z2315⟩,Z3158⟩,⟨⟨Z927,Z5503,Z927,Z927⟩,⟨Z1839,Z6691,Z1839,Z1839⟩,⟨(R u112 Z2474 112),Z7627,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3467⟩,⟨⟨(R u71 Z1193 71),Z5779,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u71 Z2007 71),Z7014,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2796,Z4172⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5142,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1458 96),Z6218,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z7415,Z2218,Z2218⟩,Z3028⟩,⟨⟨Z660,Z5308,Z660,Z660⟩,⟨(R u96 Z1646 96),Z6437,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z7538,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3225⟩,⟨⟨Z993,Z5580,Z993,Z993⟩,⟨Z1873,Z6914,Z1873,Z1873⟩,⟨(R u113 Z2515 113),Z7748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R u96 Z1241 96),Z5814,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z7193,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2834 u115 115),Z4751⟩⟩,⟨⟨⟨(R u71 (R u68 Z380 68) 71),Z5185,(R u71 (R u68 Z380 68) 71),(R u71 (R u68 Z380 68) 71)⟩,⟨(R u89 Z1511 89),Z6323,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2248 48),Z7454,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3074⟩,⟨⟨Z714,Z5394,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),Z7562,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u68 Z1031 68),Z5679,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1922,Z6952,Z1922,Z1922⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7774,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3759⟩,⟨⟨Z1327,Z5857,Z1327,Z1327⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7217,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2890 u118 118),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5062,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5926,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2156,Z7262,Z2156,Z2156⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5242,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1561 96),Z6367,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,Z7483,Z2301,Z2301⟩,Z3135⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5477,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1783 3),Z6632,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2435 112),Z7608,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5748,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z7000,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2724 113),Z7821,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3878⟩⟩,⟨⟨⟨Z276,Z5100,Z276,Z276⟩,⟨(R u32 Z1430 32),Z6080,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,Z7398,Z2183,Z2183⟩,Z2995⟩,⟨⟨(R u68 Z611 68),Z5280,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1604 96),Z6411,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z7524,Z2332,Z2332⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5507,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1845,Z6700,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z7733,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3536⟩,⟨⟨(R u32 Z1209 32),Z5788,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u71 Z2016 71),Z7019,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4236⟩⟩,⟨⟨⟨(R u71 Z342 71),Z5146,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨Z1476,Z6296,Z1476,Z1476⟩,⟨Z2226,Z7420,Z2226,Z2226⟩,Z3037⟩,⟨⟨(R Z669 u73 73),Z5323,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1650 96),Z6444,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),Z7543,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3233⟩,⟨⟨Z1016,Z5584,Z1016,Z1016⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6933,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2550 113),Z7753,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨(R u96 Z1247 96),Z5831,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z7198,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2839 u115 115),Z4767⟩⟩,⟨⟨⟨(R u71 (R u68 Z386 68) 71),Z5191,(R u71 (R u68 Z386 68) 71),(R u71 (R u68 Z386 68) 71)⟩,⟨(R u32 Z1522 32),Z6334,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z7459,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3080⟩,⟨⟨Z721,Z5413,Z721,Z721⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6571,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2404 48),Z7589,(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5707,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1927 54),Z6958,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2666,Z7779,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u89 Z1336 89),Z5861,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2115,Z7221,Z2115,Z2115⟩,(R u113 Z2924 113),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z5066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1397 89),Z5950,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,Z7266,Z2164,Z2164⟩,Z2983⟩,⟨⟨(R u75 Z557 75),Z5256,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1576 32),Z6375,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,Z7488,Z2306,Z2306⟩,Z3147⟩,⟨⟨Z894,Z5484,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z6648,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z7612,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3452⟩,⟨⟨(R u21 Z1152 21),Z5758,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1978,Z7005,Z1978,Z1978⟩,⟨(R u54 Z2750 54),Z7830,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3882⟩⟩,⟨⟨⟨Z293,Z5110,Z293,Z293⟩,⟨(R u96 Z1444 96),Z6100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2187,Z7404,Z2187,Z2187⟩,Z2999⟩,⟨⟨Z628,Z5288,Z628,Z628⟩,⟨(R u32 Z1628 32),Z6415,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z7529,Z2339,Z2339⟩,(R Z3205 u118 118)⟩,⟨⟨(R u3 Z953 3),Z5541,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u68 Z1854 68),Z6712,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2482 112),Z7738,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3591⟩,⟨⟨(R u32 Z1218 32),Z5803,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u71 Z2021 71),Z7026,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2817,Z4536⟩⟩,⟨⟨⟨(R u71 (R Z349 u67 67) 71),Z5161,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨(R u21 Z1486 21),Z6311,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u75 Z2230 75),Z7445,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3049 u115 115)⟩,⟨⟨Z694,Z5372,Z694,Z694⟩,⟨(R u96 Z1654 96),Z6536,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z7548,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3248⟩,⟨⟨(R u68 Z1021 68),Z5621,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1906,Z6939,Z1906,Z1906⟩,⟨(R u113 Z2557 113),Z7765,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5835,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z7202,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u54 Z2844 54),Z4782⟩⟩,⟨⟨⟨Z471,Z5211,Z471,Z471⟩,⟨(R u32 Z1533 32),Z6344,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z7464,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3104⟩,⟨⟨(R Z747 u11 11),Z5422,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1750,Z6588,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z7594,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3331⟩,⟨⟨Z1095,Z5720,Z1095,Z1095⟩,⟨(R u54 Z1934 54),Z6964,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2670,Z7791,Z2670,Z2670⟩,Z3831⟩,⟨⟨(R u89 Z1340 89),Z5865,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2134 u73 73),Z7226,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R u113 Z2933 113),Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5054,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1350,Z5870,Z1350,Z1350⟩,⟨Z2140,Z7254,Z2140,Z2140⟩,Z2946⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5219,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1548 96),Z6351,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z7471,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3121⟩,⟨⟨(R u75 (R u71 Z767 71) 75),Z5453,(R u75 (R u71 Z767 71) 75),(R u75 (R u71 Z767 71) 75)⟩,⟨(R Z1761 u66 66),Z6604,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2428 112),Z7599,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3392⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5734,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1955,Z6970,Z1955,Z1955⟩,⟨(R Z2675 u115 115),Z7800,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨Z261,Z5071,Z261,Z261⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6045,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2171,Z7276,Z2171,Z2171⟩,Z2988⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5262,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z6389,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z7495,Z2312,Z2312⟩,Z3155⟩,⟨⟨Z920,Z5500,Z920,Z920⟩,⟨Z1821,Z6670,Z1821,Z1821⟩,⟨(R u48 Z2471 48),Z7619,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨Z1181,Z5770,Z1181,Z1181⟩,⟨(R Z2001 u7 7),Z7010,(R Z2001 u7 7),(R Z2001 u7 7)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4024⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5139,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z6202,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z7410,Z2203,Z2203⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z653,Z5304,Z653,Z653⟩,⟨(R u96 Z1643 96),Z6428,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2345,Z7535,Z2345,Z2345⟩,Z3222⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5564,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1860 68),Z6909,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2507 113),Z7745,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R u96 Z1235 96),Z5811,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z7188,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2828,Z4712⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5179,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u89 Z1504 89),Z6320,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2242,Z7451,Z2242,Z2242⟩,Z3061⟩,⟨⟨Z704,Z5387,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z7554,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3261⟩,⟨⟨Z1028,Z5650,Z1028,Z1028⟩,⟨Z1918,Z6949,Z1918,Z1918⟩,⟨Z2646,Z7770,Z2646,Z2646⟩,Z3719⟩,⟨⟨Z1307,Z5852,Z1307,Z1307⟩,⟨Z2083,Z7211,Z2083,Z2083⟩,Z2876,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5059,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1369,Z5895,Z1369,Z1369⟩,⟨Z2145,Z7258,Z2145,Z2145⟩,Z2965⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5230,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1558 96),Z6363,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z7476,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5473,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6620,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z7604,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩,⟨⟨Z1138,Z5744,Z1138,Z1138⟩,⟨(R Z1971 u118 118),Z6995,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2679 u115 115),Z7813,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5091,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1424 32),Z6064,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2179,Z7287,Z2179,Z2179⟩,Z2992⟩,⟨⟨(R Z591 u4 4),Z5266,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1601 96),Z6398,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,Z7500,Z2319,Z2319⟩,(R u54 Z3163 54)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5504,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1840 u4 4),Z6692,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2475 112),Z7628,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3510⟩,⟨⟨(R u71 Z1194 71),Z5784,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u71 Z2010 71),Z7015,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2797,Z4212⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5143,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1466,Z6224,Z1466,Z1466⟩,⟨(R u75 Z2219 75),Z7416,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3031⟩,⟨⟨(R Z665 u73 73),Z5309,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1647 96),Z6439,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z7539,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3228⟩,⟨⟨Z1002,Z5581,Z1002,Z1002⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6915,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2516 113),Z7750,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u96 Z1242 96),Z5816,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z7194,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2835 u115 115),Z4753⟩⟩,⟨⟨⟨(R u71 Z382 71),Z5186,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1516 u85 85),Z6324,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2249 48),Z7455,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3075⟩,⟨⟨Z718,Z5408,Z718,Z718⟩,⟨Z1712,Z6568,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z7563,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u68 Z1034 68),Z5698,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1923,Z6953,Z1923,Z1923⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7775,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3760⟩,⟨⟨(R Z1329 u25 25),Z5858,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7218,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2891,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5063,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u89 Z1390 89),Z5930,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2158,Z7263,Z2158,Z2158⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨(R u75 Z544 75),Z5243,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1573 32),Z6368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2303,Z7484,Z2303,Z2303⟩,Z3140⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5478,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6638,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z7609,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R Z1147 u118 118),Z5750,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1975 u118 118),Z7001,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7822,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3879⟩⟩,⟨⟨⟨Z281,Z5101,Z281,Z281⟩,⟨(R u32 Z1431 32),Z6088,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,Z7401,Z2184,Z2184⟩,Z2996⟩,⟨⟨Z618,Z5281,Z618,Z618⟩,⟨(R u96 Z1605 96),Z6412,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z7525,Z2333,Z2333⟩,(R u54 Z3175 54)⟩,⟨⟨Z936,Z5508,Z936,Z936⟩,⟨Z1847,Z6704,Z1847,Z1847⟩,⟨(R u112 Z2479 112),Z7734,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩,⟨⟨(R u32 Z1210 32),Z5792,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z7020,Z2017,Z2017⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4240⟩⟩,⟨⟨⟨(R u71 Z346 71),Z5147,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u21 Z1480 21),Z6297,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2227,Z7421,Z2227,Z2227⟩,Z3044⟩,⟨⟨(R Z670 u73 73),Z5324,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1651 96),Z6446,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),Z7544,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3234⟩,⟨⟨Z1017,Z5585,Z1017,Z1017⟩,⟨Z1899,Z6936,Z1899,Z1899⟩,⟨(R u113 Z2551 113),Z7755,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨(R u89 Z1281 89),Z5832,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),Z7199,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2840,Z4769⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5192,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1523 32),Z6336,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z7460,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3100⟩,⟨⟨Z723,Z5414,Z723,Z723⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6572,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),Z7590,(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5712,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1930 54),Z6961,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2667,Z7780,Z2667,Z2667⟩,Z3764⟩,⟨⟨(R u89 Z1337 89),Z5862,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2121,Z7223,Z2121,Z2121⟩,(R u113 Z2927 113),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5067,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5951,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2166,Z7268,Z2166,Z2166⟩,Z2984⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5258,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z6376,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2307,Z7491,Z2307,Z2307⟩,Z3151⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5486,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6652,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z7614,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3454⟩,⟨⟨(R u21 Z1161 21),Z5759,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1980,Z7006,Z1980,Z1980⟩,⟨(R u54 Z2754 54),Z7851,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3883⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5116,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1445 96),Z6174,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2188,Z7405,Z2188,Z2188⟩,Z3005⟩,⟨⟨Z634,Z5290,Z634,Z634⟩,⟨(R u32 Z1629 32),Z6416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,Z7530,Z2340,Z2340⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5549,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1856,Z6903,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z7739,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3595⟩,⟨⟨(R u32 Z1219 32),Z5805,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u71 Z2022 71),Z7031,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2821,Z4556⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),Z5163,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R Z1489 u25 25),Z6312,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u75 Z2231 75),Z7446,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3051 u115 115)⟩,⟨⟨Z695,Z5373,Z695,Z695⟩,⟨(R u96 Z1655 96),Z6540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z7549,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3250⟩,⟨⟨Z1022,Z5622,Z1022,Z1022⟩,⟨Z1907,Z6940,Z1907,Z1907⟩,⟨(R u113 Z2558 113),Z7766,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3686⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z5836,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2070 112),Z7205,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u54 Z2852 54),Z4783⟩⟩,⟨⟨⟨Z472,Z5212,Z472,Z472⟩,⟨(R u32 Z1534 32),Z6346,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z7465,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3105⟩,⟨⟨(R Z748 u7 7),Z5423,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1752,Z6592,Z1752,Z1752⟩,⟨(R u48 Z2409 48),Z7595,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3333⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5721,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u54 Z1936 54),Z6965,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2671,Z7792,Z2671,Z2671⟩,Z3832⟩,⟨⟨(R u89 Z1341 89),Z5866,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2135 u73 73),Z7248,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u113 (R u89 Z2934 89) 113),Z4935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29972 ok29972)
