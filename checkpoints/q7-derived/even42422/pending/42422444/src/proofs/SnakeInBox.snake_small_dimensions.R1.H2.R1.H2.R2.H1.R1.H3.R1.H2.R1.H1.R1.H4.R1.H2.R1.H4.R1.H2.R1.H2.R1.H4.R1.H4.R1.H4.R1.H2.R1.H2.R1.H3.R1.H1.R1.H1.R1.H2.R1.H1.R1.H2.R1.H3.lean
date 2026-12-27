import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28600 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 127552006717490) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 891820483057057812) (lf 64324987297813) (lf 64324987297813)) (lf 16846119123) (lf 3359023)) (node (node (lf 927828394321764490) (lf 1098953083654127624) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 7453367395972985421850) (lf 12685107373) (lf 12685107373)) (lf 137454927306954) (lf 3178857)) (node (node (lf 10478020867438799962124) (lf 909804095509250060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535120453701) (lf 945866977925742628) (lf 44535120453701) (lf 44535120453701)) (lf 1117027413064843444) (lf 981874339434151964)) (node (node (lf 3020201997) (lf 1125977980355887118) (lf 3020201997) (lf 3020201997)) (node (lf 5436465169) (lf 1044946171204288562) (lf 5436465169) (lf 5436465169)) (lf 140204511772862) (lf 1144052854756982908))) (node (node (node (lf 92918464454789) (lf 6124949611188743929864) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802505322663) (lf 1044946171204288532) (lf 135802505322663) (lf 135802505322663)) (lf 1745053) (lf 3408193)) (node (node (lf 221205) (lf 639588114242846732) (lf 221205) (lf 221205)) (node (lf 12819325103) (lf 8560235090792355086362) (lf 12819325103) (lf 12819325103)) (lf 1648379043718479918) (lf 3482023)) (node (node (lf 1315079681447624741) (lf 9002920912068589207564) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 1126034055449444388) (lf 181424653697099) (lf 181424653697099)) (lf 139654621749462) (lf 918841537910636588)) (node (node (lf 7449600047) (lf 9002956941965119864846) (lf 7449600047) (lf 7449600047)) (node (lf 120410953392339) (lf 1126030756914511922) (lf 120410953392339) (lf 120410953392339)) (lf 3211529) (lf 9297942734051098345516))) (node (node (node (lf 10403045515) (lf 891787497707831304) (lf 10403045515) (lf 10403045515)) (node (lf 12416622745) (lf 1126034055449444372) (lf 12416622745) (lf 12416622745)) (lf 1876131) (lf 3424585)) (node (node (lf 12282224793) (lf 891789696731086860) (lf 12282224793) (lf 12282224793)) (node (lf 1614019) (lf 891803990382395428) (lf 1614019) (lf 1614019)) (lf 111225898279995991730552880) (lf 3375485)) (node (node (lf 26940786663461) (lf 1098956382188765198) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996941) (lf 9076680881059448520742) (lf 5167996941) (lf 5167996941)) (lf 69827377979451) (lf 954862087988478004)) (node (node (lf 3288719377) (lf 1098962979258581012) (lf 3288719377) (lf 3288719377)) (node (lf 16443416787) (lf 8560199086184591867974) (lf 16443416787) (lf 16443416787)) (lf 3424537) (lf 78073983025166))) (node (node (node (lf 7526974222789667537028) (lf 882780298319003656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001528610971) (lf 7453232287984164061210) (lf 138001528610971) (lf 138001528610971)) (lf 136905372803301) (lf 3539287)) (node (node (lf 32437673631771) (lf 76969169682444) (lf 32437673631771) (lf 32437673631771)) (node (lf 7822338331541218279556) (lf 137447141163044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727329415253) (lf 756694357796782104)) (node (node (lf 101716168335497) (lf 1044913185855143950) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104534031) (lf 891820483057057842) (lf 52232104534031) (lf 52232104534031)) (lf 1135045110511911098) (lf 954875282128011340)) (node (node (lf 63225610018867) (lf 891803990382395412) (lf 63225610018867) (lf 63225610018867)) (node (lf 5973401685) (lf 9076897073632771997770) (lf 5973401685) (lf 5973401685)) (lf 3260709) (lf 115454224138273)))) (node (node (node (node (lf 106663500660868) (lf 945863679390810145) (lf 106663500660868) (lf 106663500660868)) (node (lf 16376070325) (lf 1071964470836232212) (lf 16376070325) (lf 16376070325)) (lf 16846119067) (lf 3326259)) (node (node (lf 1187857) (lf 8781532959386884407304) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 9002893898167406329882) (lf 16980091061) (lf 16980091061)) (lf 8389238829) (lf 3178861)) (node (node (lf 12684861581) (lf 1098955282677383180) (lf 12684861581) (lf 12684861581)) (node (lf 57729259986953) (lf 1107996566926999588) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 810737553727979550)) (node (node (lf 3020201997) (lf 8781532962685419290638) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 1126010965704917042) (lf 7583965201) (lf 7583965201)) (lf 1056893) (lf 6346382606463792283672))) (node (node (node (lf 92919001391241) (lf 639585915219591176) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655861) (lf 1126010965704917012) (lf 3825655861) (lf 3825655861)) (lf 1135026967093543068) (lf 3522881)) (node (node (lf 679963) (lf 7231763265011608305676) (lf 679963) (lf 679963)) (node (lf 17114325175) (lf 9224317877447106904090) (lf 17114325175) (lf 17114325175)) (lf 140203907735727) (lf 3309941)) (node (node (lf 1315079681447624741) (lf 9002956940865608237068) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410282221707) (lf 909818389160411174) (lf 120410282221707) (lf 120410282221707)) (lf 2039929) (lf 981879287706239020)) (node (node (lf 97318524477583) (lf 9076897040647423164430) (lf 97318524477583) (lf 97318524477583)) (node (lf 119861130453186) (lf 7748524331441874059332) (lf 119861130453186) (lf 119861130453186)) (lf 3244301) (lf 7822347323339725979692))) (node (node (node (lf 24740957921293) (lf 1098953083653881864) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 882790193923653658) (lf 16711622809) (lf 16711622809)) (lf 16443580645) (lf 3244363)) (node (node (lf 12215107736) (lf 1098955282677137420) (lf 12215107736) (lf 12215107736)) (node (lf 1613893) (lf 1071947978161569828) (lf 1613893) (lf 1613893)) (lf 16175136944) (lf 3506557)) (node (node (lf 26940786663433) (lf 693632411296284686) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 7748542329347709157414) (lf 13758980293) (lf 13758980293)) (lf 69827243696187) (lf 1116991674574110772)) (node (node (lf 7583703057) (lf 3355738132) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 8781596043866528170054) (lf 1761367) (lf 1761367)) (lf 3440925) (lf 84665751052314))) (node (node (node (lf 43432789811215) (lf 1107960283042971656) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705688218) (lf 9076545766473557393434) (lf 137451705688218) (lf 137451705688218)) (lf 136904835899561) (lf 3375457)) (node (node (lf 3959676955) (lf 945832893064970252) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 1044942872669356068) (lf 1630279) (lf 1630279)) (lf 68727597867061) (lf 878304192119652376)) (node (node (lf 1044931881915957384) (lf 747675606824828942) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929432590) (lf 1071964470836232242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566525) (lf 1135019267223158860)) (node (node (lf 3959873587) (lf 1098969576328445972) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 9224416987425234813010) (lf 5973385241) (lf 5973385241)) (lf 3211559) (lf 91268122558502)))) (node (node (node (node (lf 107761535877253) (lf 945866977925742625) (lf 107761535877253) (lf 107761535877253)) (node (lf 34638307680295) (lf 909835981346619412) (lf 34638307680295) (lf 34638307680295)) (lf 138003407790235) (lf 3359035)) (node (node (lf 82209907429036952849055752) (lf 8560181037701221892104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 7748524308352129875994) (lf 1564735) (lf 1564735)) (lf 200119438377004) (lf 3211631)) (node (node (lf 10671579279) (lf 8781532961585907662860) (lf 10671579279) (lf 10671579279)) (node (lf 128106595147973) (lf 1098993765584617508) (lf 128106595147973) (lf 128106595147973)) (lf 69826975031351) (lf 810740302842593320)) (node (node (lf 1433647) (lf 7748524301755060109326) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 1108000964973576242) (lf 63228026200147) (lf 63228026200147)) (lf 3219847) (lf 6641602571436743295004))) (node (node (node (lf 756688309946753156) (lf 7748272096877392019464) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825639449) (lf 1108000964973576212) (lf 3825639449) (lf 3825639449)) (lf 6376054863) (lf 3227973)) (node (node (lf 3556974613) (lf 9002650696090946486284) (lf 3556974613) (lf 3556974613)) (node (lf 96718788214909369626001440) (lf 9224416956638909235226) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1144046262788374702) (lf 3309943)) (node (node (lf 161631833489447) (lf 693632409685622798) (lf 161631833489447) (lf 161631833489447)) (node (lf 8634004080183119200394) (lf 1098969576328544294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 113643749955258445950812216) (lf 810743601377476654)) (node (node (lf 131404458746023) (lf 747682203089190932) (lf 131404458746023) (lf 131404458746023)) (node (lf 46734814781461) (lf 9224281871739832057924) (lf 46734814781461) (lf 46734814781461)) (lf 3244303) (lf 9150485879449511854132))) (node (node (node (lf 1207006484530069517) (lf 7231817306008113594376) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8254890043) (lf 1044919782924910618) (lf 8254890043) (lf 8254890043)) (lf 1908841) (lf 3293523)) (node (node (lf 1253401) (lf 693631311784656908) (lf 1253401) (lf 1253401)) (node (lf 178126521434181) (lf 107756703334436) (lf 178126521434181) (lf 178126521434181)) (lf 7852679219) (lf 734170311808974864)) (node (node (lf 57727649128485) (lf 9002704740385986658318) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713499443340) (lf 9002956955159259398182) (lf 112713499443340) (lf 112713499443340)) (lf 13946297033705831219258) (lf 918836589504331834)) (node (node (lf 16174686383) (lf 115454224138260) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 9003083073541012045894) (lf 65426781003847) (lf 65426781003847)) (lf 3359007) (lf 1107970178647597082))) (node (node (node (lf 1216014783430656015) (lf 7748380183268449107976) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124061) (lf 909811792090644506) (lf 4094124061) (lf 4094124061)) (lf 136904835670185) (lf 3514795)) (node (node (lf 837756402579759242) (lf 747674507313201164) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 179225630408775) (lf 1126007667169984548) (lf 179225630408775) (lf 179225630408775)) (lf 13724936101522781667380) (lf 1134996726496591896)) (node (node (lf 163831125229612) (lf 882783596854001678) (lf 163831125229612) (lf 163831125229612)) (node (lf 131405532684431) (lf 909835981346619442) (lf 131405532684431) (lf 131405532684431)) (lf 139105000128700) (lf 1117009266760155220)) (node (node (lf 11289920815357227335731) (lf 108856349179924) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 67626341195859) (lf 9224471030620763357266) (lf 67626341195859) (lf 67626341195859)) (lf 3424553) (lf 1071947979437228070)))) (node (node (node (node (lf 40134926082057) (lf 1108000964973576225) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639143) (lf 1098987168514752532) (lf 12416639143) (lf 12416639143)) (lf 2072795) (lf 3506491)) (node (node (lf 792713258540826760) (lf 8781596009781667708936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8523341883) (lf 9076689881661633511450) (lf 8523341883) (lf 8523341883)) (lf 62129856700463) (lf 3342703)) (node (node (lf 270361) (lf 8781541968785162420236) (lf 270361) (lf 270361)) (node (lf 110514207752328) (lf 1126027458379579428) (lf 110514207752328) (lf 110514207752328)) (lf 13798732086116386258998) (lf 810742501865848876)) (node (node (lf 4228243495) (lf 9076707889463073259534) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1108013059601662002) (lf 6107619411) (lf 6107619411)) (lf 3482023) (lf 7527046288075924013086))) (node (node (node (lf 900812294652559497) (lf 74769206771720) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639145) (lf 1099009158747635732) (lf 12416639145) (lf 12416639145)) (lf 12987084340326780502048) (lf 3211591)) (node (node (lf 29139004497941) (lf 76968230027276) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548473) (lf 9224470999834437779482) (lf 1548473) (lf 1548473)) (lf 1974385) (lf 3219847)) (node (node (lf 95668787273890) (lf 882783596853755918) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535388921925) (lf 7748515307749944885286) (lf 44535388921925) (lf 44535388921925)) (lf 136905708339384) (lf 819754099167117364)) (node (node (lf 1071961176731410574) (lf 909811792090447892) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 8781695121958818873412) (lf 64327135043605) (lf 64327135043605)) (lf 3490065) (lf 945830697196208136))) (node (node (node (lf 112709673787525) (lf 8781343808202534502408) (lf 112709673787525) (lf 112709673787525)) (node (lf 8254873651) (lf 1125984577425539098) (lf 8254873651) (lf 8254873651)) (lf 1621361844068098120) (lf 3490133)) (node (node (lf 84628054252200188107194376) (lf 7748326142271943819276) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125908377215173) (lf 127550328553508) (lf 125908377215173) (lf 125908377215173)) (lf 8255332435) (lf 837759150552727568)) (node (node (lf 89464347826477860678582280) (lf 78068681310222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 52232104534087) (lf 9003083055948826001446) (lf 52232104534087) (lf 52232104534087)) (lf 140204578791643) (lf 1080966176089964602)) (node (node (lf 16174686377) (lf 135247849357332) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 9076743951245441122378) (lf 14430134471) (lf 14430134471)) (lf 3522847) (lf 107756703219745))) (node (node (node (lf 113811198713999) (lf 909801896485994504) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 1098962979258777626) (lf 4094009373) (lf 4094009373)) (lf 1117020815994978472) (lf 3228003)) (node (node (lf 1286173) (lf 8781397853597086302220) (lf 1286173) (lf 1286173)) (node (lf 113263121064130) (lf 1071965570347876388) (lf 113263121064130) (lf 113263121064130)) (lf 139104664461525) (lf 819744752848519196)) (node (node (lf 1417261) (lf 1044913185855258638) (lf 1417261) (lf 1417261)) (node (lf 130855776862350) (lf 1098987168514752562) (lf 130855776862350) (lf 130855776862350)) (lf 69826975227967) (lf 1135026963804553306)) (node (node (lf 64324987412517) (lf 130849266090004) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 9224480056511715786868) (lf 67626072694811) (lf 67626072694811)) (lf 3244331) (lf 108860308766770))))) (node (node (node (node (node (lf 1335429) (lf 130849266090017) (lf 1335429) (lf 1335429)) (node (lf 93089501971846011145191444) (lf 909834881834975252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14698569883) (lf 3457327)) (node (node (lf 927837190414786698) (lf 1107960283043086344) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107357) (lf 7748515301152875118618) (lf 12685107357) (lf 12685107357)) (lf 8389533773) (lf 3211625)) (node (node (lf 10478020867438799912972) (lf 945832893065084940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 48933166964805) (lf 1044946171204288548) (lf 48933166964805) (lf 48933166964805)) (lf 1135041811574325428) (lf 1116982328255512604)) (node (node (lf 368677) (lf 7305793436785970806798) (lf 368677) (lf 368677)) (node (lf 5436448841) (lf 1071967769371164722) (lf 5436448841) (lf 5436448841)) (lf 140204511707326) (lf 6862963493724590800912))) (node (node (node (lf 110510650499205) (lf 630578717978099720) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577388711) (lf 1071967769371164692) (lf 16577388711) (lf 16577388711)) (lf 2072781) (lf 3440961)) (node (node (lf 417813) (lf 5682236762817187397644) (lf 417813) (lf 417813)) (node (lf 12819325087) (lf 8781596019677272358938) (lf 12819325087) (lf 12819325087)) (lf 1648386740299874350) (lf 3178869)) (node (node (lf 160531650773029) (lf 9224281840953506480140) (lf 160531650773029) (lf 160531650773029)) (node (lf 181425459003467) (lf 1126035154961088548) (lf 181425459003467) (lf 181425459003467)) (lf 139654621749430) (lf 927836092177694764)) (node (node (lf 7449468943) (lf 9076743918260092289038) (lf 7449468943) (lf 7449468943)) (node (lf 981902380739748034) (lf 1108019656671526962) (lf 981902380739748034) (lf 981902380739748034)) (lf 3293449) (lf 7822230229749414133804))) (node (node (node (lf 13624270987) (lf 909801896485748744) (lf 13624270987) (lf 13624270987)) (node (lf 16711622837) (lf 1126035154961088532) (lf 16711622837) (lf 16711622837)) (lf 1925315) (lf 3457353)) (node (node (lf 14429708441) (lf 909804095509004300) (lf 14429708441) (lf 14429708441)) (node (lf 1630403) (lf 909818389160312868) (lf 1630403) (lf 1630403)) (lf 16175186152) (lf 3391869)) (node (node (lf 31338833174565) (lf 1107963581577723918) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448837) (lf 7748524314949199642662) (lf 5436448837) (lf 5436448837)) (lf 68727732068411) (lf 963869287243235380)) (node (node (lf 7583703087) (lf 1107970178647539732) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 8781560015069509140550) (lf 134704470319301) (lf 134704470319301)) (lf 3522841) (lf 2416189460))) (node (node (node (lf 7527046280383705464964) (lf 891787497707962376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104466222637210) (lf 7748380193164053757978) (lf 104466222637210) (lf 104466222637210)) (lf 132506789388489) (lf 3359067)) (node (node (lf 50029859676187) (lf 882782497342259212) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412634141899923931268) (lf 891820483057057828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329415221) (lf 774708756306296856)) (node (node (lf 128105521160359) (lf 1098956382188896270) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556239) (lf 909834881834975282) (lf 61028197556239) (lf 61028197556239)) (lf 1144052309766652090) (lf 981896879892283468)) (node (node (lf 3959857203) (lf 909818389160312852) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 9224471026222716846154) (lf 5973401673) (lf 5973401673)) (lf 3309861) (lf 115457378631716)))) (node (node (node (node (lf 9463472261) (lf 945863682545041476) (lf 9463472261) (lf 9463472261)) (node (lf 16376103093) (lf 1098986069003108372) (lf 16376103093) (lf 16376103093)) (lf 138003407855819) (lf 3391797)) (node (node (lf 9346855575561) (lf 9002893888271801679880) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 9076680874462378754074) (lf 12684992669) (lf 12684992669)) (lf 200119438671948) (lf 3244397)) (node (node (lf 1302559) (lf 1107962482066341900) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 1126010965704917028) (lf 57729259970569) (lf 57729259970569)) (lf 66528440148023) (lf 837759151492251678)) (node (node (lf 12617908397) (lf 9002893891570336563214) (lf 12617908397) (lf 12617908397)) (node (lf 1728595) (lf 1044950569250865202) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 6641602569237720039448))) (node (node (node (lf 110511187435657) (lf 5682236760618164142088) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655849) (lf 1044950569250865172) (lf 3825655849) (lf 3825655849)) (lf 6376087639) (lf 3547567)) (node (node (lf 679987) (lf 7305550241306580729868) (lf 679987) (lf 679987)) (node (lf 12819226783) (lf 8781695098869074690074) (lf 12819226783) (lf 12819226783)) (lf 132507191861423) (lf 3211639)) (node (node (lf 1368103) (lf 9076743917160580661260) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 945847186716246054) (lf 129207314800843) (lf 129207314800843)) (lf 66528440393833) (lf 1080958479508570156)) (node (node (lf 131403519221927) (lf 9224470993237368012814) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8781541999571487998020) (lf 1744981) (lf 1744981)) (lf 3293453) (lf 8855364991469339918380))) (node (node (node (lf 42333143965709) (lf 1125974681820758024) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 891797393312612378) (lf 1531963) (lf 1531963)) (lf 15638241477) (lf 3293515)) (node (node (lf 14362591384) (lf 1125976880844013580) (lf 14362591384) (lf 14362591384)) (node (lf 46734412161093) (lf 1098969576328445988) (lf 46734412161093) (lf 46734412161093)) (lf 7986913395) (lf 3359103)) (node (node (lf 31338833174537) (lf 7231817309306648477710) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 9224281855247157641254) (lf 112713566560397) (lf 112713566560397)) (lf 69827243499579) (lf 1135006073083625524)) (node (node (lf 11879702701) (lf 107756703219732) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254355) (lf 9002956972751445442630) (lf 65426915254355) (lf 65426915254355)) (lf 3473693) (lf 84671052791834))) (node (node (node (lf 43433863553039) (lf 1125974681820889096) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548349) (lf 9224119719063502241818) (lf 1548349) (lf 1548349)) (lf 136905372803273) (lf 3408225)) (node (node (lf 6107160603) (lf 1044912086343516172) (lf 6107160603) (lf 6107160603)) (node (lf 47834058006599) (lf 1071964470836232228) (lf 47834058006599) (lf 47834058006599)) (lf 68727329169461) (lf 918823944382414872)) (node (node (lf 1044936279962468488) (lf 7231871352502177021966) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 1098986069003108402) (lf 131405532717255) (lf 131405532717255)) (lf 14020102025499227619388) (lf 1144026466477916236)) (node (node (lf 63225878470707) (lf 1107976775717404692) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901657) (lf 9076870056433054236754) (lf 8120901657) (lf 8120901657)) (lf 3227943) (lf 882796790993436705)))) (node (node (node (node (lf 1122313) (lf 945866981079924810) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 945864778902454292) (lf 65424633258023) (lf 65424633258023)) (lf 1126020317460381850) (lf 3391803)) (node (node (lf 79724190736521) (lf 8781541966586139164680) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 8560181047596826542106) (lf 4228341815) (lf 4228341815)) (lf 1957999) (lf 3244399)) (node (node (lf 104464276209806) (lf 9002893890470824935436) (lf 104464276209806) (lf 104464276209806)) (node (lf 110514274869385) (lf 1108000964973576228) (lf 110514274869385) (lf 110514274869385)) (lf 13798732086666477846614) (lf 837761900606865448)) (node (node (lf 3288719399) (lf 8560181040999756775438) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1126015363751493682) (lf 6107603027) (lf 6107603027)) (lf 3252619) (lf 7527046286976412385308))) (node (node (node (lf 900803498022609028) (lf 9002650693891923230728) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825541145) (lf 1126015363751493652) (lf 3825541145) (lf 3825541145)) (lf 6376054815) (lf 3293509)) (node (node (lf 3557007381) (lf 9076437672385918910476) (lf 3557007381) (lf 3557007381)) (node (lf 1564861) (lf 9003083049351756234778) (lf 1564861) (lf 1564861)) (lf 1080995317913600174) (lf 3408249)) (node (node (lf 161631833538599) (lf 78067741655054) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634058123378647646346) (lf 1107976775717503014) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 113643749955257345633878072) (lf 918829992434565166)) (node (node (lf 131403384938639) (lf 84665750994964) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 8781596042767016542276) (lf 64327135158293) (lf 64327135158293)) (lf 3293455) (lf 9150548929844295155764))) (node (node (node (lf 1207006484530167821) (lf 7305604282303086018568) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4228341787) (lf 1071941381091786778) (lf 4228341787) (lf 4228341787)) (lf 66528037642313) (lf 3391829)) (node (node (lf 10330573015638421438472) (lf 7231817308207136849932) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 178126521466949) (lf 108856349179940) (lf 178126521466949) (lf 178126521466949)) (lf 8255365235) (lf 756694357259911184)) (node (node (lf 31338833158153) (lf 9076491716680959082510) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 9076743931454231822374) (lf 1695823) (lf 1695823)) (lf 13946306040905085960250) (lf 954865386523361338)) (node (node (lf 11879686289) (lf 127550328438804) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 9224480031222948347974) (lf 65427317907527) (lf 65427317907527)) (lf 3408159) (lf 1107970179386490906))) (node (node (node (lf 1216014783430770703) (lf 8781397851398063046664) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107771) (lf 945840589646479386) (lf 8389107771) (lf 8389107771)) (lf 1117024664621449416) (lf 3539297)) (node (node (lf 981871590655615114) (lf 7231871351402665394188) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 179226167279687) (lf 909835981346619428) (lf 179226167279687) (lf 179226167279687)) (lf 139104933028021) (lf 756694358065217564)) (node (node (lf 19998818348) (lf 891790796242960398) (lf 19998818348) (lf 19998818348)) (node (lf 130855776895174) (lf 945864778902454322) (lf 130855776895174) (lf 130855776895174)) (lf 2089087) (lf 1135023665269669972)) (node (node (lf 1482805) (lf 111055640870932) (lf 1482805) (lf 1482805)) (node (lf 67626341195851) (lf 9224480037820018114642) (lf 67626341195851) (lf 67626341195851)) (lf 3522857) (lf 107756703334433)))) (node (node (node (node (lf 1188989886728896521) (lf 1108000965712068690) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 135802102669479) (lf 1107994367903711252) (lf 135802102669479) (lf 135802102669479)) (lf 1794205) (lf 3522875)) (node (node (lf 79724123619464) (lf 9224317867551502254088) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228309039) (lf 9224263834251578359834) (lf 4228309039) (lf 4228309039)) (lf 69826438094895) (lf 3375473)) (node (node (lf 270353) (lf 9002902897670079692812) (lf 270353) (lf 270353)) (node (lf 127556839309448) (lf 1108016358136594468) (lf 127556839309448) (lf 127556839309448)) (lf 140204444672215) (lf 837764099630121004)) (node (node (lf 3154436111) (lf 9224281842053018107918) (lf 3154436111) (lf 3154436111)) (node (lf 7718232147) (lf 1126027458379579442) (lf 7718232147) (lf 7718232147)) (lf 3514795) (lf 7822194193255813709854))) (node (node (node (lf 9597722763) (lf 747672307484491784) (lf 9597722763) (lf 9597722763)) (node (lf 12416639129) (lf 1108016358136594452) (lf 12416639129) (lf 12416639129)) (lf 2900082) (lf 3227975)) (node (node (lf 46731190542357) (lf 747674506507747340) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548465) (lf 9224480007033692536858) (lf 1548465) (lf 1548465)) (lf 7584211049) (lf 3244411)) (node (node (lf 100066833784994) (lf 891790796242714638) (lf 100066833784994) (lf 100066833784994)) (node (lf 5436448843) (lf 8560172046994641551398) (lf 5436448843) (lf 5436448843)) (lf 136905574121656) (lf 837768497676632116)) (node (node (lf 1071961176664227982) (lf 945840589646282772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623764) (lf 9224471022924181962820) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522833) (lf 76969169657868))) (node (node (node (lf 112711552868493) (lf 9224065665972369047560) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873627) (lf 747682203894595610) (lf 8254873627) (lf 8254873627)) (lf 1621361844068098088) (lf 3539285)) (node (node (lf 12416393353) (lf 9076491715581447454732) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 130849266090020) (lf 117111747289221) (lf 117111747289221)) (lf 8255332403) (lf 918823943845543952)) (node (node (lf 89464347826477860678565896) (lf 882783596853886990) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197556295) (lf 9076897053841562697766) (lf 61028197556295) (lf 61028197556295)) (lf 1144052860663447770) (lf 1135009371618508858)) (node (node (lf 16174686353) (lf 137447141048340) (lf 16174686353) (lf 16174686353)) (node (lf 16577650899) (lf 9224317903835385970762) (lf 16577650899) (lf 16577650899)) (lf 3178789) (lf 107760797122596))) (node (node (node (lf 113811198697611) (lf 945830694041829384) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107757) (lf 1107970178647736346) (lf 8389107757) (lf 8389107757)) (lf 16846282987) (lf 3260771)) (node (node (lf 15944730714125) (lf 9224119711366920847372) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661167575234) (lf 1098987168514752548) (lf 117661167575234) (lf 117661167575234)) (lf 1135043461982748884) (lf 837759151358033948)) (node (node (lf 3288703013) (lf 1071934784022134798) (lf 3288703013) (lf 3288703013)) (node (lf 1071970524325265550) (lf 1107994367903711282) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 115457138711704186097745982) (lf 1144034163059310682)) (node (node (lf 64324987412501) (lf 134148203626516) (lf 64324987412501) (lf 64324987412501)) (lf 67626072629275) (lf 3260715) (lf 111055640870945))))) (node (node (node (node (node (lf 1335435) (lf 130850541649970) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 945863679390810132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16846119115) (lf 3277107)) (node (node (lf 927837191354318991) (lf 1125974681821003784) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 8560172040397571784730) (lf 12685058221) (lf 12685058221)) (lf 8389533741) (lf 3309929)) (node (node (lf 103914386186381) (lf 1044912086343630860) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 1071967769371164708) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 1134996726765027356)) (node (node (lf 499757) (lf 7453367389375915655182) (lf 499757) (lf 499757)) (node (lf 7583965257) (lf 1098989367538040882) (lf 7583965257) (lf 7583965257)) (lf 140204243271870) (lf 7527046280379342618640))) (node (node (node (lf 92919001325701) (lf 7748263089678137262088) (lf 92919001325701) (lf 92919001325701)) (node (lf 1107989974287311014) (lf 1098989367538040852) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1679517) (lf 3473729)) (node (node (lf 679957) (lf 639588115316588556) (lf 679957) (lf 679957)) (node (lf 17114325179) (lf 9002956948562189631514) (lf 17114325179) (lf 17114325179)) (lf 140203907735787) (lf 3195253)) (node (node (lf 160532187643941) (lf 8560235083095773691916) (lf 160532187643941) (lf 160532187643941)) (node (lf 181425459019851) (lf 882796790993535014) (lf 181425459019851) (lf 181425459019851)) (lf 136356019486902) (lf 954857689941966892)) (node (node (lf 61026049777679) (lf 9224317870850037137422) (lf 61026049777679) (lf 61026049777679)) (node (lf 117661972979906) (lf 1126034055449444402) (lf 117661972979906) (lf 117661972979906)) (lf 3326217) (lf 7527109346167288709164))) (node (node (node (lf 13624369291) (lf 945830694041583624) (lf 13624369291) (lf 13624369291)) (node (lf 12416524441) (lf 747682203089272858) (lf 12416524441) (lf 12416524441)) (lf 1925283) (lf 3162443)) (node (node (lf 14429905049) (lf 945832893064839180) (lf 14429905049) (lf 14429905049)) (node (lf 1663171) (lf 945847186716147748) (lf 1663171) (lf 1663171)) (lf 16175186096) (lf 3416479)) (node (node (lf 22542605918217) (lf 1125977980355641358) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448781) (lf 8781541983078813581350) (lf 5436448781) (lf 5436448781)) (lf 68727731871803) (lf 981883685752750132)) (node (node (lf 3288703017) (lf 1125984577425457172) (lf 3288703017) (lf 3288703017)) (node (lf 16443416773) (lf 9002920943954426413126) (lf 16443416773) (lf 16443416773)) (lf 3375389) (lf 3355713556))) (node (node (node (lf 7527046286980775231620) (lf 945830694041714696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 137451705696443) (lf 8560036932408750424090) (lf 137451705696443) (lf 137451705696443)) (lf 132506789388457) (lf 3539291)) (node (node (lf 3959660571) (lf 891789696731217932) (lf 3959660571) (lf 3959660571)) (node (lf 8412670170696942895236) (lf 909834881834975268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 64329148440629) (lf 810737553325326360)) (node (node (lf 128104447402121) (lf 1107963581577854990) (lf 128104447402121) (lf 128104447402121)) (node (lf 61029271330887) (lf 945863679390810162) (lf 61029271330887) (lf 61029271330887)) (lf 2072701) (lf 1080976071694614604)) (node (node (lf 63225878454323) (lf 945847186716147732) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973385289) (lf 9224480033421971603530) (lf 5973385289) (lf 5973385289)) (lf 3326245) (lf 127550328438817)))) (node (node (node (node (lf 13221568645) (lf 945864778902454305) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1107993268392067092) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 3424565)) (node (node (lf 82209907429036952849072140) (lf 7453376393276635529224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091053) (lf 9224254827052323602458) (lf 16980091053) (lf 16980091053)) (lf 200119438671916) (lf 3309933)) (node (node (lf 52228882915343) (lf 1125976880844259340) (lf 52228882915343) (lf 52228882915343)) (node (lf 99135164195684672269221896) (lf 1044950569250865188) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826975260759) (lf 981874339568369694)) (node (node (lf 11812577420) (lf 9076680867865308987406) (lf 11812577420) (lf 11812577420)) (node (lf 50033618231379) (lf 1071972167417741362) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 7822194189957278826520))) (node (node (node (lf 110512261177481) (lf 639585916293333000) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639543) (lf 1071972167417741332) (lf 8120639543) (lf 8120639543)) (lf 6376087631) (lf 3178821)) (node (node (lf 1234031381231910932) (lf 7453124193896525578252) (lf 1234031381231910932) (lf 1234031381231910932)) (node (lf 17114325167) (lf 9003056027753991962650) (lf 17114325167) (lf 17114325167)) (lf 140203773485263) (lf 3252619)) (node (node (lf 30239724216359) (lf 9224317869750525509644) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 1044926379994791974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 66528440295513) (lf 1135001675037114412)) (node (node (lf 131403519221903) (lf 9224480000436622770190) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 9076689904751377694788) (lf 48933972369477) (lf 48933972369477)) (lf 3326221) (lf 8855392013067104190508))) (node (node (node (lf 42334217805837) (lf 693629111821877256) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124083) (lf 909811792090529818) (lf 4094124083) (lf 4094124083)) (lf 16443547845) (lf 3342667)) (node (node (lf 14362787992) (lf 693631310845132812) (lf 14362787992) (lf 14362787992)) (node (lf 1459212463857270853) (lf 1107976775717404708) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8255348851) (lf 3383707)) (node (node (lf 57727112241161) (lf 7748326143371455447054) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980237) (lf 8560235097389424853030) (lf 13758980237) (lf 13758980237)) (lf 67627683373115) (lf 1144013272338382900)) (node (node (lf 11879702697) (lf 108856349065236) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254343) (lf 9076743949046417866822) (lf 65426915254343) (lf 65426915254343)) (lf 3490077) (lf 1071941381091762202))) (node (node (node (lf 1215997190170869775) (lf 747672308289945608) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4094124085) (lf 882790193923768346) (lf 4094124085) (lf 4094124085)) (lf 136905372803241) (lf 3440993)) (node (node (lf 50031738740763) (lf 1098955282677268492) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468220762757857351) (lf 1098986069003108388) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 13724936103172250681396) (lf 954852741401444376)) (node (node (lf 1044936280432255112) (lf 7748380186566983991310) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 113813078204559) (lf 1107993268392067122) (lf 113813078204559) (lf 113813078204559)) (lf 16980599029) (lf 981901277938794580)) (node (node (lf 7717969971) (lf 1125991174495322132) (lf 7717969971) (lf 7717969971)) (node (lf 1794139) (lf 9224444009022999085138) (lf 1794139) (lf 1794139)) (lf 3309863) (lf 891803990382395425)))) (node (node (node (node (lf 22541666230281) (lf 1098993765584617505) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161703) (lf 1044943972181000212) (lf 65425170161703) (lf 65425170161703)) (lf 1794261) (lf 3440955)) (node (node (lf 97316511015053) (lf 7748542312855034740744) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341807) (lf 8781541976481743814682) (lf 4228341807) (lf 4228341807)) (lf 69826572574799) (lf 3285391)) (node (node (lf 270367) (lf 9224254819355742208012) (lf 270367) (lf 270367)) (node (lf 128106595147913) (lf 1126015363751493668) (lf 128106595147913) (lf 128106595147913)) (lf 13798732086666477846582) (lf 954855490918711336)) (node (node (lf 3288719375) (lf 8781541969884674048014) (lf 3288719375) (lf 3288719375)) (node (lf 7718215763) (lf 1071984262045827122) (lf 7718215763) (lf 7718215763)) (lf 3318163) (lf 7822194192156302082076))) (node (node (node (lf 900812294115631236) (lf 9224011622776840503304) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639513) (lf 1099005860212703252) (lf 8120639513) (lf 8120639513)) (lf 6375989279) (lf 3342661)) (node (node (lf 5704491029) (lf 9224011624975863758860) (lf 5704491029) (lf 5704491029)) (node (lf 1564857) (lf 9076870025646728658970) (lf 1564857) (lf 1564857)) (lf 1144046262788145326) (lf 3449251)) (node (node (lf 100617059377319) (lf 747675606019375118) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 1125991174495420454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905775554793) (lf 927848737299611694)) (node (node (lf 1071961176731410598) (lf 882790193923571732) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327403610181) (lf 9076743947946906239044) (lf 64327403610181) (lf 64327403610181)) (lf 3326223) (lf 9371873843126332932172))) (node (node (node (lf 112709673787531) (lf 7748326140072920563720) (lf 112709673787531) (lf 112709673787531)) (node (lf 8254906427) (lf 1098962979258662938) (lf 8254906427) (lf 8254906427)) (lf 66528037642281) (lf 3424597)) (node (node (lf 10330573028833030774804) (lf 7305604284502109274124) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 125907840344261) (lf 111055640870948) (lf 125907840344261) (lf 125907840344261)) (lf 7986896979) (lf 774708755769425936)) (node (node (lf 57727112224777) (lf 9224065669270903930894) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 9224317884044176670758) (lf 44535523139655) (lf 44535523139655)) (lf 140204713140459) (lf 963872585778118714)) (node (node (lf 16174686381) (lf 130849265975316) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822162) (lf 8560235117180634153034) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3473695) (lf 3355738145))) (node (node (node (lf 96216999387275) (lf 882780298319118344) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094074909) (lf 1044919782925025306) (lf 4094074909) (lf 4094074909)) (lf 1117024664621449384) (lf 3162467)) (node (node (lf 981886983818403978) (lf 7748380185467472363532) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 179226167328839) (lf 945864778902454308) (lf 179226167328839) (lf 179226167328839)) (lf 136905641205973) (lf 774708756574732316)) (node (node (lf 19998916652) (lf 909805195020877838) (lf 19998916652) (lf 19998916652)) (node (lf 113813011087502) (lf 1044943972181000242) (lf 113813011087502) (lf 113813011087502)) (lf 69827243729007) (lf 981902377450422358)) (node (node (lf 33538661834789) (lf 115454224252948) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694859) (lf 9224480049914646020200) (lf 67626072694859) (lf 67626072694859)) (lf 3162411) (lf 107760797122610)))) (node (node (node (node (lf 1188989886728962057) (lf 5239505895649074839560) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16577405111) (lf 1126008766681628692) (lf 16577405111) (lf 16577405111)) (lf 1745101) (lf 3350935)) (node (node (lf 96766755192972) (lf 9224416946743304585224) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228309023) (lf 9002920919765170602010) (lf 4228309023) (lf 4228309023)) (lf 1648386740367253582) (lf 3408241)) (node (node (lf 1368227) (lf 9076689873965052117004) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1126030756914511908) (lf 1663051) (lf 1663051)) (lf 136905775308983) (lf 900814494413422636)) (node (node (lf 7449468967) (lf 8560235084195285319694) (lf 7449468967) (lf 7449468967)) (node (lf 7718264915) (lf 1099009158747635762) (lf 7718264915) (lf 7718264915)) (lf 3547567) (lf 8043618178033072422952))) (node (node (node (lf 10403029131) (lf 74770146295816) (lf 10403029131) (lf 10403029131)) (node (lf 16711622839) (lf 1126030756914511892) (lf 16711622839) (lf 16711622839)) (lf 1925349) (lf 3293511)) (node (node (lf 46732801155093) (lf 76969169551372) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515697) (lf 91262820859940) (lf 1515697) (lf 1515697)) (lf 7584211025) (lf 3277179)) (node (node (lf 100067236438178) (lf 909805195020632078) (lf 100067236438178) (lf 100067236438178)) (node (lf 5167996997) (lf 8781532975879558823974) (lf 5167996997) (lf 5167996997)) (lf 2056315) (lf 900818892459933748)) (node (node (lf 3288719405) (lf 1044919782924828692) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486509076) (lf 9224480030123436720196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3522835) (lf 76974471397388))) (node (node (node (lf 112710479093893) (lf 747672307484622856) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550665754) (lf 7231871359099246788634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1621357445551554600) (lf 3359063)) (node (node (lf 12349284488) (lf 9224065668171392303116) (lf 12349284488) (lf 12349284488)) (node (lf 125908377182341) (lf 134148203626532) (lf 125908377182341) (lf 125908377182341)) (lf 7718199347) (lf 954852740864573456)) (node (node (lf 97318121824393) (lf 891790796242845710) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 9224471006431507546150) (lf 43435743043599) (lf 43435743043599)) (lf 1144052860663447738) (lf 1144016570873266234)) (node (node (lf 32439284441139) (lf 91262820859924) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650887) (lf 9003056054142271029322) (lf 16577650887) (lf 16577650887)) (lf 3195173) (lf 108856349065249))) (node (node (node (lf 113811198828687) (lf 1044909887320375304) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107741) (lf 1125984577425653786) (lf 8389107741) (lf 8389107741)) (lf 16040943819) (lf 3309923)) (node (node (lf 33537051025421) (lf 882782497342373900) (lf 33537051025421) (lf 33537051025421)) (node (lf 117661570228418) (lf 1107994367903711268) (lf 117661570228418) (lf 117661570228418)) (lf 1135043461982748852) (lf 918823944650850332)) (node (node (lf 401453) (lf 1098956382189010958) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 1126008766681628722) (lf 5436465225) (lf 5436465225)) (lf 140204578889967) (lf 1135039058432458864)) (node (node (lf 64325255864357) (lf 135247849472020) (lf 64325255864357) (lf 64325255864357)) (lf 12765696389844703002650) (lf 3309867) (lf 111059332055090))))) (node (node (node (node (node (lf 1597579) (lf 891820483057057825) (lf 1597579) (lf 1597579)) (node (lf 12617973941) (lf 1044942872669356052) (lf 12617973941) (lf 12617973941)) (lf 14698504347) (lf 3309875)) (node (node (lf 927837191354310794) (lf 7748515291257270468616) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058205) (lf 8781532969282489057306) (lf 12685058205) (lf 12685058205)) (lf 7583932461) (lf 3342697)) (node (node (lf 10537361549) (lf 1071933684510507020) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 1098989367538040868) (lf 40136939708425) (lf 40136939708425)) (lf 69827109511283) (lf 774708756708950046)) (node (node (lf 368653) (lf 7748515294555805351950) (lf 368653) (lf 368653)) (node (lf 5436416017) (lf 1107996566926999602) (lf 5436416017) (lf 5436416017)) (lf 1056895) (lf 7822194185559232315408))) (node (node (node (lf 110511187370117) (lf 8781280757807751200776) (lf 110511187370117) (lf 110511187370117)) (node (lf 1515577) (lf 1107996566926999572) (lf 1515577) (lf 1515577)) (lf 2072733) (lf 3506497)) (node (node (lf 417819) (lf 639588116256112652) (lf 417819) (lf 417819)) (node (lf 12819292335) (lf 9076743924857162055706) (lf 12819292335) (lf 12819292335)) (lf 140203907735759) (lf 3277173)) (node (node (lf 160532187676709) (lf 8781596011980690964492) (lf 160532187676709) (lf 160532187676709)) (node (lf 113813212455051) (lf 891803990382493734) (lf 113813212455051) (lf 113813212455051)) (lf 139654554370230) (lf 963864889196724268)) (node (node (lf 91277957943850287122137102) (lf 9224416950041839468558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860996235458) (lf 1126035154961088562) (lf 119860996235458) (lf 119860996235458)) (lf 3178765) (lf 8855355984270085161004))) (node (node (node (lf 1155085) (lf 1071931485487005704) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 84665751076890) (lf 16711622825) (lf 16711622825)) (lf 128658162860194) (lf 3195211)) (node (node (lf 14429905055) (lf 1071933684510261260) (lf 14429905055) (lf 14429905055)) (node (lf 1728707) (lf 1044926379994693668) (lf 1728707) (lf 1728707)) (lf 132507124957360) (lf 3441021)) (node (node (lf 57727112241189) (lf 693632410356760590) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 9224263840848648126502) (lf 5167947789) (lf 5167947789)) (lf 69827243696219) (lf 1080962877555081268)) (node (node (lf 7583703081) (lf 91262015537172) (lf 7583703081) (lf 7583703081)) (node (lf 134154714497220) (lf 8560235114981610897478) (lf 134154714497220) (lf 134154714497220)) (lf 3391773) (lf 8657453076))) (node (node (node (lf 1171471) (lf 1098953083654012936) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 9002758790178584969242) (lf 137451571470490) (lf 137451571470490)) (lf 136904835899593) (lf 3318163)) (node (node (lf 50031738724379) (lf 909804095509135372) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 945863679390810148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727597867093) (lf 837759151089598488)) (node (node (lf 828759099802173576) (lf 1125977980355772430) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028197523471) (lf 1044942872669356082) (lf 61028197523471) (lf 61028197523471)) (lf 8389615733) (lf 1117004868713644108)) (node (node (lf 7717953587) (lf 1071947978161569812) (lf 7717953587) (lf 7717953587)) (node (lf 8120901717) (lf 8781695129655400267858) (lf 8120901717) (lf 8120901717)) (lf 3162407) (lf 91262820859937)))) (node (node (node (node (lf 13221601413) (lf 945864782056669254) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508519) (lf 1126007667169984532) (lf 65424767508519) (lf 65424767508519)) (lf 138003407855771) (lf 3359031)) (node (node (lf 82209907429036952849072136) (lf 7748524298456525225992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 7453376403172240179226) (lf 16980091037) (lf 16980091037)) (lf 200118633070636) (lf 3342701)) (node (node (lf 10551960982613844549658) (lf 7748515293456293724172) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 99135754527527676485861384) (lf 1071972167417741348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826975260727) (lf 1134996726899245086)) (node (node (lf 12617883788) (lf 9224254820455253835790) (lf 12617883788) (lf 12617883788)) (node (lf 5839167571) (lf 1098993765584617522) (lf 5839167571) (lf 5839167571)) (lf 3187075) (lf 6420241642551826022428))) (node (node (node (lf 110512261243017) (lf 639585917232857096) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 1098993765584617492) (lf 3825639465) (lf 3825639465)) (lf 6376087583) (lf 3195205)) (node (node (lf 1946361877) (lf 7748272099076415275020) (lf 1946361877) (lf 1946361877)) (node (lf 17114325151) (lf 9076843004048964386842) (lf 17114325151) (lf 17114325151)) (lf 1144046262788374734) (lf 3277175)) (node (node (lf 161631296618535) (lf 9224479999337111142412) (lf 161631296618535) (lf 161631296618535)) (node (lf 8043708269824413548682) (lf 1071947978161668134) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528440295481) (lf 1144008874291871788)) (node (node (lf 105015105872015) (lf 84664811470868) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158341) (lf 7748542345840383574084) (lf 64327135158341) (lf 64327135158341)) (lf 3211535) (lf 7600869301964008489006))) (node (node (node (lf 1206988891270283277) (lf 693629112761401352) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094124059) (lf 945840589646364698) (lf 4094124059) (lf 4094124059)) (lf 134155989721284) (lf 3359055)) (node (node (lf 14362787998) (lf 6125012663782550487052) (lf 14362787998) (lf 14362787998)) (node (lf 178125984563269) (lf 1125991174495322148) (lf 178125984563269) (lf 178125984563269)) (lf 7852679251) (lf 3408255)) (node (node (lf 26940786647049) (lf 8559982882616152113166) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758931085) (lf 8781596026274342125606) (lf 13758931085) (lf 13758931085)) (lf 13946306041455445950522) (lf 918841538581725238)) (node (node (lf 11879702673) (lf 111055640756244) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907539) (lf 9003056051943247773766) (lf 65427317907539) (lf 65427317907539)) (lf 3522845) (lf 1071941382367461402))) (node (node (node (lf 1216014782356914191) (lf 7231871349203642138632) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4094124077) (lf 891797393312727066) (lf 4094124077) (lf 4094124077)) (lf 132506789159081) (lf 3473761)) (node (node (lf 6107389979) (lf 1125976880844144652) (lf 6107389979) (lf 6107389979)) (node (lf 1468220762757857351) (lf 1107993268392067108) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 13724918087124272185396) (lf 981874339165716504)) (node (node (lf 3959808045) (lf 8781397854696597929998) (lf 3959808045) (lf 3959808045)) (node (lf 131405532717199) (lf 1126007667169984562) (lf 131405532717199) (lf 131405532717199)) (lf 16980549821) (lf 1080980469741125716)) (node (node (lf 7718002739) (lf 107756703334420) (lf 7718002739) (lf 7718002739)) (node (lf 52232909905995) (lf 9076897078030818508882) (lf 52232909905995) (lf 52232909905995)) (lf 3326247) (lf 1071947978161569825)))) (node (node (node (node (lf 40134926016521) (lf 1098993766457311314) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544570728498) (lf 1071965570347876372) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1794253) (lf 3473723)) (node (node (lf 97316511015049) (lf 9002920909869565952008) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341791) (lf 9002902905366661087258) (lf 4228341791) (lf 4228341791)) (lf 69826572574767) (lf 3309935)) (node (node (lf 270365) (lf 8560181039900245147660) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 1108013059601661988) (lf 128106595131529) (lf 128106595131529)) (lf 13798705064518622036022) (lf 981877088682983464)) (node (node (lf 7449485359) (lf 9076689875064563744782) (lf 7449485359) (lf 7449485359)) (node (lf 63228026216531) (lf 1099005860212703282) (lf 63228026216531) (lf 63228026216531)) (lf 3350935) (lf 8043564128240474112028))) (node (node (node (lf 900812294652502148) (lf 693629111150739464) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639157) (lf 1108013059601661972) (lf 12416639157) (lf 12416639157)) (lf 729121) (lf 3162439)) (node (node (lf 5704687637) (lf 693631310173995020) (lf 5704687637) (lf 5704687637)) (node (lf 1564849) (lf 9076897047244492931098) (lf 1564849) (lf 1564849)) (lf 1144045712696787118) (lf 3187075)) (node (node (lf 819750800968704162) (lf 78068681179150) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1679437) (lf 7305793449980110340134) (lf 1679437) (lf 1679437)) (lf 136905708437688) (lf 954858789453594670)) (node (node (lf 1071953480082833550) (lf 891797393312530452) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48933972254741) (lf 9224317900536851087428) (lf 48933972254741) (lf 48933972254741)) (lf 3457297) (lf 945830694041690120))) (node (node (node (lf 86321394720901) (lf 8559982879317617229832) (lf 86321394720901) (lf 86321394720901)) (node (lf 3959840795) (lf 1107970178647621658) (lf 3959840795) (lf 3959840795)) (lf 62129453998121) (lf 3473749)) (node (node (lf 10330573028833030774792) (lf 7453178237092054122508) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 112713432342661) (lf 115454224252964) (lf 112713432342661) (lf 112713432342661)) (lf 7986896947) (lf 810737552788455440)) (node (node (lf 57728185999369) (lf 747675606019506190) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139599) (lf 8781695105466144456742) (lf 44535523139599) (lf 44535523139599)) (lf 139105067163867) (lf 981886984287633466)) (node (node (lf 11879653521) (lf 134148203511828) (lf 11879653521) (lf 11879653521)) (node (lf 135804116164807) (lf 8781596046065551425610) (lf 135804116164807) (lf 135804116164807)) (lf 3490079) (lf 8657453092))) (node (node (node (lf 113809185431691) (lf 891787497708077064) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107765) (lf 1071941381091901466) (lf 8389107765) (lf 8389107765)) (lf 1080992018976014504) (lf 3195235)) (node (node (lf 981886983952621706) (lf 8560036924712169029644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 118211393167559) (lf 1044943972181000228) (lf 118211393167559) (lf 118211393167559)) (lf 136905641074869) (lf 810737553593761820)) (node (node (lf 19998916654) (lf 945833992576712718) (lf 19998916654) (lf 19998916654)) (node (lf 130855776895118) (lf 1071965570347876402) (lf 130855776895118) (lf 130855776895118)) (lf 69826975227999) (lf 1135024764781297750)) (node (node (lf 29140480991253) (lf 127550328553492) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 9224480053213180903534) (lf 50033349713947) (lf 50033349713947)) (lf 3195179) (lf 108856349179937)))) (node (node (node (node (lf 84122371432581) (lf 5682227753418909384712) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819292327) (lf 945866977925742612) (lf 12819292327) (lf 12819292327)) (lf 2072789) (lf 3375425)) (node (node (lf 96766755176584) (lf 9224479997138087886856) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325111) (lf 9076707896060143026202) (lf 12819325111) (lf 12819325111)) (lf 1648386740367253550) (lf 3457393)) (node (node (lf 29140078370853) (lf 7748542315054057996300) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 1108019656671526948) (lf 50033081294923) (lf 50033081294923)) (lf 140204310192311) (lf 918828892922937388)) (node (node (lf 4228243471) (lf 8781596013080202592270) (lf 4228243471) (lf 4228243471)) (node (lf 12470512453668972429395) (lf 1108016358136594482) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3178761) (lf 7600842279266732589100))) (node (node (node (lf 13624254603) (lf 882780298318872584) (lf 13624254603) (lf 13624254603)) (node (lf 12416622761) (lf 1108019656671526932) (lf 12416622761) (lf 12416622761)) (lf 1876163) (lf 3342663)) (node (node (lf 46732801187861) (lf 882782497342128140) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222612656) (lf 882796790993436708) (lf 104466222612656) (lf 104466222612656)) (lf 7584210993) (lf 3309947)) (node (node (lf 1384489) (lf 945833992576466958) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 9002893904764476096550) (lf 42336231399437) (lf 42336231399437)) (lf 69827377979483) (lf 918833290969448500)) (node (node (lf 3288719401) (lf 1071941381091704852) (lf 3288719401) (lf 3288719401)) (node (lf 14295916741) (lf 7748542346939895201862) (lf 14295916741) (lf 14295916741)) (lf 3408153) (lf 78068681285646))) (node (node (node (lf 6346382602072256233604) (lf 74770146426888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 138001394393243) (lf 7305658335394219212826) (lf 138001394393243) (lf 138001394393243)) (lf 1621361843598065704) (lf 3424599)) (node (node (lf 1269787) (lf 747674506507878412) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 135247849472036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007157) (lf 734172511369134104)) (node (node (lf 128104984289447) (lf 945833992576598030) (lf 128104984289447) (lf 128104984289447)) (node (lf 61029271330891) (lf 9224480013630762303526) (lf 61029271330891) (lf 61029271330891)) (lf 1144052860663316666) (lf 954873083104755784)) (node (node (lf 3691421747) (lf 882796790993436692) (lf 3691421747) (lf 3691421747)) (node (lf 135254360342726) (lf 9003083075740035301450) (lf 135254360342726) (lf 135254360342726)) (lf 3227941) (lf 108860308766756))) (node (node (node (lf 783713206245908618) (lf 1071931485487251464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107381) (lf 7305793443383040573466) (lf 12685107381) (lf 12685107381)) (lf 16846250187) (lf 3342691)) (node (node (lf 10478020867438799962132) (lf 891789696731332620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1646665) (lf 1126008766681628708) (lf 1646665) (lf 1646665)) (lf 1135043461982617780) (lf 954852741669879836)) (node (node (lf 4094009381) (lf 1107963581577969678) (lf 4094009381) (lf 4094009381)) (node (lf 7583965263) (lf 945866977925742642) (lf 7583965263) (lf 7583965263)) (lf 140204511772910) (lf 1135043456478969976)) (node (node (lf 64325524299813) (lf 137447141163028) (lf 64325524299813) (lf 64325524299813)) (lf 14698569931) (lf 3326251) (lf 127550328553505))))))
set_option maxRecDepth 524288 in
private def p28600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c6125843b0cfa199c32586770d7217a40cd895f1ae235ce1f68cc69ae3066c4af804103220c8c192834106a623a4098814d18622192031c03b0126018a6b7c47b0ac535b625c84b09ad735a46b1c2c31ac535a66638a4a85fb0bf46b3cbf3149535966af80ab1619358e1b882fc9ac30dc45f94d5f830610ec33c86750d5a1adc2fc85db1abb05d40f181269a27051c0984c41842610ec33b8679014e1ae435685e90bf204c40998175190605340a3819112be21945278041030e0444474809300fd2fce0208d128d271a4c6208ba709ba2fca620c4d909b62e42602c3d107ea3102349c4d509ae134c5c941bb8876301434941b7836e0adc0dd4d5b867a0b3a300c6cd0c0135661788d578c7217726aaccc90245354e33a843a983f311419283ed183e0ea235fc3ed189d154e2a986bf0c95307e1e48c1e9aa30fb41d4c2c70751353e66b82f29a9b008403f4c3d987a0c9266cccd905e1352e66b82ce9a930cdc1904cc78222331a6a3c00b198535161d782d0859b0c141664d43841a0f2463945b58c3a16d264ccc99026516ce33385b29a8314ac28b4d3f881a0cd2357c6950d5d1af634a86bc9a7b30246414d3b85ea34e631c85f69a6f060c0ba4d35867a3152699c127199310ec66485da9a630bd42508d2f9a5a18ea68ecd1d0c7534b635686929a571adc2ed81229a53134c2ba86ba9a4f2ffc3174d258c5a0b4a691c3fb189d304e1fd83248d77154c60986ba8253051c0944d21828e048a68fc63b0aea347635686930945346e31e82f49a3304440674c218cee308233dc67b0875345e63081309a2b15d42514d138222021a348c6b90d2134461a9832498e731cc0994d0f98c204ca33fc67f0875343633b843a9a170f2417a4d09860a0b3a60ec43b183a0bc206cc117017608cc06c44f989f2111a683c4a1064234166238696898316342604ce9801a112c67445d987ca0b2c186459d821e0ff42ce85d89a0707e410089f08b6f08d41f584390b6e0352680c03f065d337e66f82d099e702ec67945b98ce216e2046c1c90712023267fc449088d33f6161800d06260b8a67dc6c90b9b19c42e64c0d8586303267cc44d088d33de12d817499ab0c4c01945c787ce045c11a80bb01b2171c07f453184fa15ac66a853099e7046467940d78562035c31185c18d6a170232cc44b08e5166e2cd86588c1f1b343074cad822e038c2178cad020133d60218008999b09f408145b78b821ad433645998b3216da2cec59d0cc9174636685d08cab333432a4cf381b2171c0814cf18d721aaa677c03f001133b663d82d099d7339c1674ce9862e0b8a673cc7b024916ee2ce85ba99cb002c0044ce3983a10ea629c43b18a60c82670c2cf19bf31ec09145c78b8e1b142df469f8b321a7a321c6a10c8517ce2ce85f299bb01140044cdb85e633661688cd7986a18da66ac6b30d871b143614cd3981205d2642ccd105a5163e64286750b1e176c0934cd18c6a31b40934ccf98fe04c263dc5e30c67199c31945e58bca31ec1694ccd8d6a1b1a2e1c59d0b85332e64986b28c5b10ec3168cc98d6e19d2663c04101ed331608880f2998700f40044c4b867e312a2cfc6b70b3d33061ec8cba997f01040044cbd8402049a236c46d0a7532ee16182fc995732ac21c4cb985060a7c15f4cb78582105420b82e68c4318841584c078876301c0b94cb589761282172c2c105c932ce2e6825d0b361862658c2c3001132be2ce8672995b10e42e386c50cd532ae33586538d8a194a654c6cd0d95329e58a83f71615182e362860a994b0ac430586c50c41328e22582e48c1b1ad43064ca184ae2c9264fc321189331240ba46bf8cce1afa62fc43b18be04ba64ec0730b6218ea64dcbff0c8d326603985eb0b631ab42d84c978afa149a308c6cd0c21325623d844699271b142e346258b1a1304158869f0d421892648c5890b1a1232647c4390cc61b34334465d8d9a1972646c69b0c9f1b343274c8b891a32262fa86898d6e1a22643cc4906453216266843a983731bc178463d8cce18f22c9c5931835320e0cd8176990304bc0928c7f98ae179a2ffc03b18b1165e2cb85fe98fb17fc1678c7b8b2e18d263cc32518ef31240bb4c75987a0bc22f7c5970bdd31ce2f782f50b2e18fa2d7c6b90b5d31c61ae8c4e98df18f433385ec989f313c21d46498d5a1922636c5970bc931ae162800f06960b9a634c18318cf049c632cc570be91946333865098c706740b94c618876317e2f486b90ced31760a3812498b706940994c59801e002262bc6b70bb5169e35b85a698ab31141914c53980a1922302c6950c09314601d80828b2b192c2ca8c20989f19f4626cc470649312e1918c37986e0b3a624c5fd188f199c3254c458c9610ec2cac5950cf9310e1ad8c41864a30fe17a8c3d8c72191a61dc33d18730c8c1698c378c8a30d635b862c986700ec618c093010530be10681328b2317dc2c885e9025d30b60c48341185703ec0294c298016309e01d8008984b0cf41694c238306049a610c4cb0875307e21d82f5183b19dc31cc6b90c71306e2fc8174983310ec6038176982f1ab42fc4c15980605da609c593182319e421d4c0f8b2217a40994c0d87b20ea2605cbfd181310ec603c5f9180b1ab433c4c03826630062fb8bff8d7217a25fec19d02ed2fee0ce8132838f0e140e384570981) (ReplayFast.packedGroup 6 0x37fe67182f29be711ec0c18df31a1a30446a9863919e2305c33e8c57015205d40b98c91032238041a98dff096d380670482f5166d37ce6f981831ae311ec225843b1822305c33e8df1000638041718353066e35c26f9cd0d0c720bfc1798df29bf737bc6f58e031c0e0be41a98e091bf62afa704c33d18a537ee23d8dfa9c0f0bfc1888abf1c0b18b46ad4e038306343421d8c111aa633c46238c170cfa315c054817502e6324412581910d4237fe2b985190a2608b414a853d024e048c13681dd037e09743f38dfe9bef112c0078df70d5538066238321066e0d04171800f015623c26ffc6130c411a760e3856b0d861a726fec0ab164937ee22583111be2000c6fcc2e51bef10741714def9bd60f441e583cf1bde37ca6fac1f9024d37be1e482fb19760bfc1888353087630446a98def0c66311c60b867d18ae060c1908d8d02ea05cc648812702460cec3f5826d052a06fc11786289be702ac5934df18582112c2234def9a222afa6f6c561084e03d26f5c49307160c7429e85050bb605426f4cc110336379e60b81729bcb051462f4de3860a0bca6f0c0a5135d377e19e8ddd85a60e4c1914ddb830e0d0433bc6771bb30fb41914dd7833605ca6eac30905e519de0ba8491049619da6e9c0a513f137461908dcf86a6373617c8dcb85fe356a6d1c5171b463726106813f0275371e19b848705c60bfc22e4dc58616214a6e1c52b09dd36d665d83531b6930fe1ae8c3f0641370617f82f29b7f01046dec11100fd098612f82609b770d04629426184c20afa6dcc0a513791ace35986c30ad536de1a782e69b6b0e641924db3868236c604580509b5f060c6c94dad814a27526d5c1f30a0133ce0c18cf29b532b4c33889589b4f251c3388a4a9b4b0c1c1794da38a26116c2b984b9090e1adc2574da1827a04e410685190ae6365c2584d9f86a614642b984b69b3b363c6cdc0ab1b3302944e44d9783b213226cac0ab15a535b619e83b105a5145628a845b0ae635b26c9c15502453646106813c9b1f060c6c5cc11182e05cc0c88d5318ae362a6c6c33d05a60e341914d8b8272362609f81229b0f16ac2fe4c59807a31626c2c1b30271360e17c82ff059d36060b98321091e064433a4d7f827a04ec0c8813f02e635f663281229aef15b42b04d7182e6123c0c884b9096535960d98bf29a7f178c2fe8cf29a230cf461bcc370641343e3188d018cfa124267cc59719e7048c674c173027e064409c4ccd807a003c1608008995f0b0467c4ca3814a26c2620c5650972122a366cbf3198e064412581768d8b144c22c8573097212ba35cc32106a632ea2fcc187068212420a8c1510bf11ade1a983208d6b0bb4356c32105fe0cdc17146a78586330a351c34106411a2e25984b9091d0546055853d03061a2c6088d53182e19f462b817302ea32440548b2d0fce34cc14d822904da09743088d7902a2048a345c1830156343421d8c1119e2311c60b817302ea0644125868b0a3215cc59786a188f635bc34ac4b707da3442345c3d1164e0f3c1e583c90306304460b817302ea0a5433e8c910876311c699853d04da1f9c65d8353064a0c841fb833b04ba186c21c468383e6049a338c35d05e9167634f866a822b04542ce45318b1214c22dbc1190b6d199e1f48cf28c57011469f40d987d203622ecc3830bb1187608b8ccc8a67162c2994101822e040207fc11701fd040e08b81028af7161c2bd409182360242069c11901a5035608c80d48ad716242b540ad8c5602b230dc62b0c35173e31585ce8baf19c42eb46098c3a18222d6c61d0b59169630e85a48b57199c2d545a38cce168a301c6a10c05197e35a865e8c831ad432046138d8a184a331c6cd0cc51a0634a86a68cfb1ab434545a98d5a16a2339c6b90d05168635c85a08cdf1adc351466d8d6e1a0221dc67d087510e633984388cd719bc21c46698cda10e2313c66b087116f633484388563189c15840ad8b7a02b22ffc2c10bfd043e08a810e811f046c04746cb858a3402046c11b01191aae1608ca285c70b041714331858a0cc2170c2c105c10b9e16082e6874b0b1c1d243a3858e0e8a0e3c58d038d0b7e16082de85f70b0c17d42f985860be21d3c2c7074d0cb6162832c866b0b1419a4139823a04e2197c2c5065d0cce16283328277047409d413d823a04f209bc11d026d19e61608ce88c47056415886230be31ad42f846778aca158233ac4b90c970d4c2594629856210e465786288bf302ac55e45db8bb6192c5c085f915a9192e32580ab17aa060c6b88c408c9702ac58045db9aca176c5c58ad70bf3051c2f4c1831aa9176e2ed85e90306301a2f4c7d50fae10ec33c86ad0bf205cc0bb817d030a343c10a820f0d55176e3258183087619dc33c86750d721ab435b85e90bf2176c0ba86cb100304b409146cb830606640c98d1302621ffc4008143024e09b4355c0a90c3f0ac412e86110c3d192e0cd81990326064456c8adb12b210ec33e86670c9635dc6be83f7148e1aac1068d1917e60dc41ef46ab887619e435685f90cee1ae43558adb08f61f5c3ea85190a2e14bc3654d7d864a02a41a98d7b97e6291a365c57307da0fbc2b1857b04961b2c0ba86cd030a35e630f82b09aef0f241e88d6315a535c60f18d329acb084c6af8d65087619dc35c85e90156310412b8a4f1ae204ca6bac1110101)) (q (ReplayFast.packedGroup 6 0x71e19e85fd0bea18cc6238c570d120b4c16781c706410eb619e818302ea327c2fe85f50c66311c62b868905a60b3c0e3c3230246123c1d6837d038e0fbc2ce44bd8b5a18d21c2c29518ae30d4344812702460b3c247826d045e06fc1c2862486b332ec17d835305fe30da17ec06d0a7a1ad41ac857b05fa12f4284849f833a10ec623832106b6127a284c2c9040512f617e819d07a212f424fc43b1822311c60b8321064605dc1b183ed07ee092c6b4895c891712ec686843b18221a446238c170cfa127c1918177091615cc1f6824b0aca157a25ec3d10fbe1f741e783cb033a0b2419b815715ee19e443181499a1a304462f8bff182e05240b981850295055e6868c110ce61a4460b867d02ad0e7e2cb817285fb0bf40ce82c90a7a343421d8c110d22311c60b867d015205dc125820306420c8c1a9836307da0ef425d839f086f0c4417c43bd8916127c2b285730abd0e7e5288cc712c1080e0ce8c11182e05cc0c2817d02ee10ec32880a91aa619bc686869117fe121c24484a10af2127c18f8587073e02ac0528c5f0266097411585090c321854308859b0c1a35e4101843709da0ef217ec3c9033a34346088bff0d22305c0b9817d030a35c41e783cb1862163425d84bd0fca0bf2618c49f0a2204ca2bdcdad06b30e2c29e81831a1a10ec6088d530c7233c46238c170cfa315c0b981750322066c0ce8199032635846b38d7b186202a42288d6b05e60bd417f837d06b2209c2478491098209cc34d8ca90c2215ec12e82130a31209e2258337068219e4171800f104d35ae054899511262a5433c83371ad60c826bdc1831aa6315c6b38d611822305c0b9819d0336064421d8c4707160f444ca8c31112619e419b832106460d4c1fb8bf31529359e0a281229ac3060c6088c1702e606746a98c570876311c1c58c3108960c4417c835306420cdc1a08cfd05c6003c0918145104d30c60c18c11182e05cc0ce8807863a14f428285da8faf338c3ea46ab834605ca186c00d0d55055e25d830d0af205f40c281568d9b0c84191835306c60fb41fb86cd12ad15e60d08579093d0c3625d817502e612342478295032e09cc0abc33b0c5219ac297864308b2116c0ab830c8fab0d6c17a46cf8642126424746b5815619de05289dc8c9f003c47c45d7830619da17ec983026501b66f586b505fa1f5c6188d61030a05f4403847b092614f421d8c11188e305c0548177049601b42eb87d515c6257419e8dd91ad1175e21d80a90c6634345ff864f05f20bfc0998213042a083c12e86111ab61f6c3ec8d7880db02a46868cf117fe16bc6e0813306c2084c10a820f04ba186430985d70d9e043c2bd806d0a26046c2c586208faf30c46b08185100e0f441e4843b1822311c60b81770496359c3eb8ae312ba0cf419183ed07ee35a26b3cd0d17fe0f441e4853d0266084c6b3835319762b4a6b3c43b188e0c941fb8dc0986311ec4038d61030e30c40c2817d1ace11ec29e87d49acf11ec4038d61030e30c40cd81911a1a33c40548d6715c625745258e091ad70d4c5f94d6788f6193c6bd4c31833606441e483d10fae2394571895d007638246b583531862218a6b0c8071ac2359c6034df384262b426cac3ed0649359e0cd819107a211ec686863919e20bd405483531af535864038c070322066c6b08ae312ba382405483531acd35860cd819108f610ec6088c47182e19f40548d81067a256c6b08a488faf32ec327c35306e238244ad42fd9bd61ad46f9818502fa11ec32782fd100e14f46ca87d59a1a304431c8bff19e2305c17a80a906a60d746bd8191026605dc1098215041e1f5c3ea861e9be737ac35a864f05fa201c6f94d7b896e15cc28c82131af5367e31c8cf11b3e0bd26f9cd0d182218e460b80a902e606440cd8d9505ea02ac1a98d7b9af62562327c8070a7a0c4417c80a906a60dc4327819b181205dc0b981851b83343421d85af17fe311c0398133064a0a7410983ef04ba043c2eb86188c9f37dc6dd88a485fb112c160880707920f441e583cf1ae23704604864f030e239400782e3066e0f441e48d0d08762ffc623832106460d4c1fb82fd02de2b4c10981329bdf066c099464f9ae211ec21d8c11188e19f43274dc1879235c41e8880708f60c5c6b5886285fb320c0bb895d03220bf26b5c3d10fba1f7c1e783cb0792343421d8c1117fe311c60b867d0c9e05f40c2814b07320c8a0a5c33b130604cc0988199029618a24c1c215041e18a2327c7dd0fbe124c0ba81731b02092c0cd833b12ba16f43278369064a0fb41fb8d6a900f060c686843b1822354c6788633188e305c33e8c5702ea05cc12588070322260c3504db5814a22f24c1c5731003200428c480788f6060c6c0833b02e6066c0ba824b1922124c1e883cb079e36346e08db51306201c2de864f06d20c941f683f7198e29fa6dac3c91b6937060c18173032205d4125847b1b8212cc25c848d0aca112c6f88561000632da6e0c24b08f60d4c1908325066e0fb42258df10ac2000c20f82e69ae30c4417d46b59bd637bc6fd8df315821ad455f833d1c1230fc21d8c1106a6255c6238c17064602a470146b59bf637ac6f78df31582112c6b8818711be003c6718dc105c60cdc61f8957087630446238c170d6a0c8c05483531c070fb4366c6cd148935c66f58dfb1bde37cc5608d7105fe) (ReplayFast.packedGroup 6 0x35bc2b083c90ae615942898519091a08b40e18625049a2c922cdc1831822305c0ba840f0d410bb60c1844b0b360bb46088649074e0fb419183370682193c173459b8b3618563448d528b373024622844b058e11ec22380030bae0cdc1df82e686eb11440c18c110876354c2d48c170c9219f431e8c5702ea05cc6488191052a0dd45d9861b167220245d4847b1ace064c6c0888707020cec4878c3306a60c9417a82f107c610ac18786430cd50dd60c18c11182e05d40b982950322354c62b867d0c9216a41ba8b4f1ace066c0c98899133e0e0418b8927104e1adc61943759aa6315c23d818306ea359c6088c170c9219f46c083370cf2357c43d437583062cac6088c171ab904862cd81211aa6315c1ba86150cb31004366438183060d0402980510bf2048c190848f022e09f41c08147028618921bac1831822305c0b981750496354c62b8d0d19e20dd2300c6011866234c12b88fc8c03252c12b89708b3b214412b88748a5f35bc2b085730aca123425c847b032212cc1a983a90792146410982f516c10dd6200837488a720cc65e882886eb35bc2b983a907922002090c59b09f2060c6088d53182e192462b8173032204845a2861516ae36bc43982ed074e0fb4191832518e20d041a9896f186623e2176c3c30fb904860c184f91822305c0b9819102ea092c6a98c571a1a33c421d863d0cfa19242cd847b0bae376c0908b3b166e23cc6d7886f06ea0fb418f8d6f0ac215cc2b2848d07520f24289845305d90dd66088649064a31c41a98c3312d504860c18d5318ae3044324847b182e19f46ed83750bae0cdc0908455877e0b821bac00f001a048c47b81551041048623d8c110cfa305c32485d70676060c0ba8173052a06441258d5318ae3434678843b0c7a048425984b9091a1594200856082430bfc23d8c91063a0d4c19283ed1ade15842b9856506ea123403381c3034e180434d84c107520f2417685130fda14bc22a8d79024207d4593459b89f201b418e853d0a0a166c2ed8b388b3701b42cd831d0a7a14142ed8b431aa6315c3e1800d0306304460b81730cfa10ec31e864908f6360419b834111ea1674171844d16a232f44f2459d83220bfc178835306ba12cc4b684c9012a314227cc4f90b3a060c03686650cb20f645d98b4f06220be46088d5306a6192462b83211ace209a32cc3d90cb11f961a98d4905c51a866508a5c8cb3302423d818302ea05cc1258191182234346a986490cfa33c462b86a11b0215cc19b83410a2614a43ef8d670fca0be41b884a70cb2186a3f2c311062a221a3efcb3911ea112c188800f05c5199627c866507b2166a3eecb59197a279a332cc0909f2167433282f908f6060c0ba824b0fba10042b0841f074d1f76036831d0a7a14146a98c570bb62ce418987c3969a36bc438466598120dc417b835307b21992366c3bf074d19960c18173032205d4125806d063a14f4282861b182234343248cf106421a8419b83410ae6144c2ed8b4d11ea14ac0078b51089a0b8a27cc18300da32ec17d84f91ae2199227cc2fb19760d4c2ce8c110c920c941f684f90752166a27cc3531822192419283ed0306305c0b981750496354c62b8d0d19e235bc2b9851307520dc423d8353064a0fb4125806d063a1b3427c852b133a066c5a646cd849614f428280050bb62cac6f6825714c5199618a86b9181205d40b9824b0cc91ae659e88891992359a332c47b06e2186c20083a3083e1582328cc571acd186e59c819b130d18560c18b3d1a422ee2306c3c3074916760c1806d0792304460b817502e60a546a98c570c9214f465d8353064a10ac077812707fa09b40f186650c3609722cdc06d063a14f428285db169d13e61a9832507da0b0c0c1847b06e2166c6b3819b09f2262c189883289f332bc2b084f9130d166e2cd8b51167e0efc1d1459b995e158459c84f989f20e8a2c6cc11087619243198ddc8b0f058c09c457b830e23822bcc43b06ba346a2afcd911b3d14260b182190275127e1a9835d1aca256a24bc10501e112561ad8c5287970b041e543ad9822343460b86490cfa33c40b981750322092c09e820d0a3215cc24d8497075a0c921f7c63d05e50f3e0068cbe8797239462c8a4a877b11ec65743ad87da157c2b2848c870b12ec22e406d9b3a01b217ec1ab042b057c09c420f820e03ca101c0ab038f02944f741518b6617f20a4c0a9015629ba036c14902a2071c29e806d1b5a067410180a91a1a10ec608869119e2311c60b867d06460c840b9817707da05f40c2824b077a163424a851904260854107825d0c2235e405287c284070f2421d849f188e1ae20a4c1510a7a01b417e81c71b5a0cf4101833d0fb21f6c0ce83c907a20f2c1e78ae302ae2ba417d8315029221820e3c1510306343421d8c111aa633c46238c170cfa315c0b981750496071c191849107da15942af85731002054421d8c47038e0c84608818306a6305c0b9819d0c660bf403683c907a2363465d8baa838f060c0a88c11182e05cc0ce819b0322354c62b8d670876311c17e806d06820cf44888989111200ec049808300fe0d4c19283f702222a1a0a8c2fd00da05445648abf067a10ec6088c47182e1b320a8c2fd00da060c0a8843b1822311c60b867d02e61b3c19e8dfc82a3060c3f881510fde2cf4228833d075a071c0b983851aa5))) (q (q (ReplayFast.packedGroup 6 0x48403683cb158a0ba43f087e3032204e409e813f041a166c1e483ad0a2e14640c3849b0aee23a4190800f0c9e2c3429681568b3735c417d8b0d0abf0bfc1c243cb824201b421d8633079614565738dcf1c110f2e090806d01da06746048173030e23a46868bff0796257c2ff819d181205cc0c388e9001e34343398c110c9211043278b0d0916371c19b814d19fa21921e5cc5b04262b5a090c0ed02420f2c6c7869d182219240c1867d182e05cc367833d033a10ec31e8b370b360d6c1d483c91c01127e1ad832508cb0fb41d483c90fa90f2e32c812181da304432481830cfa305c0b986cf067a067403681211b162ce2090c0ed182219240c18c1702e6068c0ce817500da04846c7824b12da2d0c1ad832516560fb412b8cc714c504860768c110c92060c33e8c1702e61b3c19e8341066e068c0ce8d5318ae01b46c5896d0fbe23d43e185ff088233f2076c66b024203b432186ad15d50c3618b830c849b0eac1d341218fb20484076847b0cd60f2c608843b1a1a305c324867d0c7a18cc332849f08ca0fb41d383a907560f243ed824d184a256c0d9855e88cb0474163847b088e10ec31e8c110c920c8c192833d06a62b8c126895b036604e423284b2893f0474163843b0c6618f428a83ab0fb60934612849f11c630a44ad47db984a2b8a24fc6330c7a30945718ae91396218418482f1093e0284524451588f63434678843b0c7a304432483a7074a0fb41e483231b420cf40d98ae3049a256a1e5c7d9024203b408e82c708f6111c3358df1195e304421d8d0d182e192433e863d0ce633c433287db05ba1f9428a863d07961faa28ac11d036617fc47688eb0a5614523f5c63d0142292c126894687970b1c06f8c59197e0f2c12688a48fcb273445c824d0bfe24ca3edc12101da047423d866b0fb237c46868cf108760e9c1d2840f079236840d9863d1b4e029c6d447d98d3a03b2356c65901d91a761ec86b88cd7363c0904455814e2dd2076c12100da363c58780ed15ce304421d8e09182e192433e863306a619944748dcd15ea0d744af81b3186621941838d5a81db11ec08e806d058232bc5888c110876305c324867d0c7a1994474800f01da2c343278af5030a0d7422a418588960612327c44b06221f9417c40ed8a56343467886731822192460b85b1023a14540c881b302ee05cc4af8da30792193c57a835d18e201cc66180ed149d193e65d82fb06a60bfc190848708b1176e1ae81848a2b04e409e813f041a14522b9c0a311890f4e2c985de85db0b9c20b83a6830b1ab4178414b867a15ca090c121182219240a5833d06460fb421d86330ae504860a5864f05da04840368b0f15ea11ec21d863d0bb638241aa87e10fc63044324833d064610b4319867d182e34346c083d302fa06144c145db86060f3417943d38cd60bac6ad414b8c9e0bb409085db0d3a2bac5718df3087618f4126895b1822305c324867d0cca238c23d87d90fb634345ff81330cd606440c983c907a60f341d483ed081e0c8c1928a4906a630cc430814b049e06140ba469d8d3a04843eecadb0d43028c4ea469d8c9e048434e86a08d8b0cdc191469d9822305c324867d0cca1a7435bc8e1014622e234ec43b0c7a093435b86c50426003c34e89588d8b11ec686866b07921ae620083a88cd72ffc33581328d6f0bfc17983c9077e0e92350c2ed02421a6a34ec5ff088237e234dcad3014627322edcc110cfa192460b812100da2c3c57386650bb623a2332c47b1bb5176e090864f05da01b457a8665001e2c3c60886491a1a0c7429e85050bb60bfc23d8bff08960b8c56b833704260c8409982eb0cd706446cf4665887618f403682f106a60d744af8ad71a1a2ffc109813303222fcc0538a4e8c9f04842eb4643867a186e608843b0c9218cc300c32307da15ca2ebcabd0b3b028c4e342f787920bca176c2f705d915ce1d3837587560b4a17bc33d0a5d0bb617681210ae630443248cc106a60c941f6837505ee0ea208ac42f022915ce0368ae7063a14f42828c110c9215cc190835305f20c442ed457380da0cdc1a088e9001e201c225831105c511562ff895e85db04840368ac515920bb422a8abe8a5f382421d83530c66360a27cc40f074d115619e845506420d4c66044558c8a30d46e5837587b20bea176c06d158a11ec1768ac71822192460b867d1bb6237c0078d0d19e219cc1ba845506420d4c17c8cbb05fe0f24362852b077e0d3c565844d05cd115619b848708aa0bfc22c852b15960e0622683c305cd0dd60368ac508f60bb45638c110c92305c33e8ddb11be003c6868cf10ce605d46c0824b066e115417f84011aee0ea456583c905ee14ac36242ed88960c446f88003077e0b92090c53d0306048419e8c110876354c33e863318ae124424782cf05a6049c091827709d61a72126c35d18e20bb417a422d87920ea2090ccc900da13e40908375030608b4608843b0b52305c324867d0c7a05d40b98191052a066c0c983810cb2093435c891113122eac619835305ea144e19282ed87923542126cc110b52192433e8183182e05d40b9829503260e040cd819104963434678843b0c7a359c12683ed081e0c941a986010b39093623d852e845b01b427c812106ea11440c182ed167a1fac23d8c111a1a305c324867d19e205d40b985d704960a5419d859b0752) (ReplayFast.packedGroup 6 0x339a08cc4170669035e08c80d6841f00f4107422984da08a2276c4cb09d916de2658dc282d7162c2db416982d60af40b44e4988f639226f5c47f1bd518ae163862a88db091c23642af855e160273dc2490a75142e285845e9cf30c2c1684d2d8586350228cc4d30a3117ae69685ea8c43088c09e41c38386130211ac2bd0576081a06bc3eb046a035a305c6210c16081273bc03f066539d60c08d3283d32ffc0f481329ce70f6c1d44e7187ae0ea2737c36f1ca139b61d684a28a3315d428c4e6b87860e9a734c4d7182133d61628cf49ccf02dc093496b889214d42394475889214d423a46b3828e25aa334c363034603b2307c6b30a65085e6bc860f042d197e334865f07a92c7e26b84d1163d399605080a913a1398e20b8d769cc339844eb83b115d939861d783b3139537fe1828dfe809f045c08d804e9cbf068c2504e5d8446386272dc1870682312272cc30b02aa364c22e8e578ce6177272ac31305f5394e0c6871e998b00046624db7801e36da728c47d0669393e6088d2d19693936188844b08ed392e0c481229c9315f42574e4785fe04fc23c4d8d8c7a3632722c567099a0ee4721c20109e1323e0a28c8f1acd31fe63f81229c830c1c0a28ce09c7f14d427e4e3d8ace133430a4c4998920c8a71dc27d0ad538e62248e378a6a11e271acc3518ae0b4405e81249c67331c6e3c41b01e1063e18a82f8831b063415d818e83a307340e88dc69c63010c1b68330896b32ec25984b508f6147a717c47d06de0cc2716c21f027938ae18d82fa9c47388c714ce2906c60d9c5b84e2997060d745bb4e27855e044a712c23b0275388e4bd897306b625d2710c4af1c3f12dc0e884c89c3b12ec2474e1b867e0b3a70cc1b30279385e5ba830716cd38561ee80cc9c27176c4804e11860e0b3a707c245019137de6fb845e9c1b102c1d44e0b82ca04e2703c3630649380e1a98089010538061dc82d08ca319442f34dfd8bba359a6fdc30508ba0bc46fbc63d0d0937ce2be8520896312c46cb81389bdb18e42d08bff05e6007409883c901a208340664deb88160cca6edc33d0641142e5ff863905e6142c0984dd988f633fa6e7c3db074908a614982290c41147e154851f0b01373612480dc9b97076c04f4dc7887e11d26e0c40b074d09a620b841d074d058e0b1821b0275099e12c825b1365082e13382b304d1082610582b90411144628884a29b5b34e41784da9866e369e1a98330837706ec25143d387a6049a354c6330d51339e67382d08f330d4c17847939a1a19cc1c245cb8f4a1e4c0708798811b040404685998b32172a6d1c3f518a936860a6812e9b3f0d4c6274d9d84b605da6c8c33d01d9363617f82f09b17096460c4d87830635fa6c1c0411ae93606269843a9afb0fec12d8c789af71a243224d6f830e03b26b5c183067a3382031c00b00c535a666481249acb0cfc6294d619a2a134c0dd4d5f8c660b426aec18319a5185630a849088af115c0914d558cfa123a6a8c045081a0cca6a5c15100e52b161ae8ac49a93135c0364d41823a111a063c0c700fd1f6e00587da98e7084c6394d2184b205da63bcc77064117562cc85d499e3051c0974cd784020492668c181197932a6265843a9943051c0918c8f98fe04ba646c5ef0d0d03b6076832098eb0c1460e4c5983f234ca622ccd1059d30c631e82f08bf71af42fd4bb9899635025d5c4d11aa52d660ce812e96af35f40ba4b4d8046027a5a2c04101e2015c03f4b438c5a0b4259ecc4d0bf92bde1ee8cba95d3333c0914ae39a1a19cc22f4085818e0212564c35b158b31d419049d58582262608e8c5893070674603496f982e05da4b5c30519c125860c08d5492bb31b409148f9860a23e2488ccd705e123e66a582f091e7000404e809b03ae00da472c07d1111234e0e884c4913306dc0dc81cd02752226155811290e712ec30a848e90e30d8c0d1882090df0bfc23b48219822305c3248d2d104121961258c9e90c70f4417a48619506029c5b2485186b60c82419c5ad0c991b0e3618620904f34b43248c1706c6068c410c45902e5202619180e700a5201e6c380529003061c66947f1842604c23f7c3c90fdb0eac1d247eb87920eac1d147e587921f8e20783a88fc3028c4f04601867a18023efc40f18191f6e1638cc28fb30b1c65f47c3918a0ee449446ad9426028c5b94699830e05ca1b4c369191a1302335c0a3145513b629584ec8ccb02ac327c0a513e1176e1a0833d11f9166e1d789e88aef028c502452d982210ec324863d0bb5145e4b88307105d1456185845c893f323c1fe449b814228b2245c35d06410f2e1838856873f0f4417941858c8a30d4612414b830e0142090c1871b6103b61cf864c80db0614076843b0c66304432483cb00da0484245832106460d6c1f6814b15c5122e0768185087618f46088649079601b4090833d093e2b8a22cc321090e12821e5c69d00d9061632c806c82af0fb4366406d824203b40368157030a2bd21d6c5970d3106161ad8e0915ce304421d86491a5a18f4190834111d2003c0c28b0d097612840ce81a3158a257c1afc11d0bfd055e090806d087618cc28a80ed1a1a19cc6088d2d0c92305c090806d05d21f843f182c9075a05cc0c388e9001e193c58684bb091612841a9835f05f2055c17f852d08b10eb616480ed1a1a33c43398c110c92)) (q (ReplayFast.packedGroup 6 0x3f0e0ae81a9027115c62b88419194d3f060eb809e9f7f096c12c8a469f7b0ad415982069eab09e413887a499bb14942c046e9858a3372373c6e70dd20022143c287040d37ee1ed87e2994f0f041d34c81828e23e42438dfa96ab06c47164b519eaa05ca5a5c14519012d265a48b4b07ee0fe45d84b4b976e0fec5d74b49951a2a0c1fa8a80949b2d2452c8a4f07ea29325a4cca707f60fe45804a6194c22d5453183fb169129865a583f907ea29825a5cb4b14d52cfe25588d296731a4468a459b8b362ce459f83b313bd166e5a8859b13c92d461dc83b116a138d62cf81451c6a00727ddc0dd019108f66f98c95192e08f4225853a9d6b11ec75a4fb987621c927dbc33f06450a8e1058265054603ca7dac34b05c52d3e0cd81a3169d3ece08e80089f6300fc02288cc9eff00f47bf4f31807a3cc27d1c4491f453dc61628f709ebb2fdc7ae4f1b89ba3c6a71fc4491c7d3e662248f989e0f137478347db823a1f6a66ac00d19a93cfe0228f3e9e0b01147824faf8016024c01a4f31880e3cc2613c2c3184d3eb601f8e9e9f5719fc2cb8eec9f53051c5744cbb86d632ea7d3c2c5023a11fc67f4fa582ca04ea7d1c3151f09046602181189f43047467a4f919f223e5a7cfc2131bdd34be65a8d2f05e13e5e31c8bff05e23e5c0974f3f88fe3cfa782c47f1e0914a629484789f3b08840d7813c9f3711f42234f998a6a13ea71bc13f1c6d3e5e09f886e9f2b066c4cf4f939d32140a7c8c4b909413e3e2ad8561054a098a475c33f11d53e360d1817696970fdc5a54b5389ae13745a94f8b957613547b54ec983a63b2275ec1f71d793afe75f812289fb14d4280841f09f93e260fc8e829f0f3cbc2904ec383e63b0a7c2c53512d638c623c81d909891236344848c9b5714a46d546af89aa2e7a28cc67b0d5e1462280c5350a0104661b681191c613e0e29a85209f03135c5894f7f869a3df6203832e97ef135c26d8bf69ef70dc40c74f79930213344be4f77854a161225ac371036612d470c4f758a0613ec12185389ee711fc63f4e9f88fa3a7a7b8c47f088d3dbe4ff84d313f93db626b84db14853dae55384d315513da656f84d315c13d9e5c884cb171d3d964bf84d313013d8e59a84d316653d8653d8f5f89a629f27aecb9f09a62e827adc1fb15f53d6626a8b869ac70f746b14f5787ba1492759c2191d65115e1a3818908ad2b1e5658449158d3d56644848e9ea73d2469f4f51830605ca0c2c1851bb53d3e0c18d669e9b2de42248b749caf395c1c24f4b82aa3c0a7a4c33d1ba1173e2e7865a9e8f0d8c5e44f458bc637463198c471ba13d0e0fc8b269e830d8c6274f3f88220cca79ec4051aed3cee0c4834701f63c9c1694f3989b22df279bcd5505a53cd626a806c9a0f0d8c6834f338126018230ec56b19f6187263fc4051e6102160a3819d18fd00b66b18371036638646c28085005a0be2798c34d06653cbe29282a90b053cb61a08c2d10660c8a767c23d0a7532ae1a98ecf129130f61ae8c3d0ce1205e2248b8e810f0d4c04344318862197a40ac3bb102e20546554c338c9a21423ccc79918653cae583844916053ca60c381749e4f12f40294d0b86a6342a792c5e718ae3c0a791c9250896243a790ca2f089228aa78fc3470312014a78ec57d0ac53c6e76a844d15a13c660a38e4a98ff31fc6784f17844635fa786cf0d1aa53c561d883af11913c4e0fb88c89e2306046748e4a9e1f0d1c6844ed187563b42786cc351a113c2e1dc820109e13c261dc8201099a13c2783c4d109b62fc2782c41106693c0e0fb812492230c1c4884ec38aca3b0a780cb6509b62eda77fcb8b09b62fa269fc1831a7d369e19b8da705e13bf62d880729df714a422f4ef9951a095c5b74ef783ee3a0a77ac18319793bce0fb8c229de304f411c81389ddf024c02f4eed84ae05d2775c43d1c413ba60a38384922324447084ee7827204f411c816c9dcb135c26d8b229dc7051c66b4ee189ba13545b64edf860e0bc276ec30b02aa338222bc43b1822354c319867d18ae115c1674ebf9d7e123a76dc97709b6269276cc4d909ba260276bc3af19bd3b5626784dd15b938061838e0088c315f42304ed39b5e21526aacd550c613b461838cd88bd712842f58cf088af115c2474ecf832230ca70fc43d0afa387c7244ecd860a315c61a866d02463424243845c9d970cdc6924ec9850a062a763c62d1cf13b161118d868d531aa472245518ace1542761c1271d83124475fc67d0bbd3af612b8e7e9d770ab42914eb7853e3ada75cc3071c09125619e84949c1f0864707813a9d6f0a8409e4eb58afa156a759c16102753ac61d2841507513abe051893c9d5b088c09d4e919d2225040fb897c9d5718d41694ea99d42256209bc20d026d3a9e61285930c613a9615685829d47028c4144ea1814624ca6b6c62d1ad93a7e1b58335082e0cc274ec2230afa04ec2918469048e14ea5fec25b17f93a6e18382d09d33105420e83329d2f18dc17940d181a2007274ac191025d3a4e1838cda99cb110421f8ce49d2307e410089369d1f09a46f54e8d862a0bea745c3dd05f513c633d867f1a4a1a0463684f10912049a744c39318a9178634085e09d0f0cf46924e85860a2d0a741c2591cfd3a0612c81749cff060c1e94461887a12bc23085229cfb0dac57b4dc3814a24da673c307028a) (ReplayFast.packedGroup 6 0x110410484fb04861764069820705660e4c13d82870096105c29987570e1614fc21780e30eba04042c085c50a0a146c32e875501b30e341f083d481a717641c9827b000a0a1c02584170a6603d4134801507d6110410484fb04860a14001811d046a081c15981130482034c1a685c702ce03642df8c930202040c12d86c681b303642a286ef04661c5a06cc003000a1d5c373871309ee0362069c27b0006047400286d10b92034c2e0801302ce199c3738713046702ec1f4823301a91b4600180050206199c363c0bb0dcd034e00180050b92170433386e701760fa40694241800a0a1c02584170a6603d400a83eb0882082427d8243040e0acc0898393050a037406185c70da600541f58441041213ec1218207056608d42ec839304f6162400282870096105c29980f504d2199c3ab87550a7e0fec1fc83e10eba090448f45d9872609ec10484df1c761b242e686d08b8f000c0028eee8727012c20b8269050e005414283eb0e5a1c942e383928a67001429945c7802a012c1f58441041213ec12184450b17398c13f8206872700141c9871b0a6709fc15143938e521bd4002824b01ce151407a83931551012e1438015050a0fac0f9800308820014173842900ca14cc2e3871f0e5a1bd438d85d900961b5436384830e56076c2c584c48d8f1014204834706822d8c12b8a808bb30a1400a85c70e5a0a1c37a827d0a661c6c1f587250e3e11142208003000a019421482e7041213ec12184df0dc214f42ae8e3b0d8e1b2432085cd0202040c07080bb0e0e120c11a86e30e56132426280dd018611ac25380130e4e1c7439182eb0bb11b8613e86df01be101c08085cd0d9215ac12c8e128dbf199c486825711b9199e12d825911a1171e2998441050a00540018005050e01941f5842905ce199c38287690eb6013436d8407080a1b4c12d85c68db7060c36cc8e3067a239a369c1831199199e29984890ea20a1c00a8003000a0a140328667090a1d9411a84c5095205bc3994667888a157424486668da302d408146678ea21dac2a081870b8d14ce13f801507d611042998208850f00541f58441041213ec12182868b8f060c477458b8e3e012c1a383410daa02747178bb116c63a0c57244f3822203c206bc0e701ae0ebc7fd448783062962120c005088a0fb419a858306de129c04e81130eb21b643858389009232b206bc0e71572096453c40158412106421183eb084e0a2414284f30ada081c001800500ca1114199844105ce0e9c15a82bd044e08fc120823704ca03d400a87290dde1db43b187010176013446180af867a22fa00ac003000a019408e8a4d14c2005437a87030de61b7c37c86fb0b1607140a2829304de035a00ac44100060b9c5a48015013e004c0578487068e1d9c3758f550ea2039c2e344878e4a01343b040af890e199c05786ec8ccf000c00280bb07621b9c07388d8802b04745308a4d000600c400a86d50db61b7436886d304f201340a28666802b110400182e7169204745308a4d0c1e121c37087530dda1c540738015103d1b8605d83b10dc20514412460f8092012c38f44879186232c1fd88b6850b08241428423084e121a142c28507d61104299c4fb0486081a1f5c421083a0fac243c487031913de29e811d0a8a293453081450e25121e001800500c23b2403243eb88420fac37a841f0e5a107438f84450006001403284151d3207cc241872b041208d427b90050782131424383470682280c57280fb1cfe2a0412580f4890f14cc24388e68a671cb4241872b0e52111419e831f121e1c8c1fa84a70ab62452243c44512023a0c73f8923049615821f5c209046a13dc80284df083e107400180050842019480382790c1e1da43bf804d090e1df4264845111ae09fc10382b5044e090413186f101be0fac0808ccb0a65235e20a841f0ef210743b483c1084211140028e991aee03d43ad8b4901ce0cf446b460f883a107c210900704f208d41e084f709be1114001800500ca105474c8489090a1d8c3b3876509921144307827f1aee03d43a88a4d0a8a039c0c488dc8c1f081c15a822704821bac1f5860f0a7a15141328750a00f1c1424486fca00b000c22083c505ce108c27d50038392023a800c63518da18c460b8f108477001c0028c948197032c11d80ce9fff044406541618302049a0aec15d02c20afa433cf8b10be219c0fd88389f173e2c440820110793e2e0fc81f710913c7623d8f1c85db0f0c1764f6b9f1613647b54ffd87ea313a7fdcaa904b229ca7fcc0ab14d9046623f81189fef30341ec8415074913d627a8e7b0a7608740664469844604ec2928469048e13d429d4e6f808639ba7fac1111a32032c11dc23b01b93fce160844d1a813fc61eb87e29fdf003467a4fed86b6304a2a8c4cd0aa13fae62388509c5f010c7174fe9875630e27f3c24b1a513f962fe868d02ea12442a1843a9fc7178c6b34fd3828a04923cac1830c291e467e98c828f131e443c480bd0f290b6e16d83a69fc304746f84fdf829a1e4a7eec3c31b9d129629184a508e53f6e1a0819b1add3f661a081871c7935860d18d609a2b0d8c0d18d149faf135c6ff4fd59bae3f4e6008dee967b2cf40b94fd1833632822f2ccbd077217927e7c36705e93f360cd812e9f9706746474fc9833a0d6c0764fc7889611e27e2c30519b5073609d81cd0279)))) (q (q (q (ReplayFast.packedGroup 6 0x96406bc0a31389034e05780150482060c38c818d008e1d2c220811d0a061d046db80d30e7e105c134842500b60d342cd86f70dae09f406b828103160adc0e581d504c61cc43a380df03360232069c441015e005412081830e3206346db87410a06011c3a580e1023a0cdc241874703aa13240c5845104d60a2c14086f70e76095c12c81010b92173432086c91c76139c3a4846d08d61c4439e82cb07ca0e0c187814501a62972120c0af002a000c2208005088a108c20c841f04661cfc19982e7031a1c640c486da820733ec07f40af81c207dc0fc8015088202bc1348423083a140c08140af830603840fb81f9002a000c22080af0466090412182e70a06282c19e82a307da312412b8259050e102413c42a381c207e411980150882140c00182e703ee282c19e8429074e1d8c0838a2f07ee0a1a121c241015e08cc02380e103ee07d40fc8003000a11141d584150842019403081d303160a042b08243067a0f843b4861d0df9090e0028421082a03d418e80e103ee0a8c1e283c1141e090c4da42a3800a108420a80f5063a03840fb81f905460efc5208243050d0a8e5dd828d15110906057823301c207dc0fc8003000a1114120841508423a64032806103a6062c14080f50ac20a8c0028421082a03d42228e99078226e41218a288547029c54e4241815e08cc07081f703f2005422084450a06289473b83ff020702ac51740af830603840fb81f9002a000c220818d1ca602bc39684830e56040c12082e70a0623241a38a0a8483063421086f5088a001474c8e531186183c36a81db1b96132433c8240820706340c18e5301c207dc057872d09061cac0fa81f9002a0a8c19e8393082a108439486f5063e040c39185cd0d9238ec29e82590a7e1c6c39782a5094e160a1c9c00308820b9c2818912815f000c2208005088a106420f833305ce090415180ae8483230c1a38a0281c3001422280e107d609042118419083e109c1198333031a27cc0c1839287d7038400a844107d6108c20e85030e82060c38c818d069a0d3c5b189f307722e121f5c01507d608cc0c681830e310fae00a873f01c2000c220874b090612243a3871903aa06340c5828b05021bdc1f88415196e140c3a080b513e627bc4fd83eb07fe159c1d78b9281c3038400a8441023a11140c18719031a121c19b841704d2108c212841d00b60d3c1f885030e82092c140859b02ea327c0c585fd0bea0d4c0e581d5188e1a24628873109661b3c0cd897a890f063400a800308821cfc119833d0e96120c3a381d503160a2c14083f1082a32dc281874113de2dac1d9856716ca10045b743f18e761bdc3a58005088a1d1407a856101ce151453e40e1800611041f880e10546060c72985db05ce0f1448483f9840222f2151c1890682394a070c3f10006001411982a307f21084032806103a6062c14080b301c10a361fd848681c3111420a856108420384382423380060014213806500c20a3411943f987e2110400182e7002a0a8c281820116d60cf43b083b1017e2e3c37e841b074d0fc600a844104d2108c20e82a30a0608040528b8e87271c9405f86f484830a8c10080150882090420e82690a062e3c5c2818306920d345b5818d1f7109061518201002a000c2208005088a0e4c1f8806100ca074c0c582810482140c1e08f93082a2dfc2b080f5171229c41fc848784b61d5a120c201088200142228b851d3231ac1f5833316d62e941ff8407171e0a1c1d8824087e3005422084450842106c2818e7717090e4e1518201002a110400284450726140c1e28f9316c624040c183471ca50e4e0018441000a11145c2890903063a6472982e7068e2daa157c34712010a8e00a8441055e140c4fd81830726159c27582790e4a06346db89ef07d627cc151833d082e1d821f5c005088a31fa1c9c0150882140c4fd87730e5a06346db89ef075e27d413483a70ed20ffc19e89f2855f001422283ab1d32107420a82af13e60f844f783bf072627d42b383f50ef10f860c1833d184a1da43b186310a8a164a157c445000a3a6415789f3072610541d582a3888a27fc4f7818305450e4e1e289fa855f105422280051d320eac26f818313e609e42b0824b02ea17f460b8633184a27bc1df89f5099e3042151c56104963a9a148c0a3145d0a1e4e081f714f1035e3a28005088a1cec2b080f501ae2d22142c28503ee08045cb4285946a07e44fb427b83aa062a13cc9ff03f22902121c2670eae0fec1fc8a1e8483096c3a9423580060014140818d00c208ce0e9818a8227001415140e1800a105407a84451d32005437b86fb0e0207dc1008545171229f45d283f707822e4a069c0150882140c001811d05ce10a4201859a8097029c4ee4015888211141f58015041213ec121804b0b160e4c0c38005050e012c20b853301ea0e4c134801507d6110410484fb01a61c143b9875b0ef209e407381011ff603842e283f1071a152c2e887770f02146c2c082af0522043c38740d3850e012c20b853307d6044c06987530eda039c2a280e082270014143804b082e14cc07a839304d21bec38086df069a060c52640e1800a0a1c02584170a6603d4243839281a70e4c13d804b082e00541f58441041213ec12185d901a6081c15981130a8a1504386877b052e03842c081010a3617143ba85d10866043a089c01507d6) (ReplayFast.packedGroup 6 0x135c22b42e7860a353c78742cb89ae381215ec30b02aa3b3474b42b989ae10ea159c449014602ac51542a5825e006e035801a851b051c7d4812318ae07b46a9428b8516113426f80a3015627447908a05051a0a9450f833d06b2284c78682b183de079c73f42a5814e02ac05189bb087a01141998335066e0d4c47c8a131d3e0bec51682ff059e18bc31986730d2210ec7748cb509ae27940c8862114610a3622680ab0516028c50284df1e42029c4dd83ed051a101c50f428d814602ac19e83230c8a192461a8e69059e342451882ff1d16284a145c3c1074909ee74c83a684d70dfc1b4426385660aec0dc425f839e0272124c2ad0b01090e0a280198426006211dc23b1d3d035626c84dd14f9001e0038d74817f133c26e88808177170c06a40b981721e2c05d87a2817302fc05c878c8183060c060423580ae037415e809e8467331465f4061801600ec031828b00c1089e124853683b70e2480141d5969e25b20e9c4d91b45072e26c8ffc831706241a084bb1d7d05f605580a914e1056e77582e6823b061c2fc81178a8a05d2089c1551cae36ba084c35b033a31e2083c4d519c60e7a080c133180205ca071c0a701a702844e440c38742140a057c83d014a21ea046c875060a21da032ce1700bf0c241858b6080b7060c076404d84ae096455d402b824a079c68640199e4a04c200acced024d000e02d8003003201342228005002a3a6420e802b015e061c38f834101c5016e00a8003078a00640268445000a005474c841d015e061c38f834706822b92001c015083a00640268003000a108403280af0d6d006600a84150032016c02f828d002a10546538445000a3a640e9405f802a105400c8ca7088a107c2b0802b015e2b844ed81fb1641016e00a84150032329c002842101ea00ac0578a4714aa07ec4d7404d802a108420e82348033111400280151d32108420f8415015e03d42b080d303aa1d5a00ac0af0006110400a842308320b9c1d380190482013439282330319013600a8423015e110400182e7084e10641d3801904821d8437f800502f2013403281068033005420c83a7088a001421183330882000c1738427015e15b42b782330226063407a8a4d0e021d8c394804d0db5005600a84410a0602bc00c89d701462b7200cc01501861104281802b015e090c1138db704821dcc135842902120d34069805b02260a0439282cb002a110428180af0486030c1138db7048200ac3b984e90ee209ac0848429069a034c02d8113057214ec22882810e4a09dc37f804704c6037c08085c90be211b423587150ebe08bc0e2815b0026006406e86ec80b700ac0578243002a000c06184410a06089c6db82410ee609dc37f804704c6037c08085cd04d60424214834d01a604742748771022e162400284450ab6097c02d876f08da1c54117827b00be1c940ed817d098a0ac425481990e6d016e02384850e4a016c0c586dd039602340cd873684c702bc12180c3005609ac084822708520d3406980150882140c6db82410ee613a43b88445149a156c152826305760ae414085370e4a3ad426282cb890a1dba135c015015e090c2208503044e36dc120802b04d61d4c165831f15ae02a4523431f83f6095c4d742cb815e090c00a84410a06089c6db824104d61d4c20b87610056102420382cb03f60c3e12c89da85972b5419e8ad08547366456b426b8006001411380c3082e08d4032411d805602bc08e8abd03f6271a121c02b015e0e9c2018401041607543ad84eb0ea5089e0618227048606340c38724844f00ac05784eb0e0a02fc0c680490e5904263bc84eb0ed9030e00a84410a0600ac0578003084a0b9c0618ad115da07ec4e540c388360e9c2208003084a0b9c00a8503015e089c12087610eda0cfc0618107848623b2061c445000a106c2128333015e042408380c2848700ac05788b903f62382113c445000a106c2128333002a110428181d3805602bc071cad5160e07ec4e740e1868e1b62015c02b015e00540018441000a11142118419083e109c17383330e8a0e9c3a082410ada15bc526811301e900ae05780150006110407085030e8200ac212841b05ce0e9c12040c39f1e2932015c01501c21d042208503015e000c0e98243005632dc2008240805703840e982430a7a005400186f70e821104281874b015e00143a283a7085209041a782e5031a1c6402480bb0dca00ac079870901c603060c388cc805702bc00a811d018200ac39c822704921d2427383e70a622b2c1098adc8093061c45c402b815e005406e80c300561d0c36b838d009223a2121c0150e821104281874b015e001410582430e8a0e9c08980f304820acc15c826b13b62c841d98b1484d7005437b8741015e14fc3a6826b0dca02ec2b389d684d7037406080c3061a14ec66e4243815e000c2208cb7080609020e9c015000603843a084410a0602bc39d81d3196e0904200840303ab3efc0ea42419cc22b9c58883b913a10756570825714b1074e00a873b0dee1d2c0578005088a1d1407a856101ce151452c40e1815e00540028445082a1084070873b07e203d42b0825704b22962070c0150e960054210841d0e7e08d4244871881a7001422280f50ac22932057c0150006001422280e1015e09040c18719031a034c20a841d084201840e9818b05021cec07a856104ae)) (q (ReplayFast.packedGroup 6 0x29ec36cc0a313851b5e4fa89fb075e27ba36ac9d1145e07e44fa46d391da3c4c48446d18306239a35dc3f50d7507ae0f081eb07a5146e0a3851a82cf14d421e896b08f207640b346cf89b2354a364c41506591b1e2058c0c8d6f0d1c0c48d0f05a51ac60218e8e8d4b10ec1b38d1a89cf0c142738de285cb112c6fc42db889a0f0c16f82db05c9184e3f782f28a4b03346e685248553112471b41af835e38b20d8c1b109620aa409e449786ce34ba170cbf31a1634620d6c2c7192900d60b28034812b00ec0888095057e098424b4095807606b404a807e84530004170832705f1077613681dd04521756309825c812302442ea810e8cab15ac32a83ba8ccf00fc7b9464188960c3420e8cfc8c3b0c441eb82fa80ab00fc747403582720b0418b800d0cf200d47d9807500aa097a307c4cb00d917e61a38187092117c61ae82f08bb30ffc1d345d1884a03ca2e6c6ab06ce36b22e4c3471c2114ae265852b15c5171e0c081728b870d8c19f832088bf135c2688bee82d700740b5845e8b830c246ac8d928b7f07b40f3851a8b6f051c1f3cd0d1aa62ffc62b83e70261166e19f8c368b27029c2c5c0ab0b13028c4dd402b8bba00aa29cc4db1b150a3623f8d2c85170f6c7064219814e0a3405182190516270405589bb135e07e429c88b71fee26dc2688643137200fc672856d106d14e61a38189024e178c319831f05a626e41d58dc11c7a2712298c4d709a22ada234cfc100fd087e716821f055603221e5c469060a0f2a234cdc515250f9e0ef812485b30d1c6924219851a028c053821905b2112c4de42eb828a0f9a16cc28d06b1086614680a3014e26bc053828b051a028c4e084510516113c05380ab051a028c26881f9137635a409f8155028e26c441b837f08a204ec10c8539027206447fb843f001a3ecc4db8209138614ac23483a50f660eac16c85b70f6200d435282eb011201d42d78071126111a610683c9018a2ee401b86b105fe0fba1f3c2130a350f3e1d483a507da0eac61d428d814614c41f382cb139e0a2c51284d108d20a341e78e8314510f3e1e784f88adf0604740456d860e1506278843a8a7f136c2688be28a6f0d7460f453389b613445fc453187ce0a3414580a30c8613dc26b84d1147d0c7e319831e89ef0f6c27b8dce8a37333c092450383f2286227bc33d09db0eac1d483ed187111a623483e705960a2c05184ed03f22892278c63d0c66139c17944ed8596273a273c3c90fda0b42244c3a507da3fa2234c28d03ce190c1f3c28b014602ac213846907cd10a60c08cd287cf0f9c213828d09123d242f18c2287cf0f9c05180ab143e0a3419e828b014602ac21484e689d30c1c0a28cea89cf109c146828b014602ac2548d351c12354c692842d06aa315c61a82cf060620540fc8c228953028c0558a12894f0d74704448987ce0e82243c33d1e19121619e8ac489070d6c19e88f888db0d6c60e444587ba088c0668e7b0a490f9e1f3828d08821ba421e82c9088911a60fc8a2e888b3cc400843e78516110421f80a30156351c51788c509a20f9c73a89d0885313445174427814602ac4e843f7866e3cfa1f8c63d0c660bc46d482ce87d7343478686391b4d0f9e14580a3015628bc0fc89d087c3068c60c43cf875613c2146c28d014602ac4e8828d014602ac502828d0516110405180ab145e13440fc8ccd1cea231200dc5a10c720c2400d82f087830d2479f43a1814602ac50f439f81462842146c2cb051a0a2c0518a2509a2273c1c9c1f90567060c699428d85660a3462b83930516028c0558bab145d0e4e14580a31aa6136c26b84d1147e37ec520437f87b611a46e7436989b613445dd42b385660d3e05189ca8573159c27642b388960a2c220843f014602ac4e989d113ae13447fb89cd087618f415983c905e619c41848933079e20e2159cff7139a110421f83a9074a0fb416e8c71197e24ca146c28b0146308c0fc8a0b030602ac0fc828b014628bc2258a3503c6110421f828d1b26048c4f48867027e04e46a3800d1fee1f640c888c914323a441a0835d18ed0a2e1a782b30516113405183d914020acc14583db06fe0da41a782b907921134220843f014628344e584d7087618f417987d505ea19c41848a0906a624e441f8c2917e622fc0c881b3031232844ef438d89b6135c5de437f85660da4165834f089a028c5014369869e11341acc0a3014e26d21a7c2b905660a2c1e480a3014e0d641b4833d069e0f644db436986d20acc14583d906b2028c05389b705160acc1ac82b90792028c053830506fe0bcc31b8c3505a20eac6e089c486d30acc14583db07b20d6415c83c9014e2a3c7eb8a9e86b30ae4159828b0792028c165835906d20c141798637186a0b441d584f914520dfe26d8dfe86d30d6414582b30596028c1ec8a1086b30ae4159828b0792028c19e864309ae0d3c1ed83d914350d3e1828d4f1a110d3621d8c35063f311c30042b9889211340518a070892028c05389bd0566112405182cb14420acc145844901460c7c1d58c250c660f6c15c8a36863f0acc1458449074e13e41f68d3509b6135c1ed8bf4859710f415ec40d008a09ea159c28b07921134220843f087a028c05580a7056627444dd8a05063e23146a3884506160af450983dd1e6228c41658a1e863f02ac05189d107920b9c50983dd1462) (ReplayFast.packedGroup 6 0x43e0cd81011bde1e4464c826f0bda0a5c6238325085e043c08a85d301561752090c045080e0cd207dce9f008a1eb4002406989ba1cf2002c36b08fa0014196841d06d6001472882f908fa0cb417f8337008a00fc07d812100d239f412484c9084612e4235831b056e13fc0f9826a8a3f029c257c0a113e911be2378d9686630d1c3d4431b856e0c6c0c08328856f23a41988187056d0ca61a382b6863724b449488d90ace060c6458cf6800b0c6c1b58e9f05f2001407d82c908fa0b1473e8249088e118c227431b8de201a407d81211d3e00fc257836b008a11f47108e27031a106c194831b0a3e16042c98ad68b03082c0c18581068e1e942e58ffa8b0322bc47a87811249147e03481211cfa1a4a18dc6f100d203ec74f84af19760dac022847d1c42147c71382c905f20c6c09d802f019112be74f800508fa0b1467f4331868e23a215bcd55059d0926034836b08fa12cc12484ae82b7061c77640fb81f604861b58cc081f70dac23e8121065a0cc420a80451cfa21841b5847d00d2232c45280fb02b5048619b806906d611f43788e9f1cfa3eb41a48045130e2edc4878a83030e096c0ba85fd0bea16ac3448121056e221a264c0fb1c41101677c82d584b6096453642b7831e3884124868a81f709242c084b3056e1322034c36b1e0a3eb417c82ff00d20b5436480fb00921be42fe8633059e0d1c46280a9116d03ee20283b105fe3c1407d81830df217d462b8e6681f723a45278347030e03ec471440585fe3c141688631182e101437cc47d02ea092c79e46c986d6370420e86f8880b028406042d586d6000c16280691bb211f42238e1f1f5a1d047828405194e35dc196824b066e0b5446a81750b2e029450684d50cfd0b564878a83140a061c07d880702e908ee0018f7080d31bc423e836b1e0a3eb416a88a50d923704202832d066e108c034823a848328140518b6480d3063c17c809b08a20bfc24982e908c6156c2b084b3031a389c125819111ae0b3c0bb88d500d217f42fa82410b56315c3448127092213ac489898b1b62222a034c8d500d22d440e4878691af25bc31842d586d60be423e823b11ae0b54202832c91c73c9c16748dd814a270a46bc44f04751eb605280ab015226ca3d4cc7d0d3111760a6845c8f3720bc0cd886c886b029c522426b83063112034c79b0f0e1eb43d4843500d209aa46ac1870306238a364c36b08fa107436448cb80023a7a452c36b086d219e33f883f830231b467c481f86221c72030c09300c120562808ec31f311ece2fe85f50b5618cc62b8051059e005c09147b19c5e105c737478d87a219c229dc4670a751e2e74c85d88f13060c5ab4781828e066c62f477f894a355c6ea477d82aa0c246fb8dd48ef304cc1a987788ef713346a9477983222fca3bbce151cf63d5a3bacc810b81097e1d58cda80eb18fc2734031800200c403a825e8ee7309419e8d0e8ee30d9c69d8f8c8edf0d74602476d842609643c8476b808a3a3a3b4c60d1cd60f243b3c3ed18791d9626b8d528ec706740804761800632523afc3071a891d761da830305a11d6e2f185fd1e211d660c885c68eaf0cfc7a28e4a8eab002c3a347538836329a3a8c6350c011d36269867e8e97057409c474998c237ba3a3c2c519dd1d161b181a318f11d0e0c38b508e8311fc657415182a201c2122c2451c491cfe5ce820113f11cf626784d917491cee15a816c8e7313746648f028e6f060c118473386c608c2398c1a51c9d1cbe0c683510976176c3d344739c6211ca238c33d184a0b3c1d582ff08e11cb629a8f2f1f051cae0fc84a48e530694683450b86120534339850a8e4f22bc0c0895e8c27088c06743198a6a112418c847889fb00341898df8859b0c1430982cc894b055409243e9887a129211ec2c104790ece22484fc8177137c1d940b987d202ea046c0b90f11017e02f808c8e4b11247c2410384fa040a391c2c51f3514ce26b853288bf137422f471f801e3ed2280c4490a011c761b882f88a33134c28c42898a6a112427d82890a011c6e33f85970d551c660cd835d025e326c190461f89aa35b2019ccf5058a0024019803f11e506fe0c185e30bfa048c093817502e608bc0df81f903fe0a5430f46c3867a060c61286310c6a305c33e8c6d02ea05cc2488123024e0a540df82730ad608bc36147178312359a37bc1830ded1c5645d80a1119d1c4e01480c887671b5c1d983b916c907ae0f589828a07140c5bc8d0315a51b4e05089fc87f30dbc78241fb83f61b4c1fc88e08e23060c19e8fc88e1f0514386c1810dc91c2e0c188e88093060c024470983120d1c7e441dd85260772081c1031c75140e38481f70a051c267ad89cc8e0f0c1c6af42ad855a0a842ae470593a228ac0aa88448e0729cc380c0ab0dff02944d946fd86ce3582238cf99188225aa1f7c3ef1b01088674582231d5a11c47ab421b8442086c15f46fb8016309a37cc47f08160cb237bc18711491bd646a80a711fd07ee36981fb03f222e2379c5551be11bc60218e9e8ddf3e340d18b390bed1bb61a088728dd7068c24b43eb860a0faa373c6a30682022c32285a7029516460cd85911bad1b965ac8c0118c50b9618882e48dc7152c25146e18142234236ec00105db113417643ad9d3a3252118c1a30d560eb465a40bd831236ca05dc0bd04620eec05d865a8db7))) (q (q (ReplayFast.packedGroup 6 0x235c03683e90006235c03684d708960b0464a83c3061a060c4278fcb14ed201e6328c628fa30e9c1d283ed0792310a2a6c8d714ae221c036454b91da1832068c0d10fa10b5616a8d36869b060c08b861481a303441a6838b1ed6235c2a483f51a6915260558a7c869b03441a68abb14ae151e0c1880714f506ee0ce835b0376151c2a4854d09463414192454786b6067408481770a8e39b20ddc19d1832313c2a581ba92df028c4db4947867a122a06bc0d714f916260018588850f07e41434923814624c248fc33f1a110d36068834c91bb3efc60c471194f21c4453e48618006292c4a3833d18523844426472987920bfc1f74711867a060c71e45ed8996134c55c434d91ae0d342f6845d0c8517b67b58aa909cf0cf40c18d350c2a1514669411f823e07c222ec4d71ebd0d365278a5909a6190a068c45d14ba0d340688a49150a08342f6445d88ba139c46e45ed83063ea2273c45d069a03446f08ca3041a36e40a384d51a2d11761a680d1041a117452b8a69154e2abc0a381310bda18f431984e71fee2a6222ec34d11ae1c4422e461b867e186a388c8d7123e24a224ecf490bc511765228a4f14a2000c16388cb192a294c19e84bb033a1ca422e8b51128e1274426434d92460d3230fc33d0d860e54744434d81a2083446b871114ae2a2c55382c7069a1a7454c8a7b0a62187a1a6c00314d237641a68ab48e23034410688d70e22297454182c700062924036818309960404544819d1bb22a1a388c8d70e2224a23b1cf0b13751c4646b80d112de0834430850f0ec60b1c3884861949e292c16389b910c2190a4dcc0031bb2294c1ad8ddb033a303c323496f91ae1a743b1cd4914e50d360c1876281a3235c068834d1532295c5348a8b12de2abc0a38a7b067a121c7668d090bce18d46898c6d03c231724b7c8dd0006295c55382c7067a29ec30f85311bb225b455a461f954e0cf452b843b188e187c55b8f0b1385187e00182c71bb2214455a434d81a2235c30f8a5d069a1d3e6518a62869b296c26b834d0ec9187e30f874f12de2a145248147139629b24b7c8d70e9e26e44b749cb8426135c68b49b980da135c53a8a6f1317051c1828d6a92df293c5288a4b060a0cf44aec003058e2b244658c9514a51d3e46b874f1a9229b23a7c8d712ba1d3c388850e8e9f235c1638a9114e60cf410984d70eca1d3c68b843b186a0d4409f8145188e0b3c42a848b05fe3ebc4a647118006376403684d714de1c4453b496d83063f224b5c4d7092925766a48a4681a30344491c8dd0c3f3fe446b80ab0c3e26ca068c0d11fee2a9a068c0d11fee2a0a3e8ca6d014626d2068c0d111ae1f4449189299a92296a491c8d7123f01b426b8a7514e6051c0c1895d04dd0ad60a382b48fa33fdc52745899292213c61488d081a3235c06887d10b122a2c55b87d3875e133c74347d181a214f446b85890fa21f4c52b8a8b154e2adc48ac31f037d1626068850f11ad160e10c8a6c8a1f01b41f4c4d7099629e20f5c58914e5034600182c30a7a235c26f8dd901a23cd455a87d10fa6295c5348a8b03061b0c19e898318c60e4464340d180060b0c6ec88d701a207ac55a806d09ae29da0f5c1eb0d3a2a0a0f5c18f06a6235c0f58a5714d2060c0ce8d9083d7063c1a981eb00da376c26b86470c9a2ffc2cb8a5b0006067462d8c631ea2030437d894683d701b46ed84d70a1e191c34884a3033a296a068c00305863764068869d154503460688d4914ae29a40c1819d03d6040215ac2131a2d08fe0a28d1681a329b452d8a4714e6213c0a28b590bde09ba066c0cd027e034210dc5231d4a18820afc5350472058c0af821b078a0a2211cc43702722cfc726421b84360afc75d813c82cf000c160853519fe059c7e382b5047208fc29183e91c7e1bcc2c1491386223a2a38bccc90e2d18b63168e00921f04fc75645598ab23e0a3bec77d1b561dfa47ac289040e1402479c63917fe0bcc723813091df36946ab8fd291db0f5c276c3c309d9235e46b8a7091cf39e46938da091af028c4dc445d86161172469c7d506b6347223ac13911a611d246ac2231f49125e0d284969197086452344018802329a283c3050909127661480c088b71274283845a8eab000c3aa426b867a09aa452c3c90c19222e52380a3135d11062be84408bb30d6c0ce85d8910f295c26b8a4690c3295c2658a548847108c19940d988560362404c0030011201e26d87a584b2334a148c0ab05211e1e05289fc8ea3096426d8d3c823f047c68b474794e21cf605089f28e17096c133820114f11be60718a468de330ac4ff46c994fa1a2e05089fe8bb30c2460d8da08b230d040c381230bc62d5c2d58c471011149e0c0859088831484767852683ab3d446328dae8067003467e83131caa11040628032819f0f7406741ad892606740ea409f800606b202cc00d0fb100860eb80590042027a22ec4bb08b917562ea825704b62df22eaca6f04b22a6a2e9c00d1f65172e1df85d88b03061c38544ff801e1d1a276c44d1eea106473544c9877e36da244c1830b2111766d08c8d08b911ae188844b08e5107618882da866b001419a436b800633fa19ac3d71eed0cb60c88e0a8637173c07f41cf997e01045f98081039e2d3215bcdcf07b613b214bc64d0c6a3772137c64d0ea109ae1eb84891ce1092621d83671861) (ReplayFast.packedGroup 6 0x1f2c3e48128829b07f4004844d0abe06f427e8169089a13f416084470716235c1e2841301aa15540a681471a1a19cc20e8af707ba3a2c25682ff1df6148220ec0d51a1a19cc0a3841c829b082c209884d14b229340a68fbf0f3915561058a5110ae2ac453a814507ea09643ce43c5889a13f41de84a11bc2051c2aa83dd1d160bfc77d83c48aab1a1c3398c6d1a1a137428043c58582113422385210aaa0f1427d44a194a229d4555818309ba260a1cbca511496294c25d819d06b6128469888210d2e0e5c626455f837a07f440a8a4f154229cc0a387631542051c4e18aa509a2157a40ac1fd00121f661df8dce8f9f33243954711856a29da379c6dd0d730b0430ec00d1011157e6a98c570abd06f638081bc8a033d3c42744598b2e05d2171c35b042e191c19241bd83fa002446b81bd111607fc554819305c5059e320831102cd0d3605189c085c7354c33f8c570b2e060c1a68d67066e19e442a41bd88960b0446b876105c611640de823787b61ae2103c53507860a247cc8501040e1bcc11b8522837b2a8c0de8a9088b3190430e885515460c860a288ec85c7112c1608761149e294c30e819d1496085c1ad85f70c8e1a8c1908c63119a0cdc22c800f05c6363434b441d9d16107417f8efa83fb1c040fe441d87ba3e1a16ac38f05e507f60fe841d151a292453684db1822305c16a441d83fa1c4420e8a4f1542051c53987638326354c62b8f0313751c4646b81fd00121c4452781930876354c319868908e21d8c55247cd83123b04091471183fa1c4400441dd8f9a077455c47cd899a134453e477390b6136c427471191ae1dcc321818303e61c443bbc4db09a22ae20f2c18318da165c09381e502e91dce16388d714b209ac52384db1496382469a8d5318220d7461a8689182e218408e88cc83bb136c53c41939552136c5394129828e060c6a98c1118be345c62b8c17032604a40ee81748a770e54168421d87ba3a2c3bb8df3043a14ea0fec70103f901661d7849e8007000c02c44ff800613fa0e7c003039d1d0600187408df7000c37d43ad80060eb2379c0030de50ef600183bc8467000c119472380061c8a3a7c0031fdd08f6001823c8dd3000c3744729800633d236dc00318511a9e0018dd88d03000c6a345ff80061f622f6c0031be117ae0018ccc8b07000c65f4565800632ba2abc0030d4d14a60018cc28a1f000c65844ef800617fa223c003088d127e61284798c6606fa233c4cf09ba29e21bec18303e5085e0ce835b01a107f60f581fd0012235c10b8ff706fa10742c1442d83f235a220ec8d709ee00221bec003058e32541be8a7f150a17ac543437d867a0df40a3818319c23afc18284bb15290ed61ad88f886fb2aac4b68a928573320465042b58306021210bca4914a20cf41358a4b060a25720fec21703fa2a0c5278aa514e613443b1424387ba3a2c2338df2844f0cf40df8633188e30941678ddb06460ed41be842d093d07f610b800911ae089c34e81fd0b0613dc46b41fd80060b1c29e8c9503fa0cf40c1824315661f343e7891484873f244c18a9709a229ba113ca491196000c19e82c7192a294c0ce826b14960d6c42880d10c8d085e00488d7042e2a0c1138a4e83e70cf440a83ab0ee632142b281f31c7d089e1138a91067a112429a81831f92205455183ab0afa37cc6128523079218bc10688f2844f000c1618dd915463e8c0ce88550306323a10bc00903ff0f6c75841fd950e29fc0dec19d06b63d442fb80d18d223e42004c0090e9e00240de8a4501a2235c0fe84ed14ce29945348a6b09a619ec34089b104020ae20fec92914d106f6004874f0012034452281bd14d229ac22589b11fee297c0fe8a670e9a31b477a41fd94d60b6c394860c837b0024534892911ad002600486da81af07fc0fe81bd042d00263808008806f0cdc33c400991160024068803701ae17b4686867f17fe31b411382130262051c05189bc844f29d453c8ee31365035e0688009111600dc22e80d715420ad453940d78012034444584ed006f090c2878037062e107201bc0d708ba19ec340874d0bde31b4225841d001a0c341d584ef042604c409f8479044e00da277ca791366080466b84ef027e14a2287c1eb08960f0c18682db05fe143c22e81451a1a08fc1098ded14dd0b6e1e1855705b5090e3208243083b117406b841d0a1f213c0518836883b051420e874d047e31b4109850e883b05144e0801914f1090e320841d14e6215412189ba869b10ec623834d0645157e66b89ba883b0c4422583c3083a155e20b82de8a9b0d6c602400981a2235c2a6888700122abc2ab8ab7028e29ec298867f18da272a2abc003028e11341de8ab50976062c0ce818311b63d445a8800f0bee0cdc339855f05c5002646b8f350011143e66b89b28013235c004850e8a972ab40c180851565002600188870a9a034416088d70a9600344e186dd0011152e001854b077a155c42b885310b217ae25d835b033a17aa2abc003195e11340a289b907860e9c2ab8f748a97152c4e1caa1028e26e2443c54d01a2221c4e149cb824a07e453d49c38006112c1608c9513862ad40ce8f510bea315c7798a7a910f03442a6870111ae221c50388550c8219e454883371396000c1de896d1545281e0a289b91397183c55249b980060ef455188ed833a2d646008f50910f)) (q (ReplayFast.packedGroup 6 0x3c1479f8353066e09a447c81710cd614c40cd8f0506a63cfc19b826905d21f2c3cf85730302028c51781f9188a049c18183010bba178c31c85af17fe16ac17a80731f3e013c219881b0cbd05c619b82c90ab6240c3cf8181171e27d405d82011909030619a866702e20304212840b07520e9c1ed83ab0846228c4a9845189ae0b62212c94d08473f540f68de882e3042c19a8667018229cc20583a907b6252420583a907920e9c1d58fc514ea102c1d383ab07520f2416288d10e560b6453b86a707d1042e19a866708fe14f409586c71e0a3cfc208804506a609a42288581031a108c21280f501e6092c08581711322001473f899f036e07e40fb81ad0f42040c3c741718336352c0b844519e7e09a423f82c50ab62dcc481836b000a2e3c2288b8c8d8f199c19a88151042001436388d91546060424d81e71305208619a896f102b0cd43338a730d8e29ba380c97108aa21d237fc87706422dda02ec58300ba08ca333c6671b361bfc380480788221f4479f46ff9e7e1bfc20887d1808604442e8479f88fe0b141b54651830205143288fcc8dff029405586ff0e0224dc17487cb1e7e10440228f0506a6066c3cf47cb9e0a0114208847f08463ad41bc479f8ba227f40858c9d10c51c063cf87008dff02ac3e583c10f3e1bfa3e5c0ab0f3e1f443e547d98bfa318a3e8c0450dfd1f2e3cf81c70f961c0479f8337072a02941698937117a18c40cd81811bcd1f2e0c180a5130627c474f89f88f3f0e2c3cf47c9860e0fc23cfce65066b029c19a80a900aa12ba3cec19b0bfa3d4219ac3350d62181a3cbc19101050cd619a86428ec7029c49b4335866a1d8c2a480a70f2702844fb473186ce1cc23b1c0a70ea7028445e4749814e1ce605089ee8e570d9c69d8c628e230efc6e046f586ce06943cf46e3830637a236cc0a110791ade7068dc107920eac74942a5828a3b7c18382a48d2f02a425746879f8a27da19ac0a9066a0a2c28f4335866a190e05380a1126d0cd619a812b058a066c303840b014e028470683c90c8627ec4fe88bd099606046f446438142029c3538753036e27e43b880e501de1e5a303c0a90a3d0cd605483348bf7066c7a8458b801e0d2c73b844b196d15860ce8c5e8ab72e2c481854912ed13960ce8de4866b0cd428f44518312126c228898289c721ec22ac1450911114627284e30d6d0cd623f833508a2115428f4531814624fa24dc181100e049a22acff700aa1ac422a899311560604042445588aa154448b44558a921152228c4510936152a228c47f0a620cd6205823b0bda38346e08451083e158419a855a88a3114402a80df0dea37041d58e0d0b16029c1ed8b7a8b17029c7a68b610a8f132c16c45318a623fdc24dc0fb093514c629885470a95154e2c98b728a97029c5b94547828e1ac402a854b0a8e154c2af89970a4e24722afcdc10816155620f8eb48aa7135c4b98551828e12222a5c9950a9224622a3ce0d0d62151c3c083db132d15260c08fd08a8f051c6868bff0fe21e044b9453188aa03ec7fb8be68a430d6c627451b860a06f222ecf6108ba136c55d446d861211b2280c1e703da146a25acd5318ae36ba256c3410645062e0aa818a89430c1c76f8e350c6d11be1e187d088cf084c087446589ae084c3a4429d853a0452122c1811305064e18381bc81ab03540c9416d848a05b21d6cff70b163fdc381421b8a6a086a004c00903fe162c38141eb85820ef41d640cf8c42088c57b88e5019d0026004870111ae07ac20083e908ca01b436c43e987d214c453d446580da29ea14bc33d052d08560d48214883b1c7425a846f1b09104e33f85971a1a1a440d18f8d1e820d8c37143c58432111a135c31f1a7d0026445800904d6151c55d429b8bc6181c0928dc903e109ae135874d18da165c679426b88ba29f433f8c6d1de627120fec35d1dbd05a66238d3e81af154c192400981ae328c004412f82ea17ec2a84009825e035c00487d914c504be06b8a45001204bc651816914c504be06b8a65148a04bc53581fd14ce3e2452d420786b610ec627863d08c907f606b8009148a29741be88d6825f035c65180d7148a0024531812f14c6060c7ee8a6714b607e42688d32825f035c522812f001205a652e816911ad06f61788cd90c760eac3248d95074d05a619e826b14b6297c2438d0903ca18d2097c0d714ca00245228a5b025e29740b48a6309ba354c62b8ef3136105a6522820714ce26c4268814d99923bca097c8d70156298c1be8a6709a2190a094c44d088d035e2af81bd0012141446b814d025237846dc80d70156119c1e240d79b72119c6a98c571a1a2ffc0a38131025e02ac14d87cb0f9229e442784a501ae364a094c55f029a00240b481fd1bc204a40a384671a1a08745378739136d08765ff86390afa11ec098812f041a064464b8d0b096d04a629e8467025107f62af81bd1b7105a60fe8009029a06f41608169043a1d820b4c00903fa06f42af814d1b7237842338169072f0f7472a41699aa6315c0a385010a963a2c39582ff0f2621620a6c55f11ae07f40de814d072e03541c584131b7237846a98c5702d202ac06a83c58876311c33f8597028e29f41fa89610f023d441928cab11a105a60a3820b02d215241fa879d04b214021cbc53d077a12841cb812909ba1c42094c14702521ce415a89be8253) (ReplayFast.packedGroup 6 0x28c0c0833f14263dec6e887d914591d265b28b731ef6063c1a98734884b0744080842501560404052869d917a1bec4f844258302109405289ef140213747bd89831411109605580a5067e06044f88f7b1ba21f644fc41d1800a13a432c41b58a6a01040958111000e01fc1a981911f7a0744212857d036913a600284e88cb3287c2e7c0a316fd159650180a316c513a605280ab13e510c650986fb11890ede1db86590b9d0ede1db80050e9200221dbc5cf0d3a001400483b7014e028427485650142029c16389f90d4e0cf42184565837a0c1c41e44e98142029c16381010db622f419f870913f21a9c21844a181ca014a218c0a1014e27ec15b860f13f90ede002856500110d0e25081f709d2339c4778343076e10c23e5c90119a22e123e0cca90c7a3b7a2c5c35b0b162d623cec351031a1c8222fc45f1ecd1a763ce869d0b9f173c002851f8a3e00223cfc9031ece258202ec05d00111e760028009014e114239acb8d1206067419f818101d91bfe2688be081fb03f432a4695801e0b922e7c0050a2302a4004450190f21b6c48042778a0216da080c2770202001428880090156028c2e7893f0fc60f6c4a145cf84ee040405184d7000a01b449e44e3814628c224fc18107a707bc0f383d283eb19fc21d85ad18da18cc0fa427784ee0402230c3db14350f96163868087af3d24509428587b62eb20fac181067e049c02982d3059e07e40fa80ff07ca173c1dd4101800a0404142897512f2051c2888009056a060c4bd812316ae178c2ef8c57049618cc6238c171aa605cc0c8831f12fe042c307897712fa13e430083c312e10c7e23d857d0d2a3c72142c55102020014288800917020c7c5c584f90756066c3ce878f0c6630945b383c305090c7e080829d814a27da121cf8b024d040614e847b08c2001428880090a7a090c08087bf0f820c7c4bb82c709f21a9c2f683ab12fa127c4b8431f8f821efc29e85ed0f3e25c2080c53d06ba0402121c29d08f611840028511001214f412187bf0f8225cc16186a712fa183c4bf8ff10bda25dc02c897084870a7423080050a22002412184e305861a9c2fd81830dfe17f42fa8c571ace21ec44087e30cb20f5c18f860f16d9138e23d8b730bf617f42f6831f16c1090e14e847b08c20014288800909c60b0c2fd81831e6a17d462b8d670dfe220c121876089c717ec2f685fd16c218cc6238dde853b1184002851109c60ba4711829c8e4f370c4bb429d853a25ec0ce818300b6323c19b833d105e19e44b8429d8a7a04060cd87270bf6060c2fb8101167a16bc14e80728e03193c5b944e388c2138c4bd8973033a060c7a885fd0bea315c6b3882f0c823d244b844e388c2001428880090e02138a37fc6410e69138e37f87cb0cb2190427147cb8bf6060c2fa859718ae359c39a887b04de21d239ac5fb0bfa0b0c0c7868106a63d247ed88fc8dff066c09581b706f6388c39a8fdb0dfe1a0447f4701800a1f2c3e889130fa63e8c1be87008fa717ec37185fd099e0e746238e0717391f460cd8e2316ee060c438839d16791f2e79a87868f431e345cf479f8fa6187a3c6c78d09aa338a3c7cc691ea11186002851100121e3c3f183c912ea0b1c7fb8b710bf6060c37185f71faa18e410682f506a638a404f86a7170a132c2308b868f1f00143b1c71716fd1c9e0cd86e31ea20e6c69d4717814a27ca363c3c90fda3a6a0dec35b0379199e225809e8cbf028c49d4511814214443b1461d860e13c22c5cc6f1dbd0fe61fc8c208acb029c39e43cf879e0cf41e48c3e8a97132c5b54511814e144227ac2c70ec20f6c6e784f51be50dd61e48645074a30d41ba4511800a144439e852386ba03aa288c6071fee114224ec33f1d55114605089f0884b14d47c18d430a4508f623d85650479108e31d8c170d5503be26a84cf174503ae0cd80ef0b5e01cc07480eb18f103be2fb864701de320a208c47b0bd90fe60d2835d0c722ffc34886710a22316a19ac44b05bd03461b381a501a1078624e8d6681df03bc192410b89aa13744bf405d8152152a002c10b00ba102c00283a71d1e01140f083bf1491078602e8e8f008a00147d8840b074e0eac1d48a4707b6114452b410b800a038a02ec10b00b906b600686e88217001433380c18146274202ec0050cce2b5a002c05d08223cfc3e8800480bb00143588593000a199c0608f3f07f209a45c6805d16ca0d2c2c086e5028a1d3c43d405d88223c1479f826906da2dcc1fc8b8d066e0d4c16288f917160174481879f09362e3c10089f48183001435883350cce29ca002c0c100aa030419a8667058a042c211894d1e0a3cfc1a983370696261c0c18005132224443408830800b04ac002899f0eaa06b4418814516962ba40f08c5e8847199c19a80c1021609de0c18422821725dc08582771e7e0d2c5b2427788fe2a0c2c585511541042e0cd853d14e63cfc19b81831ea217f42fa863318ae1a2416982cf024e124405b83e504ee13ac32a40c18cce0b14060810b1e7e011413484250cbe261c30e88af0e4e20c40a2871703de2d5a32fc6670182042c79f826908fe0b140cd865f1ea217dc5ff8cf11e46111a32fc6670182042c21281810845109679f8269008a0b145b289770c3a138a085c667066a0304085817188fe0b141e2410b94e6102c1d383bf14d90306333810b0182))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21942b1402f9d163ab4111802f1c2901de006831305860bec17c880900f601dc09e80c519a91d6e3ad8c470d451d0e25d874292333d4c56f441b8eae374409f85fd0eb204e220bc03b082e106c79947a78bb606341a887a680733a3418a818f00723e9222fcff708be1a4a408c19b1b39181e7fb860688bf3fdc22f8b1309ae2b5a22fcff7000e3d4c5a98b2a81df03bc22f42a79dc22ed426b8b64844b067440840db822201042c18fff1a32036c00f8225054e01fa48bc0e3001124561fd825b1cb5021e60c8c4f0322021a479c18319ed00e60b28e0b018a00e2477c219013d23b659888f113ba334455e48e587da3eda376c85f107a335c4404079830e1bb201cc0790071236e265897c8dff1bfc5c348ab89a6135c5c448a39652028c4f1486189ae2182443c0a3144d1f3e26887ce90e30624439486189962e122f0c5e11c891f2e3e589f290af028c4e748558852230a429c0a3144921360518a289043029c52c4815834614e239dc25907c104ee0e6813b0e762262409c0a3127120466018d208fdb1f647b247df89962b723ecc4d709b626b23e9c0a313b51f465ce84cd17411f1e5cd84cd172d1f1656e84cd15c11e7626d84d113551dd605382268e9714cc2f34749834607520d5c2bf03561d2a39ec73d16b6134c5ae473d899a132c5af470996da1bee2698b6e8dcb064429c442984b210a2297c33f0a5d1b5e4b480a31269152e2a58b6c8d3b1a8c1a0869900d6052a335c4d709a226a230fc4d709b62fd22f3c5e7099a132c5d345e79746134c5d245bf84b21d122c6cb250146277a222c4d709b62d7a1ebc2c907ad0b6e22682da82cf0884222415f82be059a077c4dd01dd08d600f82348b170fec12d8d2889572bac3778aee87b3135c33f42b583ee09e213bc403194d009e161858307ba3a2c7ff80271fe904060038d988057001c0608ad6800f001400380a7001204041a1800700560ad413b866a85d7029c0044097812e01fa13bc277000d021647e86db10e9001e00382c702020014175808507b200142c584ab02021d4c27787388b17262c39e44ab8202001478c81810bba3ea46508639041a064417080090142051c2c889f287b3001c1638101000a12ac175c2eb0011001e04282b5005604045c5814707b2240c2778b65060a162c003887b13ea1dd471a83530bce3a545f9458b856a001427443d9856a00145bf802b1716051c0808f19030217747d48ca10c7208340c882e107b113a62578008816f02840044085816e3fdc042449b814227e2042c49b010a02dc080800516ee13a447f89f101420024088840f041d13a60158b75028e001478c818112c2178c2ef8c6d16ae311c60b824b0b8e064418f8b7b09962de41378b611cd6103c1ecc591001102de042849b056a00ac0808b8b16e62e340a38d630e3a2e4417f852b171e0ef46b58b64810b040400283d900120d0c15a802b020206745c5808503021bec481887b09de2d944fa8b4b016e239a1ecc101095613a40ce8085030202841ec453b91fe1b6c43b43d993e222f434e83d909de20f41d289ef0756239a274c2b5095d12ae015879289370ad4002873d00122dfc3ef8b70856b02ac15a4463920a1b6c43e4205840a1f1c3e28ca4856b040424d82b509de36d215ac463056a040400281811e323ea465085dd041a064431c80a905c2002224dc1c708c60ad40808005060a02a400482b90c722ffc6f184251a250ae6317853b1a19001e088803b0db6024c003807f06a6064415c446380560a72210c0410d710ad6052802b020210844fb89f11ac60ad44fc4421884210fe79a89fc8863051c4b04421800a27ca1f3c35b07310f5e36b80bb07622e3a1dbcdd3171900ae08083b7068600aa18cc13f06310d0e16382eb881e13e410ec4210465080e0a281b58b7e0f9a015c20302020edc020802b0d7208740f08145014613bc0da88c48483028c50f421d8156080e015820302020edc02086b908960b0443d814509de240c38687611719080e08084ef02020edc02086b903a2051405288bd03021b940e7c41113f106d60c0896103da2ba2098c111039d00ae0da8203026215dc002824103c20bac05181450b1628b4015821d17fe1fc451842eb943e204c40881f705d60d0a120c1e101460014080824107ae060c7f14241828a287c5df81f71e060b0c17585dd17b22ffc5ac824117ad078605188448263080c0da8b65076e040400281e110f6051418389f51c6a18dc2f38da5026210961e4820d1a31078643d8b7f16e6060c0f042038156080a120c3710e3a1d842318e488407080c0e342178d4e2da2101c4e9067a10c20e8c0a5107906d60da8241040606d61db81d1084a126c08080410b1a085c05188c502221a04049807f032207a426b84d114620a440da83b283d334340f48c18842f163402089030d02024c21f8111000e01fc1a98191042e17dc3238177064a092c6b9421783220d4c10b8f9709562e322c6c0410a7a02ac05288bd0f8e1f14088809301020d4c1cc84cf0c3d0e666868c4f0c720e6417a449b893616342bb80df093e07d605181f48b1b011c0028b6513ea0cfc0c087090bca2e345c7879d0d4d126e05581c7067e10c62c68395073a30e2212c1d10202109424d81010862028c37dcb730df6240a24dc0470e921f445d48a051ef607dc24d8bb28fa3) (ReplayFast.packedGroup 6 0x28c56f42a1894a087c071425f90ae2b52119c3c904bd015e088803b198e08cc141805704ca0a8403f42df84b2028c4ec893306ce1bba071c0e31115098e3e98ae0837301e40dc421f858e10340e6c21d074d06e61a78ad08193255c36d88de804b088c3108ead01920734012821f022206e2064c2231d5a0094064415d84c60572066c223019a3ab20efc3371221043e6718ede8213132c18a407980f22b6c35080798696245c03c834b15aa0424087800312b21da456e81df0fc62b843e2841283bf0f241ed87d515be18f4654410f8696245c087810900f2217c16f8abd0bb22b6422581df05c60fe61f68e7283bf01e455e810908de2b741a58adf03be0fe44ac41df88de2b7427781de85bf0b7c56f830f84460f6c29242df88de2b741ad82258996307a0efc4cb06b60ba435f82de821f01e41a58ad4821301e40848ad681af096c06b41099b3201e61a582eb0696109c27e807905d211bc084837b036e082406f835b014624cc4e381a30f5e077c112810e821301e417484ef0432028c16f89c707da103c187810880f3142c17585770d721b7401a85eb014622e44eb89d309a201e22bbc5eb06b6028c41c89331172068c04580710b6216bc31d85f70faa34841e487e313b5142e28582ea8ab721a4297c4db04b215d406b450b822213bc1ad82e90432028c16f83ed081e310c4ed83c909b6096406b86130aea276227ec34b10ad0b7e160821d022201042e882df06e604c21a5c34b0fb913261118d18869713f41a5842708d2131a24bc4dd1f010d2e1a5842709f90d2e27e834b089608ec264855b092e09643e9449789a219fc2cb80a3009205d21a5c4fd092e142c01f834b1bd614bc2bb84d11a1a1a442eb873b1d41175e58c89670976117a2bbcb21102a258a297c00f1f41142e27e80a313a6275c02484bb09a23eac24689af0782276a10dc223043513f64e485cb0a1512363bd85670919129621382a2892f125c25284c7092e11a421344a5939214bc234850a892f1f742eb84a5092e13f22adc0a313ad13f600287c509f914be0508a468a17029456b44fd800a2b840ce844b1a1a18e433f859717fa1a6452388e10e3e0bfc17883531efd1296174831d01a6129435044c78146029c4d744a585d20c74069859d092f00143e9819d0a7111a62068e6a862f112c00683171bf1117e1b38e5e834b0fb473540d3834a2b546cc8ad708fa0b1422382cb01a6232a21ec47d007e1e2a166c43b0c7a18cc16641a59b3206921f8c3f10875102619b8e3c834b2b5437c8abd15ae2b4c56c8adb034a2564206840915a20c14163819d087a217c36d833111c110f612688e6881300143a78e6b10be1f141848fde834b2b640d28ad1060a125a1f7c3530d950f4e20686cc834b2b6400281a506ce12ec3988d31114a1f12044c0890f2d0dde26983ef0fde2d0a18ac50b1a190bf61d58dc085f70f7471541d3998e04446e3418f815600aa0b6c00105c903061118ead039a05b470a402b80563fdc060402b831e00ac05182031fee27920c7c1d305f6063c7fb85eb0b020f4a17dc1d3031e17ac43380a31fee23120c7cff71ea615da05cc01d01721292015c31d0056063a0e9c31d05d506c60888468835712e4437418f9fee078204cc2fd013102760c0883f1a7e0d1c31a868f0b56124402982d30762040a01cc315005a3fdc3b1402d8c0e0c540048039001a19040168ff7058617ac4048041013a063c26c81ab0362001c0c089811fa22e6a0d8c2c91e3613f20d5c8e1000e24320c7cff7062a00b401c86410c0e00242f582c3001a2024020809d0c820a746a980a518ae063c78c89c8831f23843c088a6813b156c56b4039862a00b43038009013a00e40c7833f03a604060808195814a27fa0c7c1c700710276334803985861a047fb8b6515ae240c19f81810eda2e2c0c78dd106a617f439a8dd71ef625da016c607001200b418a8ff7007219dc59540398586003440480410bd6190418983151fee13f417d82f9087a0d4c01c837703623acc0d582bb013a3354062813d032236d41a08d6e80732b5c3ad8902805b10240ca8039005a1ad201cc60700120654161868108121ad418a80391f86131c22f8db508362b6c56c84bb030e1e9a20dc33f0835117e01c8fc3098e0c5400982c3010a2d9c5688b6903021cba0cac2c30c0e00243408409062a117c59287e90fce25a455e88f103021d5c19f8dd10bc617f409385c702ea08bc0ca819f04da35e430881d304b9117e161868108be00bc297866985861a046da445f805e117a2dbc33f0cd114be29784d51231117e7fb8ad111fa0a9c4334409862a3fdc5958b651fee0c547a98ad6862b02ac7fb8241005700ac10c84fc805702ac01541f583de07b43c8402b9fee102422f8607127200ac2db833f115e07d458a8b0d04b2063c1a98c77033606744af8f7b161d07d67fb81f50d263bfc78383151c7204fc3ab48af9fee1db458a84db0a5d1db60a387568b6f3fdc474892d09b6096460589270b6e24947468f7b07ba22bc3b6892a8b6f136c2db402b9fee00aa49cc60705861a040044935814628ca204c0ab081124a626d84dd176d117e22f80ab1fee247605189e490cb060438d4563830205d222fc0ab005e102422f84090c0e00241618ff70d02028c29788c488133fdc2bb407b887a387c2be840906a6)) (q (ReplayFast.packedGroup 6 0x85402081110a1206bc13082bf01e20414008402183663bc45aa8094802b025c252826516e63e840108b8d058a060c00a8b8b097601843a786db16ca06a44814061971621ec1848080802b008c23f8fa7042a0a040778fe11f3a058c15f8b65171e060c10489f5078e02ec10085e50f46005419b818d060e018443d4281971e060c33f8c6d024e32f436a4265812e008c403857e83a7135c27141a9860a0ca206eccc907f1025e3d68807004502361148b0e810708a458e407f80423e8202bcb6512060d2c31a8e1a805306cc012c111008201fc7e08138804700a420e8025004612ac5874023804600a40678229004600942df40238052009402b89f50056008c50f405780ae0c7401480250056020c56b4057804a015c2e7408188ce2e2a012c7ad00521074020850f004a029401480810082107405589f913fa27cc4ff83f51fce074a041c029008200e408881af03a60aac707827f05060a0406e82bb1f760ab420a8183011902063d680578052008e1b682f90e52360c011836d0532015a014c0970d5a1eb40418081012e00a4356405d840239d2014c097010601740d48029054106a604180970ab606a40528a17143627c4508857504b21aea0d4c41f012f020c0d480970a3d06a604180970a21020672e8080812f025c72e8097035200a60d98e0b005106a604b8e5d0541025e0d4808300820444040869305421ae432c809704ca0fb429080870a5e09641b94265822201041328cc6812f010432c8111012e1a4c28483df1f4a064415683ed06e614e42908b8c86e714845f641a9810606a4040c04102220b5c1118ead0e260dcc04041a988260104041869305421ae405280ab0a5e101c4fe40978352025a209c41311aa0b5a209c083014a02ac4fe89f9080f27fc2a689f287bf382c15040298366361410d8041022201fc1ef80291ffd086e6c281b300823b9c0eb8dbc836336140d9804106be10840d840838106086c2e185528437020c7d0802100f2170c10d8407082603547808eff060a12ac23a85d70eaa136c189c313069618d2209cfa1004201e4162857f082614ba203cfa100421d3c25585b101aa3bfc23a85d70612136c43d421b8106101c2e1821a8bb31c1c69f45d794663af45c9421b9f42008403c85b10042086c19345d389ba13645d044579742028c51e441f814a2872209cc111aa6305c62b841f08ae1b6c20980a10ba5115e2c08cf71542236422b8a82883f2edc5f48457060a24b436d841e8ba73b4c55045d1830233da2e1c0830f59101e20380831f42008403c87ad0b7f1a4c2d8cc11182e15fc53988f3172515fe05180a7137515de2f08cbc8ab7135426c8bd28a5f2e344fc8b69172a0ec474245258156028c5164025804a0b5a010c04306de06cc0108e2e89fb108416b44ab945a2e3477b8bec88eb107c26d8467822621ea20fc1131135104e38285e88543044415044078cca1ab21fcc8411b5e28521f8c4dd1e710d2e41f8902864f3c1c5c984cd171d0c4e5c58b651e1e240a16fc16508e903de18481128107010c088840701ed00860418021027103de07b826581e60a0c75b8264855b03dc65c80f28557099471942a187be032a114c493055500ce3a7831308fe0be41508327045200cc20f813d055a226216bc1110446383c7dd42ab80f212947fb869a85430b0c2e94299808a0b1440482f905ae3df202bc2c5080e015a131c7c509a2136c59041bd95aa136c58541bb860e0fc20dcc3d10d4903ae0b188f481b7066c05380db18e503262068e7280f31f7425281ff00f2129415080c901d606e40de84a5054203ac07181a30a7a0d6c1c580df0fc60f243b88c430faa234c14c81ba837b25644b58964837314f41ad838b15a2256c0d181b907520f243b88c430faa234c14c8257037718ec08a8efc83730c741f6840f0e8a095c00440eb85420324252807903720d6c0de835b01d6104c6e740eb84c60d6c0758e7307da0c9432386391dbe20b443585bf10bd03ae1ad80eb1d520b7c0d181ba81d7259c5708b23159e03ac23341b980f21294150835b019206f40dc826302bb0f6c3108ead0c260aac0ae4263858e3aa407182630d020b7c4708adf0b86341468a41bd95a22bc44ad825909560fe43a241b986b606e4754830f0346098c16f81bb90be2b7c68f8ede83732b44578895b04b20c3c25540db8fca002206bc3070379032625280c90686038a064c4a50542032418e800906b607fc0538ae101ae2b7a064c4a5069606e415084fd01922b840dd8abc81930b1c06481ff0a150326020811100ce0d6c18e82e90a0a036c1e4857f0a4a2b3c06485750a5e0cfc1f685d106e61ed2292c19d18e513f625282c70b060d2c150835b004a07341f68325188e13f45708d8115bd13f627e850b8146276227ec4d70a410d2e0dc82a1094a01e41a584fd063a0024053835b0326217a27ec35b09f2104e1d5818486970d6c18e82630696002406b8fed0c8e18e476f81ff10d10d2e1ad82c70696015c1f683251886191c1e4863917fe346476f820d17f6217202bc58300ae00421a5c26306b60c3c0e683ed064a191c31c8edf0ab6217a06bc57509a60fec06b42e385a60bd419b8353065d0a8615082e315a9073616381cc85c7215c150c2a1094a0b8c071431587b61884444861285c7103473980451d1e098c75486fd13b2) (ReplayFast.packedGroup 6 0x30e480818119d2258201dc015058e1b6c01d8111039a041427980cb04fe030a03fc0a3014e26da03ec0a706990086010807f09be01f46c2813f01e22e1c56a88610bd103c6089801511de01f600a802100fe137c7fb807d031e2e1c43080f0831f13441c941138042137c3a5807f0226361409f818f0bd22b520c7c42d10ad044e010807f09be1d2c00a8ff700fa044c078c67f18da060c0784113829a033c514407f802a1ac426f874b002a3fdc03f8113031e19fc6368c11182e060c65e828f1366060c67b89fe831f01e4569411380fe00547fb811303f2137c3a582b28227137c3a5807915f22bfc57e80e18aea09642b3867b0d7a153a010c02101c22f844308b85160e053451240e1802a1ac403f874b1fee03840898ba51822060c60b8cf7043e29e2089c0150d62028c0678a4081c301e457d407d80f22bca010c07d031e0084070824716c600547fb8b71058e060c0d58b81060a044c5c18d85054204fc43c8ce10db60aba089c1830976044c19485008357060c00a82c708920a8443c86db1c1605944808191068e0cc40d58b5085433fdc5b88747052f0c1c12fc7e3046613e2123c015078627cc27c80b681c301f40c780e109ae221a070c07d031e038400a8ff7048e05345084247802a15b433f82c7014620fc42186db1185038633f8c6d01c200541e184f905d503867798a02804301f40c780151fee2b545798b0900f2135c04f83bd1e562b9405382cd00120084070418f8d62005203ec07d00fe04d46c7807d00fe097a09ac8ab031e2e1a03ec135048e01f400a8ff7058e1204223821916e22e1c5c0830511561502147c21f0029091e00a8229858e1124223807d0901063e45584db17c901f600a807d031e087c11486d314f508a66c7845d09a61a2a0c7c21f1b1e029c22e413580fa04d42b2818b802a0b1c226817d8902111a09ac0150b9604d45de8b6d02db096426d8d5c826b00542e5808d02322dbc3a681830b2e33dc10f8a6c8233028c50780cf83061e92046c38d0df501f600a8ff700ef01e402c4023975e00ac5b24015802a008c06783dd0991008e046807d00ee00540118119026a00ac7a98b64826b2f640be8b7e811b023403ec01500fa01dc09a818f004604e679a8f5316d904d60118015023201f40558b87018313546c7407d8046005408c841d02723cd41148b1a80ef005420e813500fa03040b68015083a00ac03b835f171a21ec481818b171503060b681350046005408c841d048e00e406081350046005420e816d0442091e08c8bd700ee2f6444a807d17aa12ec08981551b5e0bfc2f485dd05f219cc348835308b505b609a808d802a107404641358046005408c81350072030400a813502da10746b8846b0a3a361a09ac0ab06be00540b6841d00ee01f40118015083a046409a82471e6a2e7a123c0150046046409a824709aa242c441818b1731091e00a8c110152305c1d6802503223d4209acb871202031e26a886680fb01dc1af8215062210dc235844b098a11dc12380c7026a01f47dd416d8156005420e822915b504e61148b04818f04e47e0813d1ae205b406340978306124202cc22915f1005600a8059012e0a3c14b8b7f15ae361409f802308f606cc150829916c90a866c2813f06be0ef43cf428f812e397414742979cba025a147c28f012e016400a82968533060c130833d0cea3afa14bc02301460a5c2c080a70042002214bcd85027e048c62b876514610a3e04b8059002a397458080231626125c03642838d1e3872140c7751795025e04b8ec50949099641f849c83cb38746bd885083a70d047f541858f6e1ee42de409780b2129400a8097171a2dcc5bf835b0eb6240c1af826116c9025e02c84a5002a008c04b8bbf1a922f3204bc097030a074c26b82a703ca2fac19e8c3283a7008c0368beb092a2ed20c2cbd902fb135c0a68a1e812f0d7c0c18241012e002477685fd182e311c60884d712562fac0b1c35b0d45025e0e9835f0842060c0128191180d016605580150046016404b81b304ca058c6c2813f1e6a061472e817c830b361409f81b306be0614485859100121084012418588f615f42f684b082c711ec0b18add0afa12c425b841106a62b441d7818484cb361409f83bd1cba058c0becf3503062db40918c6d052d058e79a8ade812f361456a8b710306025c5c2816316c606c40be4163899e04fc1d78ed71d0a0c1c5c0816510f1025e56a817d077a2d8c26f853d01be0274010890080b302ac00a80230a7a025c252816304ca2de479a8b7b0a221fdc3fc80df09fa01645b0426584120f9c6e94163802a144426f80ab094a008c00a80970a7a058c5bb87f90fee3cd45bd826509fa2d8419e8d3f0d86311c1c8832284cb060c27e8b61067a0df44398b7482c702ac2528023002a025c104816284c305a46ed42099ba606a61cd839d1885058e04b816307ce2da4036848703062e7c0f98b94834312545b64163812e108405282d7087d025e56a8183012e2e14267867f18da03c665e89f2812f05f456a818316e2025c26a8b8709fa2d8c05d80f117020c144878cde81e30b7c16b40bb876227ca04bc4df15aa060c5c187fd0ff619fc6368597014a334c2f4812702e609b411781a1032e182a04ac215008204442848011035e098415f85830b0a03c414784430ab901866a48a1a8023))) (q (q (ReplayFast.packedGroup 6 0xc208cc0ab1fee14c2070c0e10055044e09d813c820b2e045c18b6310f212ec0aa851481e303c448d8341178903c648d8bd110e22f3a015cff7014602ac0158a1e81cf3d1c4c84033807203ec01940e184320a3204ac22105f5021e132883f0756193447283a680bb34fc3c48341188e1f342a283228077133402e4029802a00860ff800280230ea411983a68007004400a8ff700762dec56980210052132c5bc80031fee09ac5b04003804200547fb803b00222b4c001831d06be23fc1e18e6b09f20fb44f88f2d001100a601080151fee00ec008810516f5004600a82c700221b6c043803b0006008418e80950366361423d8e0b027e044c00480e100520a642c888fc80530ef42c8802881c32b7c4708ad909962b743798ad1067a09bc18281870b2e312c47180e71e51025600a82c700221b6c043803b0006008418e80790686002404a85db01c2241c5b4826f0b5a30b44fc40e18306004c095835b10a2327c076864504a6093c0c8819718ae1a247058123024e3874648822f0ffe188a04ac2c70db61bcc01480e101e2132c5cf40299216132c4844011810e00ec0018021063a005401481b31b0a11ec0088009012a04646c2813f03660a6439c41198006361409f847b03660054010841103063b9c09181d90bc612cc623835302ae0c9204ac47b058e2b7c42f84cb15ba1a9c1de8ee715a2076419e864b122100a601d80790052025206bc06505e1025600a802100060c7408c8047012a21fc5b489f9052e02da04ac183002a0b1c010809501ae118c241887481af0d6c06b85c116cd0256010835b00060c7413089ef012a02da08cc5db0232241c41180d711f904660c1831d01e221fc5b487b3060e0a5c471856301ca0022078c35b0eb500a603c8021010e00ec001831d002a03c426580290da60022078c35f01e203861a0816901c103c6483846f121103864288323034a2e72043c015058e03c436d803b000600840708d85027e021c4b0806d121503c601080030076021c07081b31b0a11ec09f80f102320a645b6411980420416036800281e3361409f835f0822258407840e1804200ec00180e100da06845cf40e180760084001835f00da10ec5cf81d31215021e0368ade809b165c794403b8006008418e82eb00530d0c00a4011800600542ff81b10022044a001c04d002a3fdc001802916fa134c5bd4029809a000c7b480210bce0c7400a82c7005200ec36d86f3010e3d746c28113027e002408285911219021e07084d317322db4043890a81c32e6c4868b6f010f0cfc1da403b809a3da4010831d002a00947ae8d85022604fc04340258bce0094269888301ae11bc5b6402588de0092014c04d00063da401085e7063a00a46c2813f0076021e00481050d1500a600a804d000608a42f34025910a035c5b740038042013400a8ff7058e00940148ad316fa2dec5ba808710ee14ec4b0813f000636145bb40039fee162c53780030c362d82043c0151fee12d45694029804a008418e804d002a0b1c01480871b0a044c09f800901c21b6c08c825b1ab904664b0890c81c3009404380291b0a06cc77381d700420c740898009027e013407083fb04b62d5c0c080f11b3e3142078c905096a208a070c885096a2e6a043c029004a008418e804d002a0b1c0788009010e1b6c33f843b0b2e18cc62380e1029a3fb45cd8b6f123e2432070c4ed063a00240708ba10ba2241a070c31d00123fb44868ba51cea017413c40878876021c6238fed01c103c6012804d00420054163811900061b6c21d863301e205365ca8907123e2da208cc021009a009400a802901c203c629083ed039903865ca84b510fd021e5d0888508da2e6a014c025009a00541638ae100f2044c7df80290db62004470402981c201e2012c021009a00547fb808715a600940d98d851c1604fc0c18b57049617542ff8111168a00a2012cff7058e2ddc33f8597004a004c41f853a804b3fdc5bd8b7d0b1629bc0208215004a14240d781cd057e0fb40784025804a1d6447f4087810e06cc6c28e0b027e17a4070410584b61e22070c04d00420c74570885f1d722b441af81b111c200247df83fb1cb5021e010831d009a0384043800907f6148424d40f1820a3f9c2794087802a07341f682150a1206bc15f8111008201e40268021189e19fc29083530b2e2fcc04381910496171c2798105120d038600a804d00420c745d0835b189e0fb40e6868b0011013607081191b0a04fc0a684d701e2044c026878881e305340788532829b008408c831d0356008418e814d05d504660108015023205f430f8021002a3fdc26b84db17a62fdc1ad8533058e11bc1c6830501ae166c123417d8a660c74163844902f9091e49786db113d062e163836a823300540708ff70232033c10d411981c2046433f8c6d019e0ad4611411981c2033c0708021063a062c22b84950231086e0518a1c829b00ec070814d04b23574070414d856a086c0a68a4284371d9462b8c2281c33b94010831d002a3fdc070807703570bac089cd850366005402085ff043604446a640e180420c7417580151fee03c40708e190366161c10a80410222100c15640e180f22be457e8aff01c22bea078c021063a0bac01dc021063a00541638449088e12040d985871c16386410a80410bfe00940888b45055a106414f803b057d) (ReplayFast.packedGroup 6 0x136c206827b08fa060c38d8a16817311341e18c6a813b0c3c254409b83120d1c028405d804600bc10d80a3118200ae26d842880473fdc01580230e4d015e43388a6804700ac7fb805700ba008c34a809502ae00ac02e802300ae1a5404a80a51ea627ca04acff70103071c5b2402380ba00ac0118f530592020401c89010302022c04d890105920d440c683470f09020601c80e710f1008e015805d005e015c7fb80811206008c489869310cd02060a4819480bb015c0158ff7005e03ec02e8b8d04421a4c08c405d805e00ac07d819509b2029408c89f880af00ac7fb802f013a015c02e803901022e2c43d815501c22d94185809517221a4c295843b0cfe3b1c2d18c6d017103867fb85eb09d10206015809d00ae017404080a9053a0b2401c8155061602944f9809513fa1d3436781cb0b4a19b41ab813c815300e40e840818056027402b805d0152071a02ecff701f613fc02e8b8b16ca2e343aa887b0616020202ec4ff01f601743aa8113041a074414e84d9014a27e404a89fd1d8e0e3c28c405d89fe071a02bc09d00563fdc017805d059204ec01c80e117162dfc02b830b10f5038626c80e1014a219c482890102aa0c2c1fa82b918aa072c2d08673067204f61b0816a827700bc015809d00ba3fdc07d813d1716240c09d8b8c827b00ac04e84d901f604f4483811983061c6a02ecff7023200e40a48b8b16fe240c43d815500b9052605288bd027b136443341199fee03ec08c8b8b12062d945c681a310ca1a4c0ea839710f5046607d84d9023223f44328b68823303ec0c18119022604f4111815e823306b43d640a9815217ac004409d805e00ac7fb8195172500ae015811880b302ac298402b805600bc02c8ff701f6149202cc81501563fdc49a402f805e016456980339fee1292017c059005e00cc5b0809d02922dc40cb802f00b200cc5b0809d02922dc43fb87f90a7a060c19e8f3516f607cc5bc83af015211e4169414982fa3e9c5bc87f70ff214f41d78149015206fa0a4c63302920b4a04ec059005e00cc5b0809d16e2193c0cbc26b16e50276017805900662d8404e817d96e6370402a83ab11fe05c61a3900105a502760c1847f058a2dd45b0853d1a82113c26f81710eaa23fc054809c82e32d8443b8edd02930fdc0a441398eaa21da019c059005e25cc09c803316e200d443b844b030605c45b9809f16ee38a40d18b3d0f1e0fb4735850282e32dc416087611c5202a43738a6f131223fa09cc02f00b204e45b9803316e22dd44b981830e662ddc1de809f16f2183c1bf8b7a827300bc02c803316e22dd44b981830e663cd45bb81eb16f500ce017805900662dcc3b580c588a229ba019c47f1fe62de426781830cfe31b465e89f0805f0164062802f030600cc4b88f5312ea03ec7d3897b12f212ec72c882f0eaa229c41f8347050500ce0c18ff712ee1d044ba8f351afe088c4bf402f818a3fdc02c8033005e3e9c09c8b6502af3d4c5bf41398e2e088409c402f80b200cc7fb802f17162d940c18f5316fe03ec5c681a3097607545a8887b068e031e3aa8902805f0164019802f063a00e404a8138805f031c0178094818f055c01c80fb0eaa05c45cc80c7120905c67fb816709aa0a9c5cf890b02770d1c09d416783061c6c433890682af060c0ab815f01f62e045c3815509aa17a20afc18302be2e645ca84d50e35057e0aa81d50bd2068c357415790f2220c07d84d5027b1c6c43f4033818a3fdc02c8033077a1d0409e815702be0b9421b800f06a6059c43d86e71205059e21b835305ca003c79a875b1215055e06283bd1fee00cc02c815710f62e343a48b8a82af00cc06283bd022601643a0813d0446060c79a8b9f0e662e6209ecb8310f2060c0d186ab03aa17d45c08c571b1208e2073c31d007221d420d882281c300e4433882281bb19fc41f88bc818b059c7fb80ef1b1d01865b481830d550166070806101562bd4477805880c3038432f817101c2031406e80ab01ce053403080350fb62ea45df8d4906fa2f32030c39f00c235246c38223179903c600782ec81cf02ac06e80c502e2038429e839f014e002407380350fb604f2073c0c502e20384055839f014e002429e806113aa04f2030c0a3061e018206ec0c502e2038405580dd01ce0bac078819702fa0ef4477888f02ae2ea2078c2eb01e2065e3ed84a881e303c40bec8ef178d03c6477888f0f9e2f2a073c0dd015603140b880e101ce05343ed80f1178d05360b882ea81cf039c0a680a3140228540abc155061635aa0a6c89311220d8c39b40e7814e275400440dd815603140b880e1177e2f0447780dd111a1f6c17540dd8e922f0a062c0e101ba038406280ab02e2029c05182190012039c508818d06a2053404f8196829b06040be87e309f20eac1328d490509039e10c80a70012028c508835101ce027c0ab40e78302039c0a64197830214f45d4813d067e1c84353417d975216dc5e44157831a06045d48219067e1c843b0414d978e1ccc5e4413d901e20341408ba88277068c3a140c581c2031406ec0a311810316055817101c2031405380a30012284401a844b10820b043b080dd01cf1f8c6a4846081bb039c37340c581c2031424f80a309521bcc06e40f19792039c39b40c582e2038405180c504320604160876118b203c2062c4d1143100c67478e0d018a)) (q (ReplayFast.packedGroup 6 0x14d427d82890ae10276183863d0c661b1c177406f815601bc051816d146501be011802f0116027405580a301c214f406f82b106ba314c33f843b0af2313c2da863d085617c41fe806f07c60e0c331811b030a16f476f880a81c30ef451680171089027601180ab0146287c05582190146027400b813c817b14d422482f105fe11ca045c0e1011602f401780231d5e04bc26880a30432067c0924137861e26b2092c4d103f2354c33d8c570c0a049409f894504b214e40f88191026d067e3f1809f07921f5c0cf412f81462502070c02301c2022c09784d10a6d067e187806d147504be011802f011604bc0cf81ab861e1d2a0cfc023005e022c070812f0146067c424818f1415067e0178a410bd610a4464412f8fc60f2409780a3043207bc04f8771147104be3f183c90d4a028c10c809f1471045626d8a4081c3008c017808b017a028c10c8853025e13443f1809f01b30f243528a22819b1aa4700408b80b2008c04580a3015603841ae829103f2281442283070f8230dc19c80cd0bc6049409f8ead14610336183863d0b4618cc62382ef0eba3a6c19283c908560364066865d1032206c2de40e18156028c05e8a1e8117008c05e802f01be0b0405180ab0522287c4c4835d03f20454070808b0bc632a40938125030204fc756892a811716cc6238325118a022c089806e822b13440fc81aa80df01c4037819f022906ae0c1806d0f1e049c0c885e30bbe16ac6238c170d3a1884495417d86ce0d745ef4175906a044c40e4169881a093474d413d8e4628b2070c8250226226a05ec02f017a1dac070812f83f2060c7c48127061e028c62b8765148503863b580a302da290205ec0ab017a03847c4893481c302ac05e8bf11d063bdc36a40bd858a11fc10c8d40813b02ac0f0409984b604ba017c09d004600bc4a4884f00120264381801714ee11f40c5801b14e90266011802f00120274427809914da1eb453986b703ba15b204cc09d005e29e400480990e2229f427f88d1007626ca04cc09d0e0600be3218099013a008c05e80e1027a05d40be81ab01420b1c00d802f031e27ca017cb6302be05a401741af96d2063c5c141ab81420d9c04d83c9074a3b444f74175910a05d462381ff1b02220a09ec17d01420b1c41e80170a7a006c09e417d81421da44f9417590f200bc442413d82be063c5c186a71701038605e83150046027404c80bd014204f40a886d9002e006c070830702ae11f40c58b9b06ee2e620abcf5d0ad903865b480e116cd05467d38e0d1b820f241d5868713dd04f62268723107a005c4fc40e188fa062a04cc643013202740118151017a05d40be835d035604f40ab80e10f8207fc1ae8d23174d04f65d281ff005e04f45d141ab8356183c0c781ff16d9063e1ae818e83570d745b5818f860e34420becb6303fe2e1c430856c82eb21e4440835d03fe0894441416b970a2dfc3af8b6282a3026404e8023017a028441e815103fe27ec4f989ff13fa16540174151814214f400b801b039e05ac5c0860f03fe2e62074c5fd0bc6060c6d78f5102ea32a465e81910496073c5cc8b81063e2e5204cc0990c85026e0d183670ee20bd40748c9c8133027405e80a1013201540c74099813a02f40be80230db2005c00d81510142060c0c681ab01c2026436f8d5c8133022c04c85c9097a026a04cc20b16d2101404c8782835737041d585d913dd05460c18b9702a206962278b95013e2e6a0d0c5ab094105f601180bd013a05f436c4197830617020bec0a1003605f4225823b031f27fc07082671ab905f60c18b9702fa054667b84cd1811006e0aa8daf03aa006c2ee401783061aac2e681510bea005c695417d8e222e6a0b5cb97173a199c5d2415186ce068c0a886aa82bf2dbc10b8b6682af2dbc01781ff188e32a45b6413d988e360209dc4cb13f9038618a85e6817b1a5c04ec02305d2027405380090156038405e816d12a902f64a6882b1f4e102c4a78e6b1262252c7a58c7b017903860c78950813b0bac0118593014e027405182190e46038409d813d09b609641f0856d10b104f642d831508ba15b209dc72305d23e9c02a83cb137e01242e640e1814603844e28259137e1dc41e4860d136903860518711136902f67d383cb05fa0b4204ec0a70b26008c04e80a3043227040fc84d1047602f423e89c504b2044c41b88b7007e1f2414d40bd8146271412c83e1137d027605189b501460d343888f891389017623e84468067137426b89a2805f0d74609402380461a6c0198023805e008c02e8b7d12e602744f880a114de02f43ed85eb061e2d845bd84d301c204ec1358b70827700f4206813c81c304645bb40bd80ba008c4b988ff01c221dc09d8b71017a16ac69f413b804601740178b7d12e602744f888ff01c20c3c09d80a1029229ba09dcb7b09a6060438d8b7681c3017401189f1014229bc04e802f16fa038409d8b7102931034022813d88fa09ea070c18112e603845bb413b8276021c5b0413b83021bcc5bc85030b1d03860ae8b7b09a61c6a04ec0230e020176011865f01c2027401180a300ba029c00487db005e284450e88c10ade06042fe85f50c66311c62b8df514321bcc3008a00813b008c01780a3013a28747b680ce822715bc0c08c6681cf1a8c41980bc81c3008c254405d804600bc02e803f014e028c2548a1d136e) (ReplayFast.packedGroup 6 0x19400b887510fe141c19e849510fa30fc1e487e30e5a0092032c05f00ca0c7400bc017035d019643a888110fe0cf424a8c3f099a0f243f1888480bf0d7409e835d063a063c0d780eb16c9006e00e806f004600bc174805f00ca02ec0a4887916c60c1c060818300362e0422480c301c20eac18c8cde818704d42a040c1858e1a9c00d8b80817701bc05d8b7f0182060c78b8b868177019402f801d00de008c01780bb0186033423e82c501ae006c1b58b8a81af3b1418381070f0d033643d888503561b3c6088c57182e33ca061c0bd1b1d02ee16284930a7a1a9c7828f3f06a60cdc04e88f91716060c0608f171731027643a801b02bd019602f801d00de00bc0118065013a05245c28b6301761ff43fd80df0a7a13e41d584791d3502c65b78b6b0ace1e5204ec023005e01bc00e805f00ca02740588b8516c602ee5c480cd13e502c623e8081008a01a40dd409d81be008c29e809d170a1fec3fe847902d502760118f051e7e0d4c19b891116ca0304045c1831e2e2db2032c879029202ba02fc01d00de008c01782e90116017c03280bb0162030c5b18e29026a0c1c04e8cd90d0a0eac082844901c1030e20683a90792030c17a82f306ce0c1c5b440c38c6e18ec61a8c1702d20182058c0bb01620d9c5b4830f02ad02ee43c887f081a0d9c1d483c90306108c17a406582ea1dac061405f81160074037802300ca017c05d80bd01ae0d9c08dc5d3171903a65bf84d91711035e1838edf0c720ae40cb40bd96de13645b240bb80be02ec1b38b8d16d20c1c21d8b430c7a0b5205dc0b100bf0ba443f811b035610ec12483670c7a017c05e887c80cb022c00e806f005e008c17480e902ea01945c18b6903be3cfa032c02305d203a40328b6316fe0c1c05d8cd880cb0ba40748fa700ca035c0c2863702aa19b41c2417585d203a443c887f1f4e1cdc43e408b803a01bc0178023011605d40d481b1038d072e5c284cd1711071e17480b106a60d9c7148b69173a2e84022840d02d2159c1978631066e060c68041a9910221e443f8885081a133411686a482eb05d4034c069064d05d60ba81a906ce2da45ce8ba1019a27e20d4c0b102eb21d4073c881110a3c2441e408b81161dac43c80c3852e2d8a045c53d01be022c0cb801716d22e74402880308f21d7a058c43b182218f460b8edf00c1022e43a888110f621e41d784cf1d963cfa00ec023011600743b480230116007403780c31d8a0ef41ae844d0d2606a40ba80e70162240a0bac35d0f1a05d20d4c87b110a1dbc44140c3804601bc0458ec5018504f643d887f01d706a41cc40c3815e065c09e81a90f41022e00e844d004601bc017808b0c1a0f0c0788469079213e443c877d170203ac09a8c11182e030a0dcc29d1715022e762808b0d26363a0d5c87b09b2221209ec43b0c7a029409e836713f1065e00b8b8c827b218c3c3411b8d2621ec43f81b91105022e00e806f005e008c17483bd011503a61a98f051c5102fe7ac8b7e81171d8c1bc8f04803b022c00e81ab017e022c29b80228163003c296401d817e022c037802f004613e43f183c906ba0b0409e80e9013e104416e85290ce2046c31b830902aa17043bf859f003a02c402440e98fc60f24338863b0c7a065c324831d104e03a20cbc827173904f6440860f026f0c3c44140bf80de022c011802f017e06ac037808b004604f400d806f005e022c01180bf027a065c0e381bf17121fec2498136838f2e140dfc045081a11f40d9c3490665065e05f81970363005c3e84197982219fc60b8c6d03061aac39f8126830b005c5ca413d805e0f4c43c40bf8ed61f8c5c28879079227cc100877f1702104400b8b82811701bc04580bf10f6008c1ae82c1027a00ba05fc0bf0046022c037835d00d21e3476281759ffa2e9a05fc02301160d74160806f005e02fc43d813d81ce262448140bf80de008c045835d058200bc05f813d03d61e340738989121504f609284cf03522e72092c35d073102fe05f80228237039c48240bf817e0e62045c11b00de008c092808b16fe11f400d85ed1715022e092811b0926022c037802f004601a409e8b850ff62e2400d81378bd604dc480413d80de008c23e801b0bda0a7209bc1831aba17a471e848d04a209540a9814f068a1892092c06f10f6060c44084cf1f1634ca08dc02300de046c00b83b68237220443d887f099e1a9433f83d118da220c756813f0dd9022e037802f0046022c08d801b08f60b04092844b1a8104961e08b8082370f0443c408b80de00bc011808b0236005c5c181251729046e184811b1e0a0d4c0cb4125889608ea08dcb8516fe2e0c26782488117220443d887f099e0462037c06f005e008c045805902363a8c092856d09ae136c09b412582da263a08dcea3052e204a045c06f011600bc011844d023618341e180f1079213e4092877d027a136c3f680e1134d04f660880a3182e22842b78944824b20a40fb817482370164037c08b005e008c037811b0ed214dc10c8125013e028c1878f6c824b028c09287e3079215e426b81ef0ee204f2092c30f1eda081c423856d1411046e045806f005e008c08d8125014606140cfc16d145106164218297140504960228e8f081a05241d483c902da049209ec30f147504960518a3d061e3db4352411b88d20f0c07884f9109a136c051885481c3)))) (q (q (q (ReplayFast.packedGroup 6 0x304460b807d12921f6c02b407d84b6158c03e40878c862522032c06100b200c400e80170116019417587db011a136c4cd8087116902366088d530c9230d43008867115901964c784db05d61f6c032408b9d8a005c03080310eaa1f64051867f107e2282032c4291151018600e803100c225c402c801700ca09ac4ba406592e237043aa83ab02e2229a030c05911de016400b815d0062005c00e8059029a018427c83ab0ed61f6c03282651a9222ca032c999115a20fc1ec406180c205744c640618ed635244c2405980621c9c018805880931e4c53a4035893629da018c01d009200d400b80230062018469f85ab0c66311c4a3806512021f6c3a34065868e3c7c16980b513e501865b1835d0eb623f43ed807a8063007402480350046005c030849308fa022c0c18d3f1b1e0524278830500623c5c03240318eaa14f46e08031034a0eac4828a751e760542045c75511fa060c0458f1716da0234433408b8ed601ea030c7550716004c095806102ce060c04580971e2e3d7204bc755120e383401883c905ce2e52045c18306ce068c39b86ab0b9a17dc2fa83030c7216bc3488c5705ea01cc22f84a3024e048c21984bf0a1a08bc1ea81590be61982018ce0b1f4a05943aa803080c32da403083670bee18e417a83c90752103403dc73914d90196032874b03162e62032c50509a61d2c0c58b9a80930ac401a8023003a005c0248065014e028c00487db094e219c461406580ca1f6c1ac40658146280c45f835d1b75012610c8723002e028c3aa80490e36219c4634035803a005c011803500ca01ec0458b6516fe0d74130408b806a008c00b801d00ca01ec1ce839b187a3b1405f407b80f62d940c1875512060d1c18981651c160d2c0c886350d1e1ea45a882d30bf20bfc25c84e1102e11da03dc07b09aa0e6c1ca8cdb03060c1478b80ef0d263e9c5cc407b9d8a0a9a032c035003a005c011806500f62d942538b7e80f7019403d80a51a7e311c4a389f280f704945b1406580ca2d943aa8903068e0d2c69f86350b560b4c78f80b513e901963aa80a501b900d61588035003a008c05580a3140a129c50f4035802e02ac2c982c501461a0443388c4803b363c00b8035003a01940458977013625d404e80970fb61bcc45386f712fa3de41a084cb013e01ec4bf40978116025c4bb409d806a25e401182e912f6130c711837b0976025c3ed86f7031a1eaa04dc01d00ca005c6c7808b12ee00343748097862a1bcc46d897e81173b14085407d8eaa229a037c18100db36d4481406580ca363c00e8017004601b40d6807d0fb61bcc045809700de2424266890c812f0efc27c408b920221840c48f170dfd01f604583bd1d8a1a4a036c0651b1e007400b803500460ba40d68e2300fa1f6c036875b0306241c399890480fb06b401a807d041201b2032c0650012363c00e8017012e028437989fb062a04ea04bc01d00ca1a5c00440659b1e0194391844d012e1c4418a874a812f1c8c226808b80d207ac07740658046005c00e8d8f0116057437985e700ca0fa2045c023002e00d400e87ad00fb2e2c0c18b8d06ce08c2037c35d0eb501b65c08737170501960508e0d0792026c4fc402f895e29ca00ec02f003a005c03684d100ca1f6c37988b10cd6060478b406d805e005c00e806d0fb61bcc37b8d5318ae00ca036c02f00cb029c49140339d22049a017c023005e0c7400e80170066135c26880a700121bcc05181150fc60f6c51f4033801a0864296402f8066007400b8035005e029c00487db0de6019426b84d109b61bfc27a8be280cb028c51281f91a660604368402f801a1ba402f8711005e029c3bb405f889a1c8a017c0a7199200ba019c023003a005c01a800d0066134402f87db0dd21bcc4908bdd02fa2f7c0c4823080bf008c00b801d0066003417684d100f900ce00680330dd2028c0cf80d90fc500ce6a98c57014e1bcc017c183050e049a00ec01d005e02ac0c18d7f044600cc4d180cf00da2692017c023002e00740068219056214b2012c4db17b500762c98017015606b41204017805e008c0378017004a007402f851712e2097c4c0833d1ab618c460b86490cfa060c1918117012d017e011802f00de005c417805f003a01942498025011639ac0788d3f07da229c62384ac8117060c4c087bf12fa3de471e848d096a17a46ae833b02a6053c12882550c4901961de809f0fc6112c1e48e910efe25e202fc025063a008c0378017105e0ba4711805f00ca064c4b84065805e017c012806f002e25ec011806508de3de410340658fc6103c1e48e6b0faa25f431e8ca9061e25fa02fc06f002e25dc012801700de25ec011831d05d2388c075402580de005c4ba802f004601bc00b882f003a10341e9851712e205a4317863905ee0ea200ec06f002e1c9a00dccd713dd005e011802f00de007400d8017004a017c249818f00ca022c1878b6d011a14da045c2c70a7a0272032c02f003a01bc011801b004a017c0c780df00ca0c3c5b58b6f099a159c3fa87f307160d745b680b10676313c6a9857907da0fcc33783c9079a10e41d180ad0756390a032cb6b0c1e0c3c5b6405f90ea0cf42458645188e30d461283ab09f222146c08136804b00940c78b650f1a022a012c87510f6141c19e878d10fa122c4418645186a1a246128471075e220200bc31d00be) (ReplayFast.packedGroup 6 0x2140a4c1450bd101de5688007022e2dba000ce6b07fe18341e482ed01e2054400482db05fe114417986370c7602842d38c170c9227cc00088bc803707fc16380770a962b445b5867f18da05240428145003505265688cd113dd01de2e581ff058e01dc003874b0292108436d80090ea6060421880490cf20cdc21d8cd30b56096c378414980ee13bc003874b021319fc63681090302359c1214109904607ec7e9407795be01dc56e8ad30292104456c810910be1084071414989de052204bc20d012d054620181cc829f112402e4149829223820a6c1450f12150c3e6414984c62b8408b8ad4827b1ca44bd413b8b2e04d2067c639019e10946d241378d02021a09ac35d0c7e1934289867080f7087c03d402d96e600b443d40918eaa20f2038cc110c92305c6868bff0b5e18e40cd8de91bde320c638857906ba122c2f88fcd0422095c215807100e60e0c0e28090826302944bb4105910a220443a833d020904a645e890d121223f42ed8104818b0d747ed407f80fe0312092c34103c904761a98d82822f0d046a98c1118aa1a2460b811c821716b42cb810780a6039479441058772133469240ef899a14da065c3db019503b6374802e8003000434c83410d460644701814a81d7243426c890281d313640ca40e185861c741b8813081bf02ac2b940dd87b61cb206dc8bd0dc2103400840d9910a035e051884a81a702ac0e840cf8c722ffc3bc8ede819b136c49a402f8f5a15fc01740c386d22dbc2668b6a81832434453881111a102fe09f8560817b2204266888481770f6c22040b188c625e2056c19d1f29027629f81ca804b03a426e80248137269c12c8978812f0644170408d934213344d2407d88fa17b203dc35900f501d649480bc80cb00140044061888a3d8a02fc79d1ef101660058416805300a400b40038006005a016c31d0059005600a801680af0964385404d830e3f92011c0231d5100f634c8c890bf1008e01184270546008e7fb80230d3500c61638128804700c403c8023007a11f403084c6806301e4011847d063a00f47fb80170099008e03c803d002e008c018805707b608f202bc07515861d4458540318b3a215c018835d01b6142a011c079007a3fdc00b802300ae08f420883c901a61d9c02f4057807a01d456a402380f23fdc011841101a62b7c307876915b9008e0118ad4809b17b40694023804614da01ecff700ee3fdc163803d009a1d8410c8ad2809b3fdc01e8aff1fee00f400b804d158100f600b803d00ae157c163876100b2066c0328ad500fa306412582571e3a103c004407d802e00f402b855f00ca2b54163876103ea0162032c03d058e1d842af80590a6e01940fa8ad080cb066c19e8947187e191c1e48bff185e325a02ccabf157a2b0c29b850709a22b1a02bc017058e015c02c819b00ca14e4585847d088e0b2c41040659fee0b1c0698ae115aa11f4223818b0596098c46e405980ae0b1c55e8ac308fa0f1202bc03d06ba015c0cd805900ca14e45788485067a01f470440658a722bc42838b1880b30d74568805900ca121419e807d84c60bfc154871880af2b3c55e8abf09b63822026c19b0a722b4a01ecff7007a2b0457e846515a500f601e804d000a01f402b8ad480fb11ec163807d06d614dc58f808b8fbe2b7a03ec05908ca2bbc2838b1680b32b442838ad8809b2af45668d49009900f6163802300b2066c0188ad115c230446f48c190c92061c7df894711c21a0401e8ad510be11f40dd40659c122b4202cc023159e2af455f8259182210ec60b86491e52251c46f8ac3007e11f43aa87c910b9015e2328b08809b2b0c3b584348063066c23285391645008e7728f68803b132c29b4017802e00740268ad500ca00c44ac802300ae2b842838ad906ba063c42f8e0b032235f419e8a4701da1f6c2bd40578046005c00e8959009a2b541ae806500620b1c03c847b0a362b641b58add0c1e07fc56f404d803a005c011803100ca01f4570807908fa023402b818b02922b647df875500b20134470405780fa2b8456e826301162b6470581911822305c34c8056811b008c00b801d0062019403e807910be05242b683151ed1022e03c847d07d61dec01f8c351e1e238203ec07908160ea46e0805507920eac4708fc515b23e9c56e805f0a8e2b7a032c031002e00744ac802300ca2b54568807900ea2b441de8add0c1e07ac56f40758ed2098c29b4065802e007456880170062008c03c81bf01c5015e3aa88e08063005c252401d803a005c754401d802e00c4032801d00ae008c05380090fa60d3c03a801d0fb6028c00b8065004601f426d8c75011602343728e0a811b23ac581408b89b6314c29c832d160501d6051807500fb0d744e74075939e064c41c40658046005c03c847d003a0af400b84c680bf15541d340598c6a01d202bc01d00ae00c4011801700b2005c02b801d004614dc42b405984c61da40de40578062008c00b807900be098c02c800d0dd21d5402b405980ca003c02c82c10a520baa032c0590046005c051885706ba22e4373883880b30b0402c800f007e202202cc023002e01e423e801d00b20186022840d0365016600b803100af029c52c88cd1f7e2002018c01d0046005c4778078803b109c00bc05903fe00c403280611302005c02c801d12e2015c4ba87ed09cd015e76289810fda)) (q (ReplayFast.packedGroup 6 0x474629403580ee02ba00dcd5318ae304460b8d67024605cc096801b015d00c60378d5318ae304460b843b0b56048c093817319a6050c0a0819904da1d8c0368031040900ce0008005004a304460b800b000e04ac01b8035008615b402287550065011621d863d081a0e9c1d483ab0792349404382f480870b1c6088c17000e150418280430182060412285631bd225ec0a7809a80870114206827b00ae060c23e82451bd225ea01ac001000a00dc012800b0a820c140c182c71306087c024814f006900de0008005004a00dc0c1843b188e18cc6f4860112e900de00582c700020014012843b188e18cc2b680370db6180443c403780ce09dc00480a10306304460b800719a633dc36f805b171100960008005000e010c03d8025006e02b40c1819b000e323c3aa81aa806f060c1628007006e046c0ce8c8f0db606aa01bc2c5000e38bc19b86db1c8206aa012c07b001600140008025011200ba012c183000e009401b86928113001403d80010086060c0038111011206ac02cc059041d02260678dfc80f7010c00580050002025c03d808d0eaa0222046c03f000e10341d3801107520eac17f8305060e0f2404685fb0bee17f431c863305c5023601f840d04f611f416380470fda1c940584087866e0fba03dc09700f6002405080870a4627ca03dc2c700861a0403d4037867a0df401b86b312f101ee04b8001000a0234417807b10f1025e021800b0002001413b82c70db602260038089011b060c04640898db21dca021c00b000a001c0008043012e03ac0c0809d015a15246eb85f701120b140a7844901a2046a056ced91db50276021802f000e03ac0c08693013a05cc65081b90bea315c34183b2813b067408d847d06de048204bc00b000a000404e80b3008602b41628007010e152404b80490142053c06e8f6e81670014000800b008602740568181000e0114206827b075211f41e48e731eba1cac3f640ad800e243445e84d312160324370409d813a001400389ff09a607fc4fe409d800a00040058043043e028404bc00703fe1172046c61d1fc5020618d83ba8087010c003802501d60cfc0c086b30102022677f84d9173502061be86928087010c13b80b68087001c4f989ff117a0cfc26981810d6627f40f989f680671e6c4428d9d109d002e0028001010202240198043087618cc033808d07ae34945a18e9b066e0bfc71780af00163ebc05f813c811b010c00382c50db615b407340578dc6229a021c0430067060c6a98c571bd200ca021c10900260b14003806700ae087c021806d011709141db40579aa6315c6088c17011606042b1812700ae1b22045c8bd01421622044c001000a020404489f31e162e12044c001010202241eb8e8681130004040800501123434163808d0012148c04386db011605141838dec811b0b1c00080051aa6315c21d863d011a025c340808a812f07f47488fd2811b0b1c00286db00ee022e0008005000e0b24082883c8113354c62b87cb011234345ff8c11182e10ec2d9863d033637a41ae8c710be2320c6f78fcd0b8e05fc0bd8073085e0c0c180829304561ef43dd86288113354c62b843b0b560224018805a8113001c164812881030014003806903fe1d2a03dc19b00eb04d42cb8f50800b01ec03a80790046000456e8081000a38bc57083371c7a061c04488e0810301d4000808101132b744e480a50c5a028456b885f07ca291a040cad500ea000421d863315ba238419f82d30772272203ac00100ea01ee4e480a515ae09dc07140759daa098c0458ad7000a13dc56a40438086304460b843b0b560dbc71783371a4a01d40c08051011205ca03acf150f85016e6a98c571822305c21d85ab030225846b2833f00a2014c2b18d67024e05041aa808f01ca09d42cc80fe806f066c1ae805a8063060419f80530166049a000c001004600c44b88b61006e0b1400386e3091217ec06181470bee2d9c224814f01a22da201bc001006225c40118b6116c6001c37185fb027601d2018c0310002008c03d86e3000e2df41f884cd09a62dcc5bc8fdd16f500c603d800100461b8c03d80010046001c01b803100d2113439180d5001b00340764031804604ac040803108d202e4735847d006a060c0c6832b036e1bd2040c0070bf615442fb87c7089601f406887d0806f01ec16080010046001c01b8025005e066c0038183018a323c0758681035500de03d80010046001c01b83c30ed222ac6e78b86806f066c003809d030612241ae8c8f028e016c05e80370f8d01ee0008937010201ec09889370046060c33f8c6d014232f44a4846912f901ee0118007130201ec02f8469010d0206000893712ea04c40408023000e26041608183022e19fc2f488a718da051409b80f108a50206011800713021fb426c805f1fba25da03dc023000e1364046844d0e4602b401181831942323c4ce831710610006000807b01021c0404b874f0f6204fc27780e881ab035409fcb8d064221ea074c02f076e029403684210e1e20f204bc09701aa00bc052842100ee20f206ac00701d1025e5bf8085005e108403b887a810b27d40038b9309de240c050834101aa10840a6887a80f700042524077828a343411f8c5f0c72025a00dcd0d1a2e18e45ff813f02663ebc0c882ff0f3100060ff82c70036000403d8ad1000e1c245b18ad100ee) (ReplayFast.packedGroup 6 0xe41678303008f02d40404039868e18cc0264037830e0d1c01682d30c6218cc2d48c170cfa014c34c8f290bf20a54026827d1c7600ce36080318c22000c12e402d830e0d1c01682d30c6216a460b8106805b00c41a3802d07160eac1d283c90066353c167403380660d1c0c38303006e1a3c2fc80390b5617f4794824f0142195201ccc2b01fa014a01bc187021500ce1a38187099632a40d08cd2806300a4025802d004e00c4451828b00062cca018c33f056e2ccc137859702b500b61c5825b030e0d1c79485f70bfa17d42d785ab0c661a24027805118563c3c2e482cf05a617e4648848f070e0c0c2b381c90776196c32b86530b761a7c31381db09820d9408681a300e500860018042803f000c00040178042005a00cc86d004a23c200ac4d109962cca009c001004e1334017400d91461ac40134003814e000c05180e3005226c4032816d1389000e0518ff7002627340ff800314362784003800d1439004e05182190052004c0c8801f138e00c436b81a3002a103411d8e73088a279c23e8d51069201a44ef4015802600a400f81910146271c01886d70346228c00a8018805731b42cb816103c6158a00cc6d70146279c41d803700b6277a00ac029003e004c0c880a3138e00c436b88a3002a00b4015802700321632016c33f00b1005600a801f005200b2018c0a317e609dc1a9802f068613440fc8027022600e44ef810f1076009445d401f80260644163827700620d0c10f8bf31b7e160c1a9803304c610ec31e82f507923ffc00f8ff4806706445f983530b0636fc05181b5028a04b401981150222010421d863d05ea0f247ff801f046a225c35f80f2806713440fc80470cfd00c60cd8023006200cc0da867f03f204b4023cc6d0c12049c0b781f08027004c02381ef03da3052009c0130052028c4e380a31076028c00a88bb0302171c2fa8c1718ae049c0f38c108027004c01480a300ee006414b89de80331dac45184f9081e015c00c40138406008c00980a302220d0c065807113b2084c60a40778a7201c40bb85f717fe00a4013813303da3062038c25900e200a4013407183de011a037c7e1008501b60008abc80873fdc02140699a1a18e43158d51081a0d4c19b82f50fd63492033c755002a012c00440639aa6315c0c4834705b2049c275861480bf21b476e8b2c80bb332465e405b801e00bc00dc6d7003603bc013405989160dd461f400d89a6003202bc2c10439012e053800080930004476404783d20002016c0a31175007600e83430059007605180a10686296a00dc411001e00bc36b8019003a028c05d8b328033003c36b802f003a27ac1ed8e7313ba08f41f684d10a42279a007c2690786006c1c0800f008e006413b8009014e0004451891511e1011e1ff8e6a808b00a44ee401980320f0c00dcdcf0005006620080191fee2d1c4f68e6b01e20fb447d8acf07fe228c3b486d702a23cb453540198786006427c800701c500667fb801916fa3fdc10d80199fba011c02280490de6212c00d889f00322212024c04507860c3406c4047808a1bcc4354045808a080c000404587861134022863f074e0fb432682c101060e941e48dd505e62c6417f805d066a1b1458540458de63f7400080d70fa617bc0a287f10146290a021c001164d00e627788ba806f0d740c940358a6e1b5a017cb31014627a200ac0150d01009636d8015804a0b1c00a86b500150096000802f004a0b14175402f808e004c000802f058e00d40fa80ac806b000416382c3058a0e8425480a3015601c449f40318062017a019c12f12f900c600b86d7005f001c011402d809626c2013cb35014627b2012c11100b1006e0a3814511390036000867f042609642cb8609023e3a02005c91d165500160c481248003000400d80fb001a002c0028ff7014a009401384e5076d009e04888bc804b006c00080fb000a00347fb808a80370014006800b00020524054400d80161364080400b800a00047fb800d00162dfc07d8b8d09ca0914063887a80170014005800d000e00047fb84e717250036002800700023fdc0348693001a25dc00d8b7f01f612242a881451dfe3e8c43d401b80023fdc002800d12ee0ba422a802c801b3fdc0038693004e00ba005c00b012a0002005c001003600047fb800b001a00e2005c025001600140008ff7014a01b40698651126d009600080250e9e00e2012c00b000a00047fb87ad00da034c07081450e1a0eda005c0011fee002c481801b801e3fdc2ab802e801700047fb82e9001600b443d800d16fd002e00280011fee0514293870d12ee2e3407d881f16fe2e2c0428430800b00047fb82a280030004005801b000a00945bb824511fe139409c40258036002c33f8c6d0002001401880250dc625ca018c01b0016000400281811bd21ec44b94025858a3d3c29d4001800a2dc4002800b000e2df400084e70037001400d8ad3000e0fc45b9401b800a002c0038b7d09a62dec00d8b711ce6103403f401b800a0004005800716fa134c27b8b7a80172b4c002c001000a002c26f80250066006c01880351a1a2ffc21d85a30c7a1d5401b80d3014a0a9449b403790f60a944bb403580da06046f487268063137c00d82c500621b6c01a802e8063137c00d806d048a1ec41db401b80361b8c393401b806200bc00d8179006a024c03183370ec6))) (q (q (ReplayFast.packedGroup 5 0x228a00ecff7002e01ba00cc0090045003612c825b14b5002600f801700660064004800d007200740134039802e237c0078fd9005d003600c80170012237c0c38033001e00bc00288a3001a10247174009802e00cc007802f000a0024451800d1c5e13342b383370f29002600b80190066003c017831d0072002405388f1122a009c3078237166500e60198019002e00e41a180268073005c007802f1f123f6447840338032000c0124031802e3fdc4678a5d005a297a012c017164a008600b88f1005a010a00cc02103fe009400b801f114600640018abd006213bc5924031802e060c4368005058e0cf475c805f00c20054353802e804310f40024013802e000403689dd1dea00ba002c0030002001400c80790052000c5978b25001e00bc01e801311e20084006803b0089008600c80030052004c4788005164a003c59781630c8a315c0244013803200140148003165e2c94007802f09de00f2002c0190052000c00f8b2f005a23c400288a3067a0f3c1ad86d71222009443640058032000c00f8029005a23c402a802110da15b40308005002500863aa88f0800b39cc1ed8005058e03742ac836a800b001400cc0170041001601480030066007c01888a3007200f403c8b2d01ee001400c4031806200cc01c801f007a01e418e800d099a304460b818319ee010425d848c80832cec1e98a64807b01e436b81a302321334013803d1c1a060c1e486ab1a723f3a01ec6d700ea228a01cc031003e00bc007803780062c92019c029006500c60018031000200a4596403180620c140168003120e120c06d8900806300a401b8003000200c436b802510da03dc03c4037860a00a43758033800600c60008b2e805b061c0198347005a38f401b812b0062134401c82d31e6e18c42d48c170cfa052c02986991e5217e40e0838904fa0a5412e86190c2e16e4301869f007a023c0d38499122100f61c486ab00d623e40e1403989a2061c1a384e1077200f42fc868d0d1e16ac2cb80531e5209c414a8cb301fd00c60c38347006638f4016867f19a60b6430a85ad0b2e0ee42b480530d3203fc14a80310b8900de01b8003006600b40c383471c7a0e2c00087e70fd2089c0364037830e0d1c0198e3d005a00dc01c80030002296a01cc187068e38f401c84d100022cd43b588a28073061c1a3867f19a6018c2d6824b00a603e407a8041004500de0168037081a103c0018b88806f235c205800314f900ce1a3802d030e00dc02985ab0d1a17e42fe86991e520a54139804d006615aa01bc037068e00b41c580390bf21a3434786330b2e0b3c794830304e2011a01cc039016a040a01cc27d068e) (ReplayFast.packedGroup 4 0xa4002400980061292002c6b50016000e00f80170036228c007800d003200147fb82c700061a9c013818300122cdc593826f04b21162004c0030026005c00682c7000a1a9c00d80611146002401a4003802e00bc00a80030021005600b802f002a004e00b801b114613dc009401b801e00140068019002e11f40c5802f0036157c0138f89164a006400b80050036157c013800d08fa062c0178f890306003c2bb80250032060c00b80050036157c013847d057a00340c5802f007e09ec4d883ed0131006e00d80138006004a00dc00f002e006c006800508fa062c017801d004e1dac01880a70041007600c8f890041006e00c8017001a001423e818b005e0154013873d1f12004600880448027005c0078b24802300640c1805c801f005c007802f000a0034225809f004e133400c8ff70026228c00881830039004e002807d0019004600b800f005e002400d8004801b005c7fb806f0032005c00486d70022004c00285371aba228c23e82bd0abe003401340118022005c01b80050026005c007802f099a02ec013401d9e8634ca009c0170022007433f8c6d00062c940078012803b005c00a802f001e2d0426b8b248023007400b80090dae008c1828011000a00b41e788a3081a10f438a4023803a005c00486d7000a00b41e788f7087a)) (q (ReplayFast.packedGroup 1 0x80c00080030016078400380670009001e0008003000e002c00680cd0cfd00360008009000600ac06f400b81560002003c005000e0022000c001000b) (ReplayFast.packedGroup 0 0x480050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28600 : (runProg 6 (evenMask 217) (s28600,get4 s28600 0) p28600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h67 h74 h75 h82 h85 h89 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s28600 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6511 u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,(R Z7248 u74 74),Z1327,Z1327⟩,(R u110 Z2327 110),Z3536⟩,⟨⟨(R Z348 u67 67),(R Z6836 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1547 96),Z7445,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2731 u85 85) u118 118),Z3793⟩,⟨⟨(R Z695 u46 46),(R Z6984 u89 89),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1819,(R Z7539 u82 82),Z1819,Z1819⟩,(R Z2996 u121 121),Z4170⟩,⟨⟨(R u21 Z1101 21),(R Z7127 u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2039 48),(R Z7706 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3260 u111 111) u128 128),Z4730⟩⟩,⟨⟨⟨Z179,Z6718,Z179,Z179⟩,⟨Z1404,(R Z7266 u74 74),Z1404,Z1404⟩,(R u112 (R u110 Z2387 110) 112),Z3615⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6884 u74 74),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1600 96),Z7468,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2810 u51 51) u53 53),Z3830⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7013,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7565 u82 82),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z3046 u115 115) u121 121),Z4336⟩,⟨⟨(R u21 Z1163 21),Z7155,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2110,(R Z7729 u89 89),Z2110,Z2110⟩,Z3352,Z5429⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6755 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1451 96),(R Z7291 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2510 113),Z3654⟩,⟨⟨(R u75 Z544 75),(R Z6908 u74 74),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7492 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2865,Z3873⟩,⟨⟨Z990,(R Z7050 u74 74),Z990,Z990⟩,⟨(R u54 Z1934 54),Z7595,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3109,Z4442⟩,⟨⟨(R u32 Z1209 32),(R Z7199 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u110 Z2168 110),Z7770,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3434,(R Z6127 u89 89)⟩⟩,⟨⟨⟨Z295,(R Z6796 u82 82),Z295,Z295⟩,⟨Z1508,Z7415,Z1508,Z1508⟩,Z2665,Z3724⟩,⟨⟨Z621,(R (R Z6948 u82 82) u89 89),Z621,Z621⟩,⟨Z1760,(R (R Z7521 u82 82) u89 89),Z1760,Z1760⟩,Z2952,Z4058⟩,⟨⟨Z1023,(R Z7089 u82 82),Z1023,Z1023⟩,⟨Z1992,(R Z7688 u89 89),Z1992,Z1992⟩,(R Z3156 u121 121),Z4594⟩,⟨⟨Z1258,(R Z7218 u74 74),Z1258,Z1258⟩,⟨(R u48 Z2243 48),Z7815,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3493,(R Z6373 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z6541,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7253 u74 74),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u110 Z2331 110),Z3561⟩,⟨⟨Z353,Z6844,Z353,Z353⟩,⟨(R u96 Z1558 96),Z7450,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u54 Z2754 54),Z3810⟩,⟨⟨(R u110 Z717 110),(R Z6989 u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1828,(R Z7544 u82 82),Z1828,Z1828⟩,Z3006,Z4202⟩,⟨⟨(R u54 Z1114 54),Z7133,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2050 48),(R Z7711 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4906⟩⟩,⟨⟨⟨Z184,(R Z6731 u74 74),Z184,Z184⟩,⟨(R u32 Z1414 32),(R Z7271 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u110 Z2399 110),Z3619⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6891,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1605 96),Z7473,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2822,Z3848⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z7019,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1906,(R Z7580 u89 89),Z1906,Z1906⟩,Z3052,Z4350⟩,⟨⟨Z1180,Z7170,Z1180,Z1180⟩,⟨(R (R Z2135 u73 73) u121 121),Z7734,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3375,Z5481⟩⟩,⟨⟨⟨Z261,(R Z6761 u74 74),Z261,Z261⟩,⟨(R u96 Z1458 96),(R Z7401 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2550 113),Z3665⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6914 u74 74),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1712,(R Z7497 u82 82),Z1712,Z1712⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z3878⟩,⟨⟨Z995,(R Z7071 u89 89),Z995,Z995⟩,⟨(R u110 Z1955 110),Z7605,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3118,Z4458⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,Z7778,Z2189,Z2189⟩,Z3454,(R Z6305 u89 89)⟩⟩,⟨⟨⟨Z309,(R Z6804 u82 82),Z309,Z309⟩,⟨(R (R Z1518 u85 85) u89 89),Z7421,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2669,Z3758⟩,⟨⟨(R u9 Z630 9),(R Z6952 u82 82),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1765,(R Z7525 u82 82),Z1765,Z1765⟩,Z2959,Z4080⟩,⟨⟨(R Z1038 u82 82),(R Z7096 u89 89),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2002,(R Z7693 u89 89),Z2002,Z2002⟩,(R u54 Z3176 54),Z4614⟩,⟨⟨(R u9 Z1266 9),(R Z7224 u74 74),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2255 48),Z7822,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3500,(R Z6407 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z6601,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1371,(R Z7257 u74 74),Z1371,Z1371⟩,Z2341,Z3589⟩,⟨⟨Z379,Z6850,Z379,Z379⟩,⟨Z1572,Z7454,Z1572,Z1572⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3820⟩,⟨⟨(R u75 Z761 75),Z6997,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1847,(R Z7549 u82 82),Z1847,Z1847⟩,Z3018,Z4262⟩,⟨⟨Z1148,Z7138,Z1148,Z1148⟩,⟨Z2089,(R Z7716 u89 89),Z2089,Z2089⟩,Z3320,Z5089⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6741,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1425 32),(R Z7276 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2406 48),Z3635⟩,⟨⟨(R u9 Z462 9),Z6898,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1642 32),Z7478,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2835 u115 115),Z3856⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7038 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1920,(R Z7585 u89 89),Z1920,Z1920⟩,Z3075,Z4370⟩,⟨⟨Z1192,(R Z7189 u74 74),Z1192,Z1192⟩,⟨Z2145,Z7747,Z2145,Z2145⟩,Z3385,Z5614⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6783,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1475 21),(R Z7405 u82 82),(R u21 Z1475 21),(R u21 Z1475 21)⟩,Z2628,Z3704⟩,⟨⟨Z565,(R Z6935 u89 89),Z565,Z565⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7512 u82 82) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u49 Z2902 49),Z3974⟩,⟨⟨Z1002,Z7079,Z1002,Z1002⟩,⟨(R (R Z1973 u104 104) u118 118),Z7615,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3130 u53 53),Z4518⟩,⟨⟨(R u96 Z1236 96),(R (R Z7208 u74 74) u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,Z7791,Z2203,Z2203⟩,Z3460,Z6341⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6811,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),(R Z7436 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2674,Z3763⟩,⟨⟨(R Z665 u73 73),(R Z6960 u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7530 u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2971 u50 50),Z4114⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z7118 u89 89),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2022,(R Z7697 u89 89),Z2022,Z2022⟩,(R (R Z3206 u118 118) u128 128),Z4662⟩,⟨⟨(R Z1276 u17 17),(R (R Z7239 u74 74) u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2307,Z7831,Z2307,Z2307⟩,Z3510,Z6435⟩⟩⟩,⟨⟨⟨⟨Z161,Z6645,Z161,Z161⟩,⟨(R u75 Z1394 75),(R Z7262 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 (R u110 Z2377 110) 112),Z3595⟩,⟨⟨(R Z400 u80 80),Z6865,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1576 32),Z7459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2797,Z3825⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7005,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7556 u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3025 u51 51),Z4318⟩,⟨⟨(R u21 Z1159 21),Z7150,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u9 Z2096 9),(R Z7721 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3335,Z5213⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6750 u74 74) u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1444 96),(R Z7287 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 (R Z2471 u46 46) 48),Z3644⟩,⟨⟨Z471,(R (R Z6903 u74 74) u82 82),Z471,Z471⟩,⟨(R u96 Z1648 96),Z7487,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2840,Z3868⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7043 u74 74),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1925,Z7590,Z1925,Z1925⟩,(R (R Z3103 u108 108) u128 128),Z4422⟩,⟨⟨(R Z1198 u85 85),(R Z7194 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2156,Z7755,Z2156,Z2156⟩,Z3397,Z6003⟩⟩,⟨⟨⟨Z286,Z6789,Z286,Z286⟩,⟨(R u21 Z1484 21),(R Z7410 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R Z2649 u50 50) u51 51),Z3713⟩,⟨⟨Z591,Z6939,Z591,Z591⟩,⟨Z1752,(R (R Z7516 u82 82) u89 89),Z1752,Z1752⟩,(R u49 Z2910 49),Z4006⟩,⟨⟨Z1014,(R (R Z7084 u82 82) u89 89),Z1014,Z1014⟩,⟨Z1988,Z7627,Z1988,Z1988⟩,Z3145,Z4538⟩,⟨⟨(R u96 Z1245 96),(R (R Z7213 u74 74) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2230 75),Z7801,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3467,(R Z6361 u82 82)⟩⟩,⟨⟨⟨Z336,(R Z6831 u89 89),Z336,Z336⟩,⟨(R u32 Z1533 32),(R Z7441 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2678 u115 115),Z3769⟩,⟨⟨Z671,Z6967,Z671,Z671⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7535 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2989,Z4142⟩,⟨⟨Z1095,(R Z7122 u89 89),Z1095,Z1095⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7702 u89 89),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3229,Z4702⟩,⟨⟨Z1316,(R (R Z7244 u74 74) u89 89),Z1316,Z1316⟩,⟨Z2314,Z7852,Z2314,Z2314⟩,Z3521,(R Z6499 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6517 u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1328,(R Z7249 u74 74),Z1328,Z1328⟩,(R u110 Z2328 110),Z3540⟩,⟨⟨(R Z349 u67 67),(R Z6837 u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1548 96),Z7446,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u54 Z2748 54),Z3794⟩,⟨⟨(R Z697 u46 46),(R Z6985 u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1820,(R Z7540 u82 82),Z1820,Z1820⟩,(R Z2997 u121 121),Z4178⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z7128,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u48 Z2041 48),(R Z7708 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3261 u111 111) u128 128),Z4802⟩⟩,⟨⟨⟨Z180,(R Z6720 u89 89),Z180,Z180⟩,⟨(R u75 Z1406 75),(R Z7268 u74 74),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 (R u110 Z2388 110) 112),Z3616⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z6886,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1601 96),Z7470,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2813 u51 51) u53 53),Z3842⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7015,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7566 u82 82),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z3047 u115 115) u121 121),Z4338⟩,⟨⟨(R u21 Z1164 21),Z7156,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2130 u121 121),(R Z7730 u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3357,Z5436⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6756 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1452 96),(R Z7292 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2516 113),Z3656⟩,⟨⟨(R u75 Z545 75),(R Z6909 u74 74),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7493 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z3874⟩,⟨⟨Z991,(R Z7051 u74 74),Z991,Z991⟩,⟨(R u54 Z1936 54),Z7598,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3112,Z4446⟩,⟨⟨(R u32 Z1210 32),(R Z7200 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2170,Z7772,Z2170,Z2170⟩,Z3439,(R (R Z6177 u74 74) u82 82)⟩⟩,⟨⟨⟨Z296,(R Z6797 u82 82),Z296,Z296⟩,⟨(R (R Z1513 u85 85) u89 89),Z7416,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2666,Z3733⟩,⟨⟨Z622,(R Z6949 u82 82),Z622,Z622⟩,⟨Z1761,(R Z7522 u82 82),Z1761,Z1761⟩,Z2953,Z4062⟩,⟨⟨Z1024,(R Z7092 u82 82),Z1024,Z1024⟩,⟨Z1993,(R Z7689 u89 89),Z1993,Z1993⟩,(R Z3157 u121 121),Z4602⟩,⟨⟨(R u9 Z1260 9),(R Z7219 u74 74),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2247 48),Z7816,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3495,(R Z6375 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6543,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7254 u74 74),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,Z2338,Z3564⟩,⟨⟨Z354,Z6845,Z354,Z354⟩,⟨(R u96 Z1559 96),Z7451,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3813⟩,⟨⟨Z724,(R Z6990 u89 89),Z724,Z724⟩,⟨Z1834,(R Z7545 u82 82),Z1834,Z1834⟩,Z3009,Z4210⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7134,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2083,(R Z7712 u89 89),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z4953⟩⟩,⟨⟨⟨Z185,Z6733,Z185,Z185⟩,⟨(R u32 Z1418 32),(R Z7272 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2402 48),Z3620⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z6892,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1606 96),Z7475,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2823,Z3852⟩,⟨⟨Z936,Z7020,Z936,Z936⟩,⟨Z1911,(R Z7581 u89 89),Z1911,Z1911⟩,Z3054,Z4354⟩,⟨⟨Z1181,Z7171,Z1181,Z1181⟩,⟨Z2136,Z7737,Z2136,Z2136⟩,Z3378,Z5484⟩⟩,⟨⟨⟨Z262,(R Z6763 u74 74),Z262,Z262⟩,⟨Z1466,(R Z7402 u82 82),Z1466,Z1466⟩,(R u113 Z2551 113),Z3668⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6916 u74 74),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1723,(R Z7498 u82 82),Z1723,Z1723⟩,(R u49 Z2895 49),Z3880⟩,⟨⟨Z997,Z7072,Z997,Z997⟩,⟨Z1957,Z7611,Z1957,Z1957⟩,Z3121,Z4462⟩,⟨⟨(R u96 Z1229 96),(R (R Z7205 u74 74) u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2192,Z7779,Z2192,Z2192⟩,Z3455,(R Z6307 u89 89)⟩⟩,⟨⟨⟨Z310,(R Z6805 u82 82),Z310,Z310⟩,⟨Z1519,Z7422,Z1519,Z1519⟩,Z2671,Z3759⟩,⟨⟨(R u9 Z631 9),(R Z6953 u82 82),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1770,(R Z7527 u82 82),Z1770,Z1770⟩,Z2965,Z4086⟩,⟨⟨(R Z1039 u82 82),Z7097,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2015,(R Z7694 u89 89),Z2015,Z2015⟩,(R Z3181 u46 46),Z4618⟩,⟨⟨Z1267,(R Z7225 u74 74),Z1267,Z1267⟩,⟨(R u48 Z2261 48),Z7828,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3501,Z6409⟩⟩⟩,⟨⟨⟨⟨Z141,Z6603,Z141,Z141⟩,⟨Z1375,(R Z7258 u74 74),Z1375,Z1375⟩,(R Z2347 u111 111),Z3591⟩,⟨⟨Z380,Z6852,Z380,Z380⟩,⟨(R u32 Z1573 32),Z7455,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2787,Z3821⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6998,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1848,(R Z7550 u82 82),Z1848,Z1848⟩,(R Z3020 u51 51),Z4270⟩,⟨⟨(R u21 Z1149 21),Z7139,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u9 Z2090 9),(R Z7717 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3322,Z5093⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6745,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1430 32),(R Z7277 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2408 48),Z3639⟩,⟨⟨(R u9 Z465 9),Z6899,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1643 96),Z7483,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2836 u115 115),Z3859⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7039 u74 74) u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1922,(R Z7586 u89 89),Z1922,Z1922⟩,Z3078,Z4386⟩,⟨⟨Z1193,(R (R Z7191 u74 74) u89 89),Z1193,Z1193⟩,⟨Z2146,Z7750,Z2146,Z2146⟩,Z3388,Z5640⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6784,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1480 21),(R Z7407 u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2645,Z3708⟩,⟨⟨(R Z587 u11 11),Z6936,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7513 u82 82) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2904 49),Z3986⟩,⟨⟨Z1003,Z7080,Z1003,Z1003⟩,⟨Z1977,Z7616,Z1977,Z1977⟩,(R Z3131 u53 53),Z4526⟩,⟨⟨(R u96 Z1241 96),(R (R Z7209 u74 74) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2206,Z7796,Z2206,Z2206⟩,Z3462,Z6343⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6814,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),(R Z7437 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2675 u115 115),Z3764⟩,⟨⟨(R Z666 u73 73),Z6961,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7531 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2985,Z4126⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7119 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7698 u89 89),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3211,Z4666⟩,⟨⟨Z1307,(R (R Z7240 u74 74) u89 89),Z1307,Z1307⟩,⟨Z2309,Z7832,Z2309,Z2309⟩,Z3515,(R Z6493 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6647,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1395,(R Z7263 u74 74),Z1395,Z1395⟩,(R u112 (R u110 Z2378 110) 112),Z3596⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6868,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1577 32),Z7460,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2807,Z3826⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7006,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7562 u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3031,Z4326⟩,⟨⟨(R u21 Z1160 21),Z7151,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u9 Z2099 9),(R Z7722 u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3337,Z5215⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6751 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1445 96),(R Z7288 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3645⟩,⟨⟨Z472,(R Z6904 u74 74),Z472,Z472⟩,⟨(R u96 Z1649 96),Z7488,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u54 Z2841 54),Z3869⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7044 u74 74),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u54 Z1927 54),Z7591,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z3104 u108 108) u128 128),Z4426⟩,⟨⟨(R Z1200 u85 85),(R Z7195 u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2159 u46 46),Z7767,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3399,(R Z6057 u89 89)⟩⟩,⟨⟨⟨Z289,Z6792,Z289,Z289⟩,⟨(R u21 Z1486 21),(R Z7412 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R Z2650 u50 50) u51 51),Z3715⟩,⟨⟨(R u75 Z599 75),Z6944,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1756,(R (R Z7518 u82 82) u89 89),Z1756,Z1756⟩,(R u49 Z2911 49),Z4014⟩,⟨⟨Z1015,(R Z7085 u82 82),Z1015,Z1015⟩,⟨Z1989,Z7630,Z1989,Z1989⟩,(R Z3152 u121 121),Z4546⟩,⟨⟨(R u96 Z1247 96),(R (R Z7214 u74 74) u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2231 75),Z7802,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3488,(R Z6363 u82 82)⟩⟩,⟨⟨⟨Z342,(R Z6832 u89 89),Z342,Z342⟩,⟨(R u32 Z1534 32),(R Z7442 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2718 113),Z3771⟩,⟨⟨Z676,Z6970,Z676,Z676⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7536 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2993 u121 121),Z4146⟩,⟨⟨(R u21 Z1096 21),(R Z7124 u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2029 u111 111),(R Z7703 u89 89),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3235,Z4706⟩,⟨⟨Z1317,(R (R Z7245 u74 74) u89 89),Z1317,Z1317⟩,Z2315,Z3522,(R Z6501 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6519 u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,(R Z7250 u74 74),Z1330,Z1330⟩,(R u110 Z2329 110),Z3559⟩,⟨⟨(R Z351 u67 67),(R Z6838 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1556 96),Z7447,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u54 Z2749 54),Z3799⟩,⟨⟨Z705,(R Z6986 u89 89),Z705,Z705⟩,⟨Z1821,(R Z7542 u82 82),Z1821,Z1821⟩,Z2999,Z4182⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z7129,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u48 Z2047 48),(R Z7709 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3262 u111 111) u128 128),Z4804⟩⟩,⟨⟨⟨Z181,Z6724,Z181,Z181⟩,⟨(R Z1408 u89 89),(R Z7269 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 (R u110 Z2389 110) 112),Z3617⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6887 u82 82),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1602 96),Z7471,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2815,Z3843⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7016,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7578 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z3049 u115 115) u121 121),Z4342⟩,⟨⟨Z1167,Z7157,Z1167,Z1167⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7731 u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3359,Z5455⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6757 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1456 96),(R Z7398 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2517 113),Z3661⟩,⟨⟨(R u75 Z548 75),(R Z6910 u74 74),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7494 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z3875⟩,⟨⟨Z992,(R Z7052 u74 74),Z992,Z992⟩,⟨(R u54 Z1940 54),Z7601,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3115,Z4450⟩,⟨⟨(R u32 Z1212 32),(R Z7201 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u110 Z2179 110),Z7773,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3451,(R (R Z6189 u74 74) u89 89)⟩⟩,⟨⟨⟨Z298,(R Z6799 u82 82),Z298,Z298⟩,⟨(R (R Z1514 u85 85) u89 89),Z7417,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2667,Z3741⟩,⟨⟨(R u9 Z624 9),(R Z6950 u82 82),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1762,(R Z7523 u82 82),Z1762,Z1762⟩,Z2956,Z4070⟩,⟨⟨Z1025,(R Z7093 u82 82),Z1025,Z1025⟩,⟨Z1994,(R Z7690 u89 89),Z1994,Z1994⟩,Z3158,Z4606⟩,⟨⟨Z1261,(R Z7220 u74 74),Z1261,Z1261⟩,⟨(R u48 Z2253 48),Z7817,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3496,(R Z6377 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6573,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,(R Z7255 u74 74),Z1360,Z1360⟩,Z2339,Z3566⟩,⟨⟨Z377,Z6848,Z377,Z377⟩,⟨(R u96 Z1560 96),Z7452,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3816⟩,⟨⟨Z739,(R Z6991 u89 89),Z739,Z739⟩,⟨Z1840,(R Z7546 u82 82),Z1840,Z1840⟩,Z3011,Z4234⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7135,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2084,(R Z7714 u89 89),Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z4959⟩⟩,⟨⟨⟨Z186,(R Z6734 u82 82),Z186,Z186⟩,⟨(R u32 Z1420 32),(R Z7274 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2403 48),Z3632⟩,⟨⟨(R (R u9 Z429 9) u11 11),Z6893,(R (R u9 Z429 9) u11 11),(R (R u9 Z429 9) u11 11)⟩,⟨(R u96 Z1607 96),Z7476,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2827,Z3854⟩,⟨⟨Z941,Z7021,Z941,Z941⟩,⟨Z1918,(R Z7582 u89 89),Z1918,Z1918⟩,Z3060,Z4362⟩,⟨⟨Z1184,Z7172,Z1184,Z1184⟩,⟨Z2138,Z7739,Z2138,Z2138⟩,Z3380,Z5490⟩⟩,⟨⟨⟨Z267,(R Z6779 u82 82),Z267,Z267⟩,⟨(R u21 Z1471 21),(R Z7403 u82 82),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u113 Z2556 113),Z3670⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6932 u82 82),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7499 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2898 49),Z3881⟩,⟨⟨Z999,Z7075,Z999,Z999⟩,⟨(R u110 Z1959 110),Z7612,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3124,Z4466⟩,⟨⟨(R u96 Z1232 96),(R (R Z7206 u74 74) u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2197,Z7780,Z2197,Z2197⟩,Z3456,Z6333⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6807 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1520 32),(R Z7434 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2672,Z3760⟩,⟨⟨Z634,(R Z6956 u82 82),Z634,Z634⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7528 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2968 u50 50),Z4094⟩,⟨⟨(R Z1041 u82 82),Z7100,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2016,(R Z7695 u89 89),Z2016,Z2016⟩,(R u110 Z3190 110),Z4654⟩,⟨⟨(R u9 Z1270 9),(R Z7226 u74 74),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2295,Z7829,Z2295,Z2295⟩,Z3505,Z6413⟩⟩⟩,⟨⟨⟨⟨Z158,Z6641,Z158,Z158⟩,⟨Z1378,(R Z7259 u74 74),Z1378,Z1378⟩,(R u112 (R u110 Z2375 110) 112),Z3593⟩,⟨⟨Z382,Z6856,Z382,Z382⟩,⟨(R u32 Z1574 32),Z7457,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2795,Z3823⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7000,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1854,(R Z7551 u82 82),Z1854,Z1854⟩,(R Z3021 u51 51),Z4286⟩,⟨⟨(R u21 Z1151 21),Z7141,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u9 Z2093 9),(R Z7719 u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3326,Z5095⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6747,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1432 32),(R Z7280 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2410 48),Z3641⟩,⟨⟨(R u9 Z466 9),Z6900,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1644 96),Z7484,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2838 u115 115),Z3861⟩,⟨⟨Z967,(R Z7040 u74 74),Z967,Z967⟩,⟨Z1923,(R Z7587 u89 89),Z1923,Z1923⟩,Z3080,Z4392⟩,⟨⟨(R Z1196 u85 85),(R Z7192 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2150,Z7752,Z2150,Z2150⟩,Z3390,Z5795⟩⟩,⟨⟨⟨Z277,Z6786,Z277,Z277⟩,⟨(R u21 Z1481 21),(R Z7408 u82 82),(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z2646,Z3710⟩,⟨⟨(R Z588 u11 11),Z6937,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1750,(R (R Z7514 u82 82) u89 89),Z1750,Z1750⟩,(R u49 Z2907 49),Z3990⟩,⟨⟨Z1005,Z7081,Z1005,Z1005⟩,⟨Z1978,Z7617,Z1978,Z1978⟩,Z3133,Z4530⟩,⟨⟨(R u96 Z1242 96),(R (R Z7211 u74 74) u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2212 u11 11),Z7797,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3464,(R (R Z6357 u82 82) u89 89)⟩⟩,⟨⟨⟨Z329,(R Z6829 u89 89),Z329,Z329⟩,⟨(R u32 Z1531 32),(R Z7438 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2676 u115 115),Z3765⟩,⟨⟨(R Z669 u73 73),Z6964,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7532 u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2986,Z4130⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7120 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7699 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3222,Z4674⟩,⟨⟨Z1312,(R (R Z7241 u74 74) u89 89),Z1312,Z1312⟩,⟨Z2312,Z7842,Z2312,Z2312⟩,Z3517,(R Z6495 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6713,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u75 Z1396 75),(R Z7264 u74 74),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u112 (R u110 Z2385 110) 112),Z3613⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6873,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1578 32),Z7465,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2808 u51 51) u53 53),Z3827⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7007,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,(R Z7563 u82 82),Z1871,Z1871⟩,Z3035,Z4330⟩,⟨⟨(R u21 Z1161 21),Z7152,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u9 Z2102 9),(R Z7727 u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3339,Z5368⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6753 u74 74) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1446 96),(R Z7289 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2507 113),Z3649⟩,⟨⟨Z475,(R (R Z6906 u74 74) u89 89),Z475,Z475⟩,⟨(R u96 Z1652 96),(R (R Z7490 u82 82) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u54 Z2843 54),Z3870⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7045 u74 74),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u54 Z1930 54),Z7593,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3105,Z4430⟩,⟨⟨(R u32 Z1203 32),(R Z7196 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2162 u46 46),Z7768,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3410,(R Z6059 u89 89)⟩⟩,⟨⟨⟨Z291,(R Z6793 u82 82),Z291,Z291⟩,⟨Z1489,Z7413,Z1489,Z1489⟩,(R (R Z2651 u50 50) u51 51),Z3716⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6945,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1758,(R (R Z7519 u82 82) u89 89),Z1758,Z1758⟩,(R u49 Z2913 49),Z4022⟩,⟨⟨Z1021,(R Z7086 u82 82),Z1021,Z1021⟩,⟨Z1990,Z7631,Z1990,Z1990⟩,(R Z3153 u121 121),Z4550⟩,⟨⟨Z1255,(R (R Z7216 u74 74) u89 89),Z1255,Z1255⟩,⟨(R u75 Z2235 75),Z7805,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3489,(R Z6365 u82 82)⟩⟩,⟨⟨⟨Z346,(R Z6833 u89 89),Z346,Z346⟩,⟨(R u32 Z1535 32),(R Z7443 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2719 113),Z3773⟩,⟨⟨Z679,(R Z6982 u89 89),Z679,Z679⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7537 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z2994 u121 121),Z4154⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z7125 u89 89),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u48 Z2035 48),(R Z7704 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3248,Z4714⟩,⟨⟨Z1322,(R (R Z7246 u74 74) u89 89),Z1322,Z1322⟩,(R Z2318 u46 46),Z3524,(R Z6503 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6533,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7251 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u110 Z2330 110),Z3560⟩,⟨⟨(R Z352 u67 67),Z6841,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1557 96),Z7449,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u54 Z2750 54),Z3800⟩,⟨⟨(R u110 Z706 110),(R Z6988 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1822,(R Z7543 u82 82),Z1822,Z1822⟩,Z3000,Z4194⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z7130,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u48 Z2048 48),(R Z7710 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4806⟩⟩,⟨⟨⟨Z182,Z6727,Z182,Z182⟩,⟨Z1413,(R Z7270 u74 74),Z1413,Z1413⟩,(R u112 (R u110 Z2390 110) 112),Z3618⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6890 u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1603 96),Z7472,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2821,Z3847⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7018,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1901,(R Z7579 u89 89),Z1901,Z1901⟩,(R (R Z3051 u115 115) u121 121),Z4346⟩,⟨⟨Z1173,Z7162,Z1173,Z1173⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7732 u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3372,Z5477⟩⟩,⟨⟨⟨Z247,(R Z6760 u74 74),Z247,Z247⟩,⟨(R u96 Z1457 96),(R (R Z7400 u82 82) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3663⟩,⟨⟨(R u75 Z557 75),(R Z6913 u74 74),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7495 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2891 u104 104) u128 128),Z3876⟩,⟨⟨Z993,(R Z7068 u82 82),Z993,Z993⟩,⟨(R u54 Z1943 54),Z7604,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3117,Z4454⟩,⟨⟨(R u32 Z1219 32),(R (R Z7202 u74 74) u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7776,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3452,(R (R Z6191 u74 74) u89 89)⟩⟩,⟨⟨⟨Z300,(R Z6803 u82 82),Z300,Z300⟩,⟨(R (R Z1517 u85 85) u89 89),Z7420,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2668,Z3756⟩,⟨⟨Z628,(R Z6951 u82 82),Z628,Z628⟩,⟨Z1763,(R Z7524 u82 82),Z1763,Z1763⟩,Z2958,Z4078⟩,⟨⟨(R Z1036 u82 82),(R Z7094 u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1996,(R Z7691 u89 89),Z1996,Z1996⟩,(R u54 Z3163 54),Z4610⟩,⟨⟨(R u9 Z1264 9),(R Z7223 u74 74),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2254 48),Z7819,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3498,(R Z6405 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,(R Z7256 u74 74),Z1369,Z1369⟩,Z2340,Z3572⟩,⟨⟨Z378,Z6849,Z378,Z378⟩,⟨(R u96 Z1561 96),Z7453,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3817⟩,⟨⟨(R Z747 u11 11),Z6994,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1844,(R Z7548 u82 82),Z1844,Z1844⟩,Z3012,Z4246⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z7136,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u9 Z2087 9),(R Z7715 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3318,Z5088⟩⟩,⟨⟨⟨Z187,(R Z6737 u89 89),Z187,Z187⟩,⟨(R u32 Z1424 32),(R Z7275 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2405 48),Z3633⟩,⟨⟨(R u9 Z460 9),Z6894,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1608 96),Z7477,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2834 u115 115),Z3855⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7036,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R Z7584 u89 89),Z1919,Z1919⟩,Z3061,Z4366⟩,⟨⟨Z1191,(R (R Z7188 u74 74) u82 82),Z1191,Z1191⟩,⟨Z2144,Z7741,Z2144,Z2144⟩,Z3384,Z5513⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z6782 u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1474 21),(R Z7404 u82 82),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R (R Z2574 u82 82) u118 118),Z3680⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6933,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7500 u82 82),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u49 Z2901 49),Z3882⟩,⟨⟨Z1001,Z7076,Z1001,Z1001⟩,⟨(R u110 Z1968 110),Z7614,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R Z3127 u53 53),Z4480⟩,⟨⟨(R u96 Z1235 96),(R (R Z7207 u74 74) u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2201,Z7784,Z2201,Z2201⟩,Z3458,Z6335⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6808,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),(R Z7435 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2673,Z3761⟩,⟨⟨(R u9 Z637 9),(R Z6958 u82 82),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7529 u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z2970 u50 50),Z4102⟩,⟨⟨(R u21 Z1044 21),Z7103,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2019,(R Z7696 u89 89),Z2019,Z2019⟩,(R u110 Z3203 110),Z4658⟩,⟨⟨(R u9 Z1273 9),(R (R Z7238 u74 74) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2306,Z7830,Z2306,Z2306⟩,Z3506,Z6433⟩⟩⟩,⟨⟨⟨⟨Z160,Z6643,Z160,Z160⟩,⟨(R Z1383 u11 11),(R Z7261 u74 74),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u112 (R u110 Z2376 110) 112),Z3594⟩,⟨⟨Z385,Z6860,Z385,Z385⟩,⟨(R u32 Z1575 32),Z7458,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2796,Z3824⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7003,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,(R Z7555 u82 82),Z1860,Z1860⟩,(R Z3023 u51 51),Z4294⟩,⟨⟨(R u21 Z1152 21),Z7143,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2095,(R Z7720 u89 89),Z2095,Z2095⟩,Z3328,Z5110⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6749 u74 74),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1440 96),(R Z7281 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2467 48),Z3642⟩,⟨⟨(R u9 Z469 9),(R Z6902 u74 74),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1645 96),Z7486,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2839 u115 115),Z3866⟩,⟨⟨(R Z984 u115 115),(R (R Z7042 u74 74) u89 89),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1924,Z7588,Z1924,Z1924⟩,(R (R Z3101 u108 108) u128 128),Z4394⟩,⟨⟨(R Z1197 u85 85),(R Z7193 u74 74),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2151,Z7753,Z2151,Z2151⟩,Z3395,Z6001⟩⟩,⟨⟨⟨Z284,Z6787,Z284,Z284⟩,⟨(R u21 Z1483 21),(R Z7409 u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2647,Z3712⟩,⟨⟨(R Z590 u11 11),Z6938,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1751,(R (R Z7515 u82 82) u89 89),Z1751,Z1751⟩,(R u49 Z2908 49),Z3998⟩,⟨⟨Z1009,(R Z7082 u82 82),Z1009,Z1009⟩,⟨Z1981,Z7619,Z1981,Z1981⟩,Z3139,Z4534⟩,⟨⟨(R u96 Z1244 96),(R (R Z7212 u74 74) u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2229,Z7799,Z2229,Z2229⟩,Z3465,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨Z330,(R Z6830 u89 89),Z330,Z330⟩,⟨(R u32 Z1532 32),(R Z7440 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2677 u115 115),Z3767⟩,⟨⟨(R Z670 u73 73),Z6965,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1796,(R Z7533 u82 82),Z1796,Z1796⟩,Z2988,Z4138⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7121 u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7701 u89 89),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3228,Z4686⟩,⟨⟨Z1315,(R (R Z7242 u74 74) u89 89),Z1315,Z1315⟩,⟨Z2313,Z7851,Z2313,Z2313⟩,Z3519,(R Z6497 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z178,Z6716,Z178,Z178⟩,⟨(R u75 Z1403 75),(R Z7265 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 (R u110 Z2386 110) 112),Z3614⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6883,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1599 96),Z7466,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2809 u51 51) u53 53),Z3829⟩,⟨⟨Z894,Z7009,Z894,Z894⟩,⟨Z1873,(R Z7564 u82 82),Z1873,Z1873⟩,Z3044,Z4334⟩,⟨⟨(R u21 Z1162 21),Z7154,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2104 u33 33),(R Z7728 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3351,Z5423⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6754 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1450 96),(R Z7290 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2509 113),Z3651⟩,⟨⟨Z478,(R Z6907 u74 74),Z478,Z478⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7491 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u54 Z2844 54),Z3871⟩,⟨⟨Z989,(R Z7046 u74 74),Z989,Z989⟩,⟨Z1931,Z7594,Z1931,Z1931⟩,Z3108,Z4434⟩,⟨⟨(R u32 Z1206 32),(R Z7198 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u110 Z2167 110),Z7769,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3433,(R Z6125 u89 89)⟩⟩,⟨⟨⟨Z294,(R (R Z6795 u82 82) u89 89),Z294,Z294⟩,⟨Z1502,Z7414,Z1502,Z1502⟩,(R (R Z2652 u50 50) u51 51),Z3719⟩,⟨⟨Z618,(R Z6946 u82 82),Z618,Z618⟩,⟨Z1759,(R (R Z7520 u82 82) u89 89),Z1759,Z1759⟩,Z2946,Z4050⟩,⟨⟨Z1022,(R Z7088 u82 82),Z1022,Z1022⟩,⟨Z1991,Z7632,Z1991,Z1991⟩,(R Z3154 u121 121),Z4562⟩,⟨⟨(R u9 Z1257 9),(R Z7217 u74 74),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7812,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3491,(R Z6367 u82 82)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6835 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1546 96),Z7444,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2724 113),Z3774⟩,⟨⟨(R Z694 u46 46),(R Z6983 u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1818,(R Z7538 u82 82),Z1818,Z1818⟩,(R Z2995 u121 121),Z4162⟩,⟨⟨(R u21 Z1100 21),(R Z7126 u89 89),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2038 48),(R Z7705 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3258 u111 111) u128 128),Z4722⟩,⟨⟨Z1325,(R (R Z7247 u74 74) u89 89),Z1325,Z1325⟩,(R u110 Z2326 110),Z3525,(R Z6509 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28600 ok28600)
