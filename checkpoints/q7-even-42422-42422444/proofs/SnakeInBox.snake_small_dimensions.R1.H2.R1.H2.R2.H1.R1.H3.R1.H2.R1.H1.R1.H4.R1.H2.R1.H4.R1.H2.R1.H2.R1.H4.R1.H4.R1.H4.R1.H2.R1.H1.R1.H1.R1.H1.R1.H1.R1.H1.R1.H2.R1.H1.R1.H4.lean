import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31879 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391835) (lf 9224416980828165046342) (lf 286731)) (node (lf 16376103093) (lf 7600896313666168111132) (lf 16376103093) (lf 16376103093)) (node (lf 14564368595) (lf 17248977012) (lf 14564368595) (lf 14564368595)) (node (lf 66528305913909) (lf 891797393312530452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 84664811470856) (lf 52232909905995) (lf 52232909905995)) (node (lf 67627146502203) (lf 111060741341206) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85835946946058649289785356) (lf 963864884029186092) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 9298077857433082495048) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 134148203380748) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 91262820859940) (lf 3252619) (lf 3252619))) (node (node (lf 101166882300070) (lf 9297933711458680799248) (lf 101166882300070) (lf 101166882300070)) (node (lf 43435743043599) (lf 1062938032275816462) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 9224047654872394416142) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 9224480013630762303526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 15944059559947) (lf 3178857) (lf 9076861044835752968266) (lf 15944059559947)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 945864778902454305) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 13288128532) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 756688304778575896) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 8855247897879028072492) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 137447141048328) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 9224317875248083648534) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 954865381221621818) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135754527527676485877768) (lf 9372063002007264231514) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761937) (lf 137447141048332) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 111055640870948) (lf 3326217) (lf 3326217))) (node (node (lf 26941189316623) (lf 6641584554839210524696) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 10805755926) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127639757) (lf 7453232281387094294542) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277107) (lf 115462277578826) (lf 3277107) (lf 3277107)))) (node (node (node (lf 43433863667727) (lf 3277173) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 6862972508620426952734) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 1157560360003092588) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775308983) (lf 1044943972181000212) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 774704902311346204) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1056831) (lf 8043708252224643252268) (lf 1056831) (lf 1056831)) (node (lf 9224371956382669815962) (lf 909835981346619400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 108861986488346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319069) (lf 1135023662652096579) (lf 1319069) (lf 1319069)) (node (lf 58829174300683) (lf 1056776) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105553) (lf 134148203626508) (lf 2105553) (lf 2105553)) (node (lf 3293461) (lf 1044950569250865188) (lf 3293461) (lf 3293461))) (node (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 1056804) (lf 5436416017) (lf 5436416017)) (node (lf 17114734767) (lf 909805195020877838) (lf 17114734767) (lf 17114734767)) (node (lf 3162439) (lf 137454792163436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 67623924949019) (lf 9150422816960100646942) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 1044913185854963720) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 693636808403271702) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738707979) (lf 810740296400142376) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1126029657402867720) (lf 14832804045) (lf 14832804045)) (node (lf 17114816759) (lf 7748524308352129875994) (lf 17114816759) (lf 17114816759))) (node (node (lf 100617059377319) (lf 6862891436130552741904) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 141301337702412) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361843598065704) (lf 1126035154961088524) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375389) (lf 1044926379994791974) (lf 3375389) (lf 3375389))) (node (node (lf 1378133375302656034) (lf 6862963500321660567580) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157712302146) (lf 409633) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175177961) (lf 9224281842053018107918) (lf 16175177961) (lf 16175177961)) (node (lf 3490125) (lf 1126027458379579442) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 40133852274697) (lf 3408225) (lf 9224471024023693590598) (lf 40133852274697)) (node (lf 65424767508531) (lf 8855274910680699322396) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443449557) (lf 16778272890) (lf 16443449557) (lf 16443449557)) (node (lf 1675407238955171892) (lf 1107970178647539732) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039680132513813) (lf 774698305241579536) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107357) (lf 9372026945722454507560) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 945840589646282760) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140459) (lf 134150485868566) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 121508719730843) (lf 1135001672419401772) (lf 121508719730843) (lf 121508719730843)) (node (lf 1468220762355195970) (lf 8855419052257054507084) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070879) (lf 909809593067159564) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 1062940778772611108) (lf 3318163) (lf 3318163))) (node (node (lf 1044936280432255142) (lf 9372080975723843518480) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 100948774286038799349235726) (lf 88521021014036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 15570108466) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217707533) (lf 3457387) (lf 9224435001823744327762) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 9372080982320913285148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748119) (lf 1157554859894734918) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511223) (lf 15838576660) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117659959230615) (lf 819738699561877528) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341871) (lf 7379535393577343860780) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 409608) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732019293) (lf 9224480004834669281302) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 1135009369000796218) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012103) (lf 9372081032898448162936) (lf 15638012103) (lf 15638012103)) (node (lf 1827037) (lf 1125991174495322124) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 137447141163044) (lf 3326221) (lf 3326221))) (node (node (lf 97318524477583) (lf 7527046284777389129752) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1098966829831716886) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 9076545759876487626766) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359035) (lf 135253487173706) (lf 3359035) (lf 3359035)))) (node (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 7822230222052832739358) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 78066265194504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371822294) (lf 945866977925742612) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454294) (lf 918820090991370268) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1056825) (lf 9298140892434703007788) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1107994367903711240) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 129752707727386) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 1135026961187029027) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 137449758998536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876579) (lf 1098987168514752524) (lf 876579) (lf 876579)) (node (lf 3277079) (lf 1126034055449444388) (lf 3277079) (lf 3277079))) (node (node (lf 11879702701) (lf 7600770212876601507868) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 111061479538724) (lf 16174948559) (lf 16174948559)) (node (lf 15772278959) (lf 1107963581577969678) (lf 15772278959) (lf 15772278959)) (node (lf 3342663) (lf 909835981346619442) (lf 3342663) (lf 3342663)))) (node (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 104466222637210) (lf 8043699237328807100446) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 2416082952) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 9002704744784033169430) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404369013426501148682) (lf 954855485616971816) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105521) (lf 9150548930943806783542) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 9529573388) (lf 14832738461) (lf 14832738461)) (node (lf 1056895) (lf 8560199061995336056858) (lf 1056895) (lf 1056895))) (node (node (lf 12215238823) (lf 6862900443329807499280) (lf 12215238823) (lf 12215238823)) (node (lf 12249124504285802504204) (lf 141303619682316) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136904835670185) (lf 78068681179150) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490077) (lf 8707755006783841157158) (lf 3490077) (lf 3490077))) (node (node (lf 33538661834789) (lf 9371720694350722990108) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 17248600134) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 9224416950041839468558) (lf 132507057856721) (lf 132507057856721)) (node (lf 3195219) (lf 1126035154961088562) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 9002956974950468698186) (lf 1188989886728896521)) (node (lf 30239992635415) (lf 8043681221830785957916) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254355) (lf 111061479538738) (lf 65426915254355) (lf 65426915254355)) (node (lf 134706483601589) (lf 108856349065236) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447000599) (lf 918813493921603600) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 6715425585324827770924) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1107970178647539720) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578857179) (lf 1125982378402398230) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1302559) (lf 819754092724666420) (lf 1302559) (lf 1302559)) (node (lf 13826064583) (lf 9372062994310682837068) (lf 13826064583) (lf 13826064583)) (node (lf 17114587343) (lf 84665750994956) (lf 17114587343) (lf 17114587343)) (node (lf 3449251) (lf 13556596772) (lf 3449251) (lf 3449251))) (node (node (lf 11068532865974057410572) (lf 6862891440528599253016) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300559) (lf 10804936724) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 9529753614) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 16778215474) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171471) (lf 3375473) (lf 9076897090125446414440) (lf 1171471)) (node (lf 1515577) (lf 8043537107742221467678) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 945866983227408458) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537923153974) (lf 108856349179924) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 13745439023113) (lf 927825091357073432) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 9371783753541599313964) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 15570108424) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 945840589646364698) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627843104910) (lf 1135017065582231619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638143177) (lf 137449759055994) (lf 15638143177) (lf 15638143177)) (node (lf 1826977) (lf 14093533196) (lf 1826977) (lf 1826977)) (node (lf 3408145) (lf 1098987168514752548) (lf 3408145) (lf 3408145))) (node (node (lf 11745419407) (lf 6715425574329711493144) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 891801247240732698) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399415980) (lf 111060204470286) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3350935) (lf 134154512400466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95668115996815) (lf 3375481) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 8043600158137004769310) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 135247849160712) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1107996566926999572) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 810734798842003486) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1062960569982205960) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 891797393312727066) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315075283132653602) (lf 1135043453861691459) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 129207314784459) (lf 17247141900) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 1098989367538040844) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 111061815083046) (lf 3424537) (lf 3424537))) (node (node (lf 11879686313) (lf 8855148809891132719132) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 137449758998564) (lf 14027432081) (lf 14027432081)) (node (lf 131957100495022) (lf 8707754993589701623822) (lf 131957100495022) (lf 131957100495022)) (node (lf 3162443) (lf 1126008766681628722) (lf 3162443) (lf 3162443)))) (node (node (node (lf 96767761850510) (lf 3506557) (lf 96767761850510) (lf 96767761850510)) (node (lf 137451571470490) (lf 8855419026968287068190) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 111055640625160) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1062931982679572502) (lf 2056315) (lf 2056315))) (node (node (lf 119859250954395) (lf 1134999473396146216) (lf 119859250954395) (lf 119859250954395)) (node (lf 614467) (lf 8043735281518988918842) (lf 614467) (lf 614467)) (node (lf 6376087631) (lf 84664140333068) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 9224317877447106904090) (lf 2105599) (lf 2105599))) (node (node (lf 22542605918217) (lf 6641602564839673528336) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480331) (lf 88520215658510) (lf 15906480331) (lf 15906480331)) (node (lf 136355079848104) (lf 6124994650483552600078) (lf 136355079848104) (lf 136355079848104)) (node (lf 3440927) (lf 8707908129171172032550) (lf 3440927) (lf 3440927))) (node (node (lf 64325255864357) (lf 6862999529118679597084) (lf 64325255864357) (lf 64325255864357)) (node (lf 133055269994707) (lf 17248632906) (lf 133055269994707) (lf 133055269994707)) (node (lf 16443662547) (lf 9224480000436622770190) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 9002920943954426413126) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 5033271307) (lf 3228003) (lf 9003056054142271029322) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 8043744272225569259548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 141303619682354) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 891803990382395412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033067543) (lf 1134986279256612880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 7600869300864496861228) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 3355738120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501002938) (lf 8707773012386257649686) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 34636696870927) (lf 981883680853614644) (lf 34636696870927) (lf 34636696870927)) (node (lf 48933166964745) (lf 8855419057754612645974) (lf 48933166964745) (lf 48933166964745)) (node (lf 778329) (lf 3355738124) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 16375513124) (lf 3178761) (lf 3178761))) (node (node (lf 129754989985965) (lf 6641539518842936737816) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439695047) (lf 129753177489428) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429788191944845393964) (lf 1107963581577854990) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457327) (lf 129755660517446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 43433863553039) (lf 3482023) (lf 9224480052113669275756) (lf 43433863553039)) (node (lf 3825639465) (lf 7527046288075924013086) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1157554860700041298) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538391) (lf 135247849472020) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84626873552489231146975240) (lf 1116976278525206552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17114325151) (lf 8855337969871575646252) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 16778215432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 91269800181786) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 1135019264605519939) (lf 270365) (lf 270365)) (node (lf 58829979623499) (lf 8657207304) (lf 58829979623499) (lf 58829979623499)) (node (lf 1810593) (lf 16509747212) (lf 1810593) (lf 1810593)) (node (lf 3522833) (lf 1062960569982205988) (lf 3522833) (lf 3522833))) (node (node (lf 3288719401) (lf 9372080980121890029592) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 1157554856941944858) (lf 5436448841) (lf 5436448841)) (node (lf 17114734827) (lf 134149948997646) (lf 17114734827) (lf 17114734827)) (node (lf 3473729) (lf 135255500439656) (lf 3473729) (lf 3473729)))) (node (node (node (lf 113261375897743) (lf 3473785) (lf 113261375897743) (lf 113261375897743)) (node (lf 1531963) (lf 7822257243650597011486) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 9529573384) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943320) (lf 1099008059235991572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 50031738724379) (lf 1116979577060089886) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 7896026217641687826484) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1126015363751493640) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893577470014) (lf 1098962979258777626) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10846928735012546469922) (lf 7526956208386795044880) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128656686547147) (lf 2105356) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500509225) (lf 1108013059601661964) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244315) (lf 134151559610406) (lf 3244315) (lf 3244315))) (node (node (lf 16174686377) (lf 6641584557038233780252) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 17248337958) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188991568) (lf 8560199055398266290190) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3375437) (lf 1098989367538040882) (lf 3375437) (lf 3375437)))) (node (node (node (lf 114361021759633) (lf 3408255) (lf 114361021759633) (lf 114361021759633)) (node (lf 4094124077) (lf 6641602578033813061672) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 137447140917256) (lf 16711884953) (lf 16711884953)) (node (lf 68727732002907) (lf 8707610882799672016918) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 33537051025429) (lf 900814488306475052) (lf 33537051025429) (lf 33537051025429)) (node (lf 1745097) (lf 9298140900131284402234) (lf 1745097) (lf 1745097)) (node (lf 8523604055) (lf 3355607052) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 9076861018447473901594) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 7895981161854204739600) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815690) (lf 9530515470) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8255266891) (lf 8559964868217642598414) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 9003074048749571244070) (lf 3178789) (lf 3178789))) (node (node (lf 12617973941) (lf 6863008536317934354460) (lf 12617973941) (lf 12617973941)) (node (lf 64327135158293) (lf 15839010924) (lf 64327135158293) (lf 64327135158293)) (node (lf 1126035163149394130) (lf 1125982378402168852) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3359063) (lf 8707809067571555745862) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548875) (lf 3473755) (lf 9003074066341757288518) (lf 548875)) (node (lf 134153036562613) (lf 7822257242551085383708) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832804051) (lf 16510099574) (lf 14832804051) (lf 14832804051)) (node (lf 68727329169461) (lf 945840589646282772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243022086335823893) (lf 684626312694005776) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094009373) (lf 8043618178033072422952) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 10334978056) (lf 67626341195859) (lf 67626341195859)) (node (lf 13946306041455445884986) (lf 115458787917846) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 85837127663781805736280084) (lf 981879282807103532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512367419458) (lf 9298239987019668127816) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967070935) (lf 135247849226252) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 891803990382395428) (lf 3260675) (lf 3260675))) (node (node (lf 1044936280432255142) (lf 9371720687753653223440) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 52232104534031) (lf 1098966829294845966) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056427) (lf 693632410356760590) (lf 2056427) (lf 2056427)) (node (lf 3326245) (lf 13288128562) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42332338626571) (lf 3211625) (lf 9076897073632771997770) (lf 42332338626571)) (node (lf 135802505322663) (lf 9298140883638609985564) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 945864784204152902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982617780) (lf 13556596756) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 774702703288090648) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 9150395803058917769260) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 11140382728) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 9224416954439885979670) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 981886979388497978) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12101532535098593320968) (lf 9298276037806919712880) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1056857) (lf 11140382732) (lf 1056857) (lf 1056857)) (node (lf 3178765) (lf 115454224252964) (lf 3178765) (lf 3178765))) (node (node (lf 34637770711055) (lf 6715371531134182948888) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 17248206870) (lf 13893197967) (lf 13893197967)) (node (lf 139104127639725) (lf 8560036925811680657422) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309875) (lf 127556905664586) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9961593097067841052682) (lf 3309941) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 8043564129339985739806) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1126029660020228204) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1062958370958917652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101165808427158) (lf 783712101566103580) (lf 101165808427158) (lf 101165808427158)) (node (lf 499769) (lf 9150539918246993887276) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 945864778902454280) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 111061009776666) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319065) (lf 1117010363385823299) (lf 1319065) (lf 1319065)) (node (lf 58829979607051) (lf 2105352) (lf 58829979607051) (lf 58829979607051)) (node (lf 1712289) (lf 909835981346619404) (lf 1712289) (lf 1712289)) (node (lf 3326229) (lf 1062964968028782628) (lf 3326229) (lf 3326229))) (node (node (lf 3288670225) (lf 6862900449926877265948) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 2105380) (lf 7583965201) (lf 7583965201)) (node (lf 16174932143) (lf 1044913185855258638) (lf 16174932143) (lf 16174932143)) (node (lf 3211591) (lf 135256305746036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 44531361882121) (lf 3277179) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751533025091610) (lf 9297996769550045495326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 1098956382188716040) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 84672461881366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404224882845128286218) (lf 837761894164414504) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515681) (lf 9372080995515052818484) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1126035154961088520) (lf 16980353237) (lf 16980353237)) (node (lf 17114816735) (lf 8707755000186771390490) (lf 17114816735) (lf 17114816735))) (node (node (lf 100067236446375) (lf 8043483056850111528976) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249124504285802504266) (lf 129753177489420) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136905372803273) (lf 78067741655054) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 1062940778772709414) (lf 3391773) (lf 3391773))) (node (node (lf 1378133375436873762) (lf 7822194192156302082076) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1522266157846519874) (lf 1318962) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175177937) (lf 8707809036785230168078) (lf 16175177937) (lf 16175177937)) (node (lf 3539277) (lf 1099008059235991602) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 40134926016521) (lf 3440993) (lf 9224480031222948347974) (lf 40134926016521)) (node (lf 65424767508503) (lf 9150422815860589019164) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482325) (lf 17249026170) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028083) (lf 1125984577425457172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 810727102260609040) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1044919782924828680) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140443) (lf 135249997512726) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120957017759898) (lf 810743594935025710) (lf 120957017759898) (lf 120957017759898)) (node (lf 1468220762757849154) (lf 9298140910026889052236) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967038159) (lf 84664811470860) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 1125991174495322148) (lf 3326211) (lf 3326211))) (node (node (lf 127555698294953) (lf 5829873772398985314328) (lf 127555698294953) (lf 127555698294953)) (node (lf 12322848423588720590862) (lf 270356) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930667) (lf 7453178238191565750286) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 15838576690) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3178861) (lf 9224471030620763357266) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 6715371534432717832222) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 1098987171535028294) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440148023) (lf 16375513108) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 837753098071392280) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 13288128520) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732019261) (lf 10335059994) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010483411371519295630) (lf 954873077803057219) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107132035271) (lf 10805583884) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827033) (lf 409612) (lf 1827033) (lf 1827033)) (node (lf 3211535) (lf 909835981346619428) (lf 3211535) (lf 3211535))) (node (node (lf 11879702695) (lf 7822194189957278826520) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 1125988427595989014) (lf 14966972559) (lf 14966972559)) (node (lf 132507057627309) (lf 9224119712466432475150) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391803) (lf 137452510462026) (lf 3391803) (lf 3391803)))) (node (node (node (lf 113810124972175) (lf 3277175) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 7896017198347805163550) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 98312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371822262) (lf 1044946171204288532) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 118759605141657) (lf 981870486714081308) (lf 118759605141657) (lf 118759605141657)) (node (lf 1056817) (lf 9150666019036560490540) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 1126008766681628680) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 134150754304026) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 1117024657037197379) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 88520215609356) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 194620672196642) (lf 1126008766681628684) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293463) (lf 1126035154961088548) (lf 3293463) (lf 3293463))) (node (node (lf 11879702697) (lf 7822131141761518780444) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 127554154201124) (lf 14027448465) (lf 14027448465)) (node (lf 17114456239) (lf 1125977980355887118) (lf 17114456239) (lf 17114456239)) (node (lf 3424585) (lf 945864778902454322) (lf 3424585) (lf 3424585)))) (node (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 8043708244528061857822) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 91262015406088) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 10066624534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 1080956277062393896) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105505) (lf 8043681238323460374586) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 891790796242665484) (lf 16980353181) (lf 16980353181)) (node (lf 1056893) (lf 9002920919765170602010) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 7526983229984559317008) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 135250735710220) (lf 14027432139) (lf 14027432139)) (node (lf 136355549880520) (lf 909805195020632078) (lf 136355549880520) (lf 136355549880520)) (node (lf 3522845) (lf 9224263840848648126502) (lf 3522845) (lf 3522845))) (node (node (lf 29140480991253) (lf 6715398554930970476572) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361377491) (lf 13556596769) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818463007429755056) (lf 9224434964440348983310) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3227987) (lf 7748542346939895201862) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1188989886728962057) (lf 3539297) (lf 9076743951245441122378) (lf 1188989886728962057)) (node (lf 65424633258023) (lf 8043699236229295472668) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 111059332055090) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104933028053) (lf 111055640756244) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 954842291477438480) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 6862999537914772619308) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1125984577425457160) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578791643) (lf 7453376400973216923670) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 17044242358287) (lf 837768491234181172) (lf 17044242358287) (lf 17044242358287)) (node (lf 14362935495) (lf 9372081008709192351820) (lf 14362935495) (lf 14362935495)) (node (lf 14966972575) (lf 1098962979258581004) (lf 14966972575) (lf 14966972575)) (node (lf 3482023) (lf 14093533220) (lf 3482023) (lf 3482023))) (node (node (lf 12617908397) (lf 7526974227183351070744) (lf 12617908397) (lf 12617908397)) (node (lf 14027448519) (lf 108862456250388) (lf 14027448519) (lf 14027448519)) (node (lf 62129722466349) (lf 78068681310222) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 111063962566726) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43431850270731) (lf 3408241) (lf 9224471042715391262824) (lf 43431850270731)) (node (lf 3825655849) (lf 6420241643651337650206) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 1157540566511796298) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684412239320891446) (lf 111055640870932) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301653) (lf 954846689523949592) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 15838576648) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 1044919782924910618) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843072142) (lf 981896874993221667) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044953874766045382) (lf 10804625416) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810649) (lf 15570108428) (lf 1810649) (lf 1810649)) (node (lf 3440913) (lf 1126008766681628708) (lf 3440913) (lf 3440913))) (node (node (lf 12819226767) (lf 7896017195049270280216) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 891797397272313882) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218401956012) (lf 115458251046926) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375425) (lf 135254024044626) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113260302041231) (lf 3408249) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416524441) (lf 7379535385880762466334) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 78066667864072) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 1126010965704917012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 837756396606275614) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1098989367538040840) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 945840589646479386) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681179164706) (lf 1144050653250650179) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 129207314800843) (lf 88521021014028) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 1107996566926999564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473689) (lf 115459861659686) (lf 3473689) (lf 3473689))) (node (node (lf 11879686289) (lf 9150296715071022415900) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 141304022384676) (lf 16174948553) (lf 16174948553)) (node (lf 139654084542638) (lf 9002902898769591320590) (lf 139654084542638) (lf 139654084542638)) (node (lf 3195211) (lf 945866977925742642) (lf 3195211) (lf 3195211)))) (node (node (node (lf 114359947894926) (lf 3539325) (lf 114359947894926) (lf 114359947894926)) (node (lf 137451705688218) (lf 9150566932148176764958) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 127550328307720) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979499) (lf 1125982378402283542) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119859250970779) (lf 783720897659125804) (lf 119859250970779) (lf 119859250970779)) (node (lf 680003) (lf 8043744288718243676218) (lf 680003) (lf 680003)) (node (lf 8523604059) (lf 2416082956) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 9003056027753991962650) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241189) (lf 6862963493724590800912) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629963) (lf 725164211931660302) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925227) (lf 82472901722126) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 9003056034351061729318) (lf 3473695) (lf 3473695))) (node (node (lf 33538661720085) (lf 7379508363183486566428) (lf 33538661720085) (lf 33538661720085)) (node (lf 133055538430163) (lf 14094180434) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846348531) (lf 693636807732150292) (lf 16846348531) (lf 16846348531)) (node (lf 3391829) (lf 9076707920249398837318) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1812062219) (lf 3260771) (lf 9076843030437243453514) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 9298122869240100470812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 909835981346619425) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135043461982863572) (lf 1044926379994693652) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033116695) (lf 1143993478645571600) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 7822230229749414133804) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 111055640756232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034554964132026) (lf 9002920917566147346454) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 1116991671687995444) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 9150666042126304673878) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 111055640756236) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 16509747236) (lf 3211529) (lf 3211529))) (node (node (lf 15839232173) (lf 6862900447727854010392) (lf 15839232173) (lf 15839232173)) (node (lf 13893198023) (lf 141303619682324) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314162220) (lf 1125977980355772430) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3506479) (lf 134153707094086) (lf 3506479) (lf 3506479)))) (node (node (node (lf 25840603750411) (lf 3506545) (lf 9224480056511715786868) (lf 25840603750411)) (node (lf 3825639449) (lf 7600833264370896437278) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1108000967859552338) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 137447141163028) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054144109948558278664) (lf 1134990677303123992) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516157) (lf 9150485875051465343020) (lf 516157) (lf 516157)) (node (lf 9224371956933029675162) (lf 111055640870920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 8707610884998695272474) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270361) (lf 1117005965339246659) (lf 270361) (lf 270361)) (node (lf 58829040082955) (lf 17247141896) (lf 58829040082955) (lf 58829040082955)) (node (lf 1777873) (lf 16778215436) (lf 1777873) (lf 1777873)) (node (lf 3178773) (lf 1098989367538040868) (lf 3178773) (lf 3178773))) (node (node (lf 3288719377) (lf 6198817663272125448220) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 91270269943844) (lf 7583965261) (lf 7583965261)) (node (lf 16175161551) (lf 135249460641806) (lf 16175161551) (lf 16175161551)) (node (lf 3506497) (lf 137454523727976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 7896044219945569435678) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 78068681129992) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1108019656671526932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 32437673615371) (lf 1134993975838007326) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548465) (lf 7822257255745224917044) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1099005860212703240) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 1107970178647736346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324083581899038754) (lf 8043465042451602014224) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128657491853515) (lf 108862456250380) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361844068098120) (lf 1126027458379579404) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3277083) (lf 135251071254566) (lf 3277083) (lf 3277083))) (node (node (lf 16174686353) (lf 6862945485923151052828) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 1044926383820439590) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188794928) (lf 8707773007988211138574) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3391821) (lf 1107996566926999602) (lf 3391821) (lf 3391821)))) (node (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 7527046293573482151976) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 10066509832) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 9224119716864478986262) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069845) (lf 918828887084392492) (lf 51129237069845) (lf 51129237069845)) (node (lf 1745101) (lf 9371927876426256826426) (lf 1745101) (lf 1745101)) (node (lf 6376054815) (lf 108856348934156) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 9224434971037418749978) (lf 3195139) (lf 3195139))) (node (node (lf 89464347826477860678565896) (lf 8043555114444149587984) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 17248141326) (lf 1695823) (lf 1695823)) (node (lf 1630370142566047818) (lf 8707538820807587446798) (lf 1630370142566047818) (lf 1630370142566047818)) (node (lf 3195173) (lf 9224434977634488516646) (lf 3195173) (lf 3195173))) (node (node (lf 134153036562613) (lf 8043600157037493141532) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544200349672429731860) (lf 17248911468) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007157) (lf 84664811470868) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 9002956972751445442630) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 141841429446666) (lf 3318163) (lf 9076861042636729712710) (lf 141841429446666)) (node (lf 1499191) (lf 7896044218846057807900) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 17248993398) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407239156768820) (lf 1044919782924828692) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039678521868309) (lf 702640711203520528) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107757) (lf 9371864816135868874792) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 84665750994952) (lf 52232909905947) (lf 52232909905947)) (node (lf 13946297033705294348346) (lf 127553416003606) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736280076) (lf 1080958476085649452) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512367419458) (lf 9372026963314640552008) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967070927) (lf 137447140917260) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 945847186716147748) (lf 3285391) (lf 3285391))) (node (node (lf 127555161366694) (lf 8043618164838932889616) (lf 127555161366694) (lf 127555161366694)) (node (lf 52232104501263) (lf 1107974028549603342) (lf 52232104501263) (lf 52232104501263)) (node (lf 1925323) (lf 6125012664882062114830) (lf 1925323) (lf 1925323)) (node (lf 3162407) (lf 13556596786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3309929) (lf 9224471026222716846154) (lf 24740957921293)) (node (lf 135801968320663) (lf 9371927859933582409756) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 945864782056669254) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 14093533204) (lf 2023543) (lf 2023543))) (node (node (lf 100066162573463) (lf 783709902542848024) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1107976775717404680) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084829) (lf 9224434968838395494422) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 87421577519247) (lf 1080966172667043898) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399367) (lf 9372063014101892137072) (lf 14027399367) (lf 14027399367)) (node (lf 1056849) (lf 891803990382395404) (lf 1056849) (lf 1056849)) (node (lf 3244301) (lf 127550328553508) (lf 3244301) (lf 3244301))) (node (node (lf 1360121175547961358) (lf 7895963151853741735960) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14966972615) (lf 88520752775190) (lf 14966972615) (lf 14966972615)) (node (lf 130307900154029) (lf 8707610878401625505806) (lf 130307900154029) (lf 130307900154029)) (node (lf 3326259) (lf 129755928952906) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9961593105863934074890) (lf 3342709) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639157) (lf 6715425577628246376478) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1157562559026380908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 1098987168514752532) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118757994471574) (lf 810733699330375708) (lf 118757994471574) (lf 118757994471574)) (node (lf 499761) (lf 9298113870836938735660) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1062958370958917640) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527037) (lf 115459056353306) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319057) (lf 1080983764853276707) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 111061479538696) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9445732885817342951584) (lf 945864778902454284) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162391) (lf 1126027458379579428) (lf 3162391) (lf 3162391))) (node (node (lf 7583703081) (lf 7379409283991684235292) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 10804936740) (lf 14027448525) (lf 14027448525)) (node (lf 17114685647) (lf 1062927584633176078) (lf 17114685647) (lf 17114685647)) (node (lf 3260743) (lf 137455329034356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 44533509398537) (lf 3342715) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393243) (lf 9371783745845017919518) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 1107963581577674760) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 7748326147769501958166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404368998033204142090) (lf 900812289283219496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 78067741605900) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 9224263834251578359834) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11678318759) (lf 9371648630159615164432) (lf 11678318759) (lf 11678318759)) (node (lf 12249052440094493458444) (lf 141303082745868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 747675606019375118) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440925) (lf 1125991174495420454) (lf 3440925) (lf 3440925))) (node (node (lf 1482805) (lf 8043555121041219354652) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 2105394) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175177905) (lf 9003056021156922195982) (lf 16175177905) (lf 16175177905)) (node (lf 3359055) (lf 1126029657402867762) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 8560235117180634153034) (lf 40134926082057)) (node (lf 34638307680295) (lf 9297996768450533867548) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 108862456250418) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664576213) (lf 294932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 837748700024881168) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1062934181702746120) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067229403) (lf 137449020801046) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 990895282853224602) (lf 954858784151855150) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 9150666036628746534988) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 747682203089190924) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 409636) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 1318932) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712141) (lf 7748326143371455447054) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326247) (lf 16375513138) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797121270329483274) (lf 3244397) (lf 9003074085033454960744) (lf 9887797121270329483274)) (node (lf 1107986675685179542) (lf 6862945487022662680606) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441649815) (lf 1107994370789785670) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 16509747220) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959279767) (lf 900803493190197272) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325111) (lf 8043618180232095678508) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 13556596744) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329366109) (lf 84665751076890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191075032088930599054) (lf 1080973869248479299) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906183) (lf 88520216551438) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 13288128524) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 945864778902454308) (lf 3244303) (lf 3244303))) (node (node (lf 105015105872015) (lf 8043555118842196099096) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 88521021095962) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 9529868302) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473723) (lf 127557442535506) (lf 3473723) (lf 3473723)))) (node (node (node (lf 113811198713999) (lf 3309943) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 8043591150937750011934) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 111055640559624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028513516011702) (lf 1062960569982205972) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1269787) (lf 1134992876326379548) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 9372026947921477763116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 945866977925742600) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 135250265948186) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1135039055815114819) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 10804690956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990891) (lf 945866977925742604) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 11140481062) (lf 3326231) (lf 3326231))) (node (node (lf 11879702673) (lf 7895918118056491204636) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 134151224066084) (lf 14027432137) (lf 14027432137)) (node (lf 139654084772046) (lf 7453376396575170412558) (lf 139654084772046) (lf 139654084772046)) (node (lf 3457353) (lf 1062958370958917682) (lf 3457353) (lf 3457353)))) (node (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 8043735266125826129950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 163848) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302006923448) (lf 82466727821334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119857371906203) (lf 1116985074618007587) (lf 119857371906203) (lf 119857371906203)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 909805195020582924) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 8560235090792355086362) (lf 1056889) (lf 1056889))) (node (node (lf 26940786663461) (lf 7895918111459421437968) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 137449758998540) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549880488) (lf 1098956382188765198) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359007) (lf 7748542329347709157414) (lf 3359007) (lf 3359007))) (node (node (lf 64324987412517) (lf 6862972507520915324956) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 13557309514) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577896691) (lf 9076897040647423164430) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 8560199086184591867974) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1006739467) (lf 3162467) (lf 9224317903835385970762) (lf 1006739467)) (node (lf 65424633258007) (lf 8043708243428550230044) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 141303082745906) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 137447141048340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252030385236410391) (lf 1080943082922860560) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 91262015537160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034555501134042) (lf 7748542320551616135190) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696870935) (lf 918833285130903604) (lf 34636696870935) (lf 34636696870935)) (node (lf 14362984647) (lf 9372026969911710318676) (lf 14362984647) (lf 14362984647)) (node (lf 17114587295) (lf 1125984577425457164) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 15570108452) (lf 3514795) (lf 3514795))) (node (node (lf 129754989985965) (lf 8043483061248158040088) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 111061479538708) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 909805195020763150) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522861) (lf 115462009143366) (lf 3522861) (lf 3522861)))) (node (node (node (lf 25840603766799) (lf 3441009) (lf 9224480049914646020200) (lf 25840603766799)) (node (lf 3825655833) (lf 6641602572536254922782) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1044946175029739594) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537855774774) (lf 127550328553492) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48929945329673) (lf 981868287690825752) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 16375513096) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 1098962979258662938) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 1080976068271767619) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8657141768) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 15838576652) (lf 1810641) (lf 1810641)) (node (lf 3457297) (lf 945866977925742628) (lf 3457297) (lf 3457297))) (node (node (lf 855780697969049742) (lf 8043618169236979400728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 909811795781828634) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930401964) (lf 127552879132686) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408193) (lf 137453047332946) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113261375783055) (lf 3424633) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622825) (lf 7527109338470707314718) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 675618010907656200) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 1126015363751493652) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437539397643) (lf 954849988058832926) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564833) (lf 9297996778346138517550) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1107996566926999560) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728991) (lf 1044919782925025306) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1315079681447600162) (lf 5756068777307456864272) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1053962173398221003) (lf 141297579147276) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642281) (lf 1126015363751493644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 127554489745446) (lf 3490073) (lf 3490073))) (node (node (lf 16174686381) (lf 9297870667660967264284) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 11140382753) (lf 14027399313) (lf 14027399313)) (node (lf 139653681889454) (lf 9224263827654508593166) (lf 139653681889454) (lf 139653681889454)) (node (lf 3244363) (lf 1044946171204288562) (lf 3244363) (lf 3244363)))) (node (node (node (lf 936845490254913678) (lf 3359103) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1548349) (lf 9298140884738121613342) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 134148203380744) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 91269531746326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 810742495423397932) (lf 1286173) (lf 1286173)) (node (lf 14295867593) (lf 8855419042361449857082) (lf 14295867593) (lf 14295867593)) (node (lf 6376087583) (lf 91262015406092) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 9224416956638909235226) (lf 2105593) (lf 2105593))) (node (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513101) (lf 88520215789582) (lf 15906513101) (lf 15906513101)) (node (lf 8255283307) (lf 675618012786769934) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 9076843010646034153510) (lf 3490079) (lf 3490079))) (node (node (lf 64325524299813) (lf 7822230220953321111580) (lf 64325524299813) (lf 64325524299813)) (node (lf 133055538446547) (lf 17248698450) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880275) (lf 10066509844) (lf 16577880275) (lf 16577880275)) (node (lf 3424597) (lf 9224281872839343685702) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 5033287691) (lf 3309923) (lf 9224416983027188301898) (lf 5033287691)) (node (lf 101717107859607) (lf 9371909845535072895004) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 909835985037639750) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863540) (lf 1125991174495322132) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100615985504407) (lf 702645109250031640) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 7896017206044386557996) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 115454224138248) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 9076707893861119770646) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52231030431771) (lf 1116992771199623222) (lf 52231030431771) (lf 52231030431771)) (node (lf 12101532535098593321030) (lf 9298276023513268551766) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1056863) (lf 115454224138252) (lf 1056863) (lf 1056863)) (node (lf 3260681) (lf 16778215460) (lf 3260681) (lf 3260681))) (node (node (lf 129754989985965) (lf 7895918115857467949080) (lf 129754989985965) (lf 129754989985965)) (node (lf 113813078204559) (lf 135250735710228) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 91268994875406) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 135253218738246) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43432789794827) (lf 3539313) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639541) (lf 7895981169550786134046) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1157560358258262098) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 909835981346619412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 1143997876692082712) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516153) (lf 8043699245025388494892) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 134148203626504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 9224119719063502241818) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 1080980466318344259) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 270344) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105561) (lf 111055640870924) (lf 2105561) (lf 2105561)) (node (lf 3195157) (lf 1107996566926999588) (lf 3195157) (lf 3195157))) (node (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 294945) (lf 5436448785) (lf 5436448785)) (node (lf 16175161519) (lf 137448483930126) (lf 16175161519) (lf 16175161519)) (node (lf 3522881) (lf 134156257230956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 8043618172535514284062) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 909805195020582920) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 1126034055449444372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029859659787) (lf 774711499381112872) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548449) (lf 8043618184630142189620) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1108013059601661960) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893577273406) (lf 1125984577425653786) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1324087979945549858) (lf 5829873768000938803216) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128657491869899) (lf 111061479538700) (lf 128657491869899) (lf 128657491869899)) (node (lf 1621361844068098088) (lf 1099008059235991564) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293467) (lf 137450094542886) (lf 3293467) (lf 3293467))) (node (node (lf 32439284441139) (lf 8043537106642709839900) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078758056002) (lf 1157554857747251238) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13577380161131920359472) (lf 9002920913168100835342) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3440973) (lf 1126015363751493682) (lf 3440973) (lf 3440973)))) (node (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 8855211866882985787432) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 909809593067159560) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243630651) (lf 10066739222) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 33537051025421) (lf 927836086473351212) (lf 33537051025421) (lf 33537051025421)) (node (lf 14228750536) (lf 9372062984415078187066) (lf 14228750536) (lf 14228750536)) (node (lf 8523604047) (lf 111055640625164) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 9224480007033692536858) (lf 3219847) (lf 3219847))) (node (node (lf 128104984289447) (lf 8855211853688846254096) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523106831) (lf 891801246435426318) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941739) (lf 9002686725987477143566) (lf 1941739) (lf 1941739)) (node (lf 3227941) (lf 9076897053841562697766) (lf 3227941) (lf 3227941))) (node (node (lf 134153036562613) (lf 7379535384781250838556) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400632852) (lf 16375881844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 10334978068) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539287) (lf 8707908146763358076998) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 22541666230281) (lf 3375457) (lf 9076897071433748742214) (lf 22541666230281)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 16778535034) (lf 16443416787) (lf 16443416787)) (node (lf 1675405039931916340) (lf 1098962979258581012) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132481045) (lf 756683906732064784) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107741) (lf 9298239969427482083368) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 891797393312530440) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204713140467) (lf 129752439291926) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 85837127663781805736230924) (lf 1116987273641484332) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468216364308684866) (lf 9372081006510169096264) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587355) (lf 10066509836) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 1044926379994693668) (lf 3293443) (lf 3293443))) (node (node (lf 127555698237606) (lf 9372026932528314974224) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322848423588720623686) (lf 1125988427059118094) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16846250187) (lf 84671925010446) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 14093533234) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3342697) (lf 9224480033421971603530) (lf 42333143965709)) (node (lf 855785096552431766) (lf 9372026939125384740892) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415315) (lf 1062958374515998790) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511255) (lf 15570108436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117658348617879) (lf 810731500307120152) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228243487) (lf 9371756731943835041836) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1125991174495322120) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084797) (lf 9224470997635414523926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 105014032031887) (lf 1116994970222878778) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 9372081028500401651824) (lf 14564270279) (lf 14564270279)) (node (lf 106390194915959185433296928) (lf 1098969576328445964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293453) (lf 134148203626532) (lf 3293453) (lf 3293453))) (node (node (lf 11142112670088899641358) (lf 6641602569237720039448) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439662223) (lf 1062938032812687382) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 9002758783581515202574) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 134153975529546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9961593105864873598986) (lf 3211639) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639145) (lf 6862999530218191224862) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1157560360539963508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 1126008766681628692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454294) (lf 837755297094647836) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 466993) (lf 8855419034664868462636) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1098987168514752520) (lf 6241869901) (lf 6241869901)) (node (lf 139104664395965) (lf 127553684439066) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 1117012562409111619) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 134151224066056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876611) (lf 1062958370958917644) (lf 876611) (lf 876611)) (node (lf 3211543) (lf 1126029657402867748) (lf 3211543) (lf 3211543))) (node (node (lf 7583703057) (lf 7526983236581629083676) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 17247387684) (lf 14027448521) (lf 14027448521)) (node (lf 17114685615) (lf 1098956382189010958) (lf 17114685615) (lf 17114685615)) (node (lf 3293511) (lf 137455463252086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 82208726765350394861289480) (lf 3375485) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 138001528610971) (lf 8043681222930297585694) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 84664140333064) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 8559982887014198624278) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10404369013426366930954) (lf 918826688061136936) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1450145) (lf 9150512902146787754038) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 747675606019325964) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 7748542322750639390746) (lf 2105473) (lf 2105473))) (node (node (lf 12215189671) (lf 6346391609265000529936) (lf 12215189671) (lf 12215189671)) (node (lf 100344827939109294114947084) (lf 134151224066060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 9529622542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473693) (lf 7453376409769309945894) (lf 3473693) (lf 3473693))) (node (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605092925651) (lf 13288874054) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175145169) (lf 9076842997451894620174) (lf 16175145169) (lf 16175145169)) (node (lf 3457359) (lf 1126034055449444402) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1188972293469110281) (lf 3490145) (lf 8707809069770579001418) (lf 1188972293469110281)) (node (lf 65425170161715) (lf 9371783744745506291740) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 111055640870945) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 3355738132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 900799095143686160) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 7600842279266732589100) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1098962979258581000) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067163867) (lf 909809593067388950) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120958896832669) (lf 1116988373153112110) (lf 120958896832669) (lf 120958896832669)) (node (lf 117661570236615) (lf 9372026965513663807564) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 10334978060) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 13288128548) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 6641530511643681980440) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 2105364) (lf 14027448523) (lf 14027448523)) (node (lf 68727060930637) (lf 747675606019506190) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 16509747250) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9887797121271134789642) (lf 3285391) (lf 9076861061328427384936) (lf 9887797121271134789642)) (node (lf 1107989974220062870) (lf 7895963155152276619294) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 1126008769299300422) (lf 135804250415255) (lf 135804250415255)) (node (lf 1684415537923154006) (lf 16778215444) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 918817891968114712) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 8855274919476792344620) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 14093533192) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 891797393312612378) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104918) (lf 1117002666804314179) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638077641) (lf 134151224172660) (lf 15638077641) (lf 15638077641)) (node (lf 2105567) (lf 13556596748) (lf 2105567) (lf 2105567)) (node (lf 3375377) (lf 1044943972181000228) (lf 3375377) (lf 3375377))) (node (node (lf 12819226791) (lf 9297933715856727310360) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 10805788698) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416012) (lf 108861181181966) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522875) (lf 129756465823826) (lf 3522875) (lf 3522875)))) (node (node (node (lf 113811198828687) (lf 3342711) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 6863008537417445982238) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 129749619933192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280234678) (lf 1098989367538040852) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 17044376608779) (lf 774706001822973982) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564861) (lf 9298276000423524368428) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1044946171204288520) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 137449289236506) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773132750418941878306) (lf 1135043453861691427) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 120410416455883) (lf 8657207308) (lf 120410416455883) (lf 120410416455883)) (node (lf 1982698) (lf 1044946171204288524) (lf 1982698) (lf 1982698)) (node (lf 3408153) (lf 108862791794726) (lf 3408153) (lf 3408153))) (node (node (lf 16174686383) (lf 8043492070646436053020) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 141303619682340) (lf 16174948557) (lf 16174948557)) (node (lf 139654084772014) (lf 7748524301755060109326) (lf 139654084772014) (lf 139654084772014)) (node (lf 3539273) (lf 1098987168514752562) (lf 3539273) (lf 3539273)))) (node (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1126004373065261210) (lf 8043744273325080887326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 3355607048) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 909809593067274262) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981886983952629915) (lf 1116985074618228776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 581699) (lf 8043708259921224646714) (lf 581699) (lf 581699)) (node (lf 6376087639) (lf 945833992576417804) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 9002956948562189631514) (lf 1056881) (lf 1056881))) (node (node (lf 31338833174565) (lf 8043492064049366286352) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738507) (lf 141304022384652) (lf 14832738507) (lf 14832738507)) (node (lf 131957033337000) (lf 675618011847245838) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408159) (lf 8560199068592405823526) (lf 3408159) (lf 3408159))) (node (node (lf 64324987412501) (lf 8043564128240474112028) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130461395) (lf 13557047370) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846332147) (lf 9224470993237368012814) (lf 16846332147) (lf 16846332147)) (node (lf 3293523) (lf 8707773038774536716358) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1812045835) (lf 3195235) (lf 8707908148962381332554) (lf 1812045835)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 134151224066098) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641074869) (lf 11140382740) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 1116971880478695440) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091037) (lf 7527082324569524437036) (lf 16980091037) (lf 16980091037)) (node (lf 104575551798932480008470554) (lf 294920) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372081034555501134010) (lf 8560199059796312801302) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915351) (lf 954862082686738484) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646665) (lf 9372081013107238862932) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 294924) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 15838576676) (lf 3547567) (lf 3547567))) (node (node (lf 15839133869) (lf 6198817661073102192664) (lf 15839133869) (lf 15839133869)) (node (lf 14027448463) (lf 115459526115348) (lf 14027448463) (lf 14027448463)) (node (lf 13429734148749316948012) (lf 1098956382188896270) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3359023) (lf 127556637229126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43432789811215) (lf 3457393) (lf 9224471044914414518380) (lf 43432789811215)) (node (lf 8120639543) (lf 6862963501421172195358) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 1157559258209747018) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672243) (lf 129749620244500) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 48932092846101) (lf 1080947480969371672) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325167) (lf 8043681230626878980140) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 16509747208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 1107970178647621658) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 1117004865827602499) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 17247076360) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 16375513100) (lf 2105565) (lf 2105565)) (node (lf 3490065) (lf 1044946171204288548) (lf 3490065) (lf 3490065))) (node (node (lf 3288719405) (lf 9372026936926361485336) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1157536165243994138) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399170220) (lf 129751902421006) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3440961) (lf 134155988795496) (lf 3440961) (lf 3440961)))) (node (node (node (lf 927837191354318991) (lf 3449251) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 7600896314765679738910) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 747675606019325960) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393785) (lf 1126027458379579412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029725442059) (lf 981871586225709086) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105535) (lf 9371783754641110941742) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1126010965704917000) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893577470046) (lf 1062934181702942746) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1368103) (lf 6346364587667236257808) (lf 1368103) (lf 1368103)) (node (lf 119860593524939) (lf 1318924) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 1062977062656868364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 129753513033766) (lf 3522841) (lf 3522841))) (node (node (lf 11879653521) (lf 9371657643955939688476) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 11141390374) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 7748542316153569624078) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 1062960569982206002) (lf 3342667) (lf 3342667)))) (node (node (node (lf 936845490254913678) (lf 3383707) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 135247849226248) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 8560036930209727168534) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 837764093187670060) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679561) (lf 9150566947541339553850) (lf 1679561) (lf 1679561)) (node (lf 6376054863) (lf 163852) (lf 6376054863) (lf 6376054863)) (node (lf 2105585) (lf 9003074042152501477402) (lf 2105585) (lf 2105585))) (node (node (lf 26940786647049) (lf 7527046280379342618640) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 10805690382) (lf 15906611405) (lf 15906611405)) (node (lf 7315742795) (lf 7453160223793056235534) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 9224416963235979001894) (lf 3522847) (lf 3522847))) (node (node (lf 64324987297813) (lf 8043591149838238384156) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 17248878696) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 909809593067159572) (lf 16846315731) (lf 16846315731)) (node (lf 3539285) (lf 8560235114981610897478) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 5033385995) (lf 3342691) (lf 9003074068540780544074) (lf 5033385995)) (node (lf 135802102669479) (lf 8855419025868775440412) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1157536168196784198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004367540) (lf 409620) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118208171548823) (lf 711652308504789016) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 8043591158634331406380) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 134148203511816) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372076526007534436538) (lf 9224281846451064619030) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550798358) (lf 918836583665786938) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101460473106039095304) (lf 9298276025712291807322) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761945) (lf 134148203511820) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 108856349179940) (lf 3293449) (lf 3293449))) (node (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 137449758998548) (lf 14966972619) (lf 14966972619)) (node (lf 132507057873101) (lf 747675606824828942) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195187) (lf 137452242026566) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863536651) (lf 3178869) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1126027460996972648) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672183) (lf 945864778902454292) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 711654507528044572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 9371864818334892130348) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 137447141163016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067180221) (lf 10335174682) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319071) (lf 1117009263874179139) (lf 1319071) (lf 1319071)) (node (lf 50033081278475) (lf 1318920) (lf 50033081278475) (lf 50033081278475)) (node (lf 1777825) (lf 129749620244492) (lf 1777825) (lf 1777825)) (node (lf 3277077) (lf 1126010965704917028) (lf 3277077) (lf 3277077))) (node (node (lf 3288703017) (lf 6420178592157042720796) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 1318948) (lf 7583965257) (lf 7583965257)) (node (lf 17114734799) (lf 891790796242960398) (lf 17114734799) (lf 17114734799)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624193450011) (lf 8855274911780210950174) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 945833992576417800) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 1126035154961088532) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 783718698635870248) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1126027458379579400) (lf 14832853149) (lf 14832853149)) (node (lf 14093889002893308837950) (lf 7453376403172240179226) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1324087980348203042) (lf 6641530507245635469328) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1679437) (lf 115459526115340) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 1126034055449444364) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326235) (lf 891803990382493734) (lf 3326235) (lf 3326235))) (node (node (lf 1378131176279400482) (lf 6641602571436743295004) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522263958689046594) (lf 1125991177113255974) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279994892218925104) (lf 9076707889463073259534) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457357) (lf 1062977062656868402) (lf 3457357) (lf 3457357)))) (node (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 7822230227550390878248) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 1125982378402168840) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 108861718052886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 954857684640227372) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 115454224007180) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 11140382756) (lf 3227907) (lf 3227907))) (node (node (lf 128105521160359) (lf 9150359758868735950864) (lf 128105521160359) (lf 128105521160359)) (node (lf 52232104534087) (lf 945844441963970574) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846266603) (lf 9076473702282449567758) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 9224471006431507546150) (lf 3260709) (lf 3260709))) (node (node (lf 16376070325) (lf 7527109337371195686940) (lf 16376070325) (lf 16376070325)) (node (lf 12544308438262711230484) (lf 16375619700) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727597867061) (lf 84665750994964) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359067) (lf 9003056051943247773766) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dde2f890468e2f1c5c3bb49658dee1bcc54285b715a225924f4d0a70bbd26de06c80d114ed261e19483109307160483f49658de20ba416f8b6503321c3e38789650056260a387c027005227a2373c6f70de214dc17582df0dce043c51346e78de21bdc2a082eb05d20b9416f82d70dce022c03c90bf130e26dc3878a85004e2cdc0588b5095c316dc5688b6495132edc1b08b548ec704e43b1486988ba04e4121807d0ec703043b181028e1f1bdc37882f705f62c1458a911922351b9e37986f10dee2c9c14384d70dea2c9437382e505be2a243878869220e162487e86b9106a2b82883cb59220e1bc437b82df05d20674566818f1785441e37886f715121c3c43486f3164e0a1c26b86f5164a1b9c87e86b9220e2b8288dc6f10dee150417482eb00f2261c29e82e501962cec00489b6a2331bdc378853d05d60b9403e80cb136d2a2637886f702721bd4592854105d60ba43a7885322322b8488d89b708ca090c05f8079130e001c54486e705d20b9416f8203031617ec2a8865ea2331bc437a86f7164a1d3c88c89b7223714f417582e50195446611e813908ca01ec05e51178276135c03d9108979f04ec5e751158dea1bcc20385f10c351ede16680bf0f6e1d4642b8750a2271edc166511182760304037910f8ea2215c39947a790ee1e9a886c85b0eab20443aa510b8dee1bc40d885ce8143028485a5109850e041a87ec5ff21f930a63b6880697a7149c39ac75110ae202a389c7130e691db643b876c979f03043b18106978f1e7c423c861108d2c4e13090649623051c0a58bc695bf30a461c841518812b4637b86f30de22b7c5688b26961f149c32f885510152b462c98ad095bf1bdc378858f0b2a2b3239cc7170e712a1617486f1150a1bcc58986f7161e0b7c0ce8abf0b222fea181c303209a152a40ac8150a952a1637a86f116221bdc58786f30b6e2b7c5e9856d150a15545fb4adf8de61bc437a8b1116262b7c5e786f70dea1bcc30e854d0b5d1d8e3b1886b0e9d20de3898836a20f0b9416f88358bf6080a3e6c8390f991c4641a87110f960c8a882c7cb10ae20d23c7c7170f1d440e37b86f50ad5440637a86f305ca0b7c60c50ff838e0f0c2ef50fd85021ae287dc86b10d143e62a082eb05d201e287bc5f10a9d43d638b8756983307e43114bcf8bfe2f3c5cd81eb183143ce42f8814a1e31bdc379857d0b5d1fb61f18703800a1fb44178702a1370494076471990be1c623c6c78d21360c22877c439062943b60fb8154a1d71bc42888544a1d3159433749e7a1d209f413c89e6a1d327841428a0c8543115c3768237054218ac873c2cd0cba21543db480f901e041a086c1410219439637484c50cfe438629390e10db5438e29390af21c321d440350d98282137c86c50df82820a2415682eca1bb435425c50db8bde153a86cc5050a8917ae37b83d30bd5435e37b85ea8f6b1ed416650d1878e43442a250d587de0fc42fb84bca1a70d3c1bc50c9a1920b32868c3270759433e2f98648a19b115c40750b98e2e204a83cc161044d1d1e83c874690ab1c4442a480f8a4e1d8c4358808820342e4080479190d61e423f9c86b0fe51c5638a880f0a4d1f8640887e0a1970b3485790c98f6621d643b8874a18f0d3c25c50c590c21d1a861c4750cd91d664248758a18315a43374bd383a20a340c94bd197a22f4c17650bf828642d429e82eca17b17cc2a741fb851a07ea061c143018542ee2bf854ea1731da416687150f75265e09f8143132d2f965f28be305d92f665eb8bd905d9421e8438746a16f15dc7144b8f971a2e3c17640c9828611dc06450b582860322095c13f055e04aa859c7d50fd542c6370864e8f5321dc3d446df8dd213f436f50af8dd21b7a856c6eb09ae0b3408387b5215721ac3b150a98dde1774853c2cd106e20e43dc47f990ee1fe23f2c8770fc920ae42f882aa14b1e1c0ad4817902e152a851c7890e9320bc3a450a185d20b7c0ce47c7900a1f1a84fd06b0f092c6e37b86f516351c36386878ca13b1e34185909b8e1a1f2284cc2f321111cae430872aa12f10e405650958292413a3d0c7c7100a1e2a382c7a10e0a424e3818004a1230444056508b85e6422a58dc5570ab22c6a847c583211b1bdc37885cca1171054844c30b07c61f0e3e1908790c21fa23eac8490fa91be637c8004a0e3052483847838e1a1e0a83fc6f70de641fa1f0c2f307c1415e002905702a91cee42f873aa10b005c07b80e68fdf20143f7481b8a960f8440d9083905e1fb2840c3290ad51e1e2a5878710c2205a83fc3710b5d41f617983e303c641ee3f788050f4541e6430879ea0ef052410990658a9641940f1507581ee0222839d0450f3d41c610981e2a0df206c2a5506d8f3a41ae42f8778a0d3419c832854aa0cf07b40f0472390be1c8a832c81b20c720bc3d046ff90921bfa830d04906991c061a587d50e02417e37f8004a09341243ea505da0961f4a82dc6f50de210dc324505985e2152a0afc15f0dfb1bf43c347098a962074383c7090e0e001282bc77910be1be282ac01f031e0d84829c0f7005d4146185904f8f861bf637e86fb8df60012826c817209721843e150498e0220642a5504788720fd2822c8610f0d307e17782f1183d410e0a48bd8a08305240af41df8296077a1eec2f307b940fe1df81c50aae177281ec1610305) (ReplayFast.packedGroup 6 0x452605880990e92424a8a3c707228b1e8c0ef5143824a01428a0c16902ca049c89fc2470455099e1328266a27b077c03f83dea27707bc0ef426784ce0bb289cc6870a9d44de2758297021d44d602e802ca2670e045ee513183ca187a897c3c903b2435a896c17902a144ae207837b062944a6247831106260dec207834d2166283a88cc7ef0f0143fe0d88164a1fb0fe40f783df20f6077a874c19f0bae1742872c05d20be1c9401650c183da077c856d06d02a941e640b8bb7908e18ca5b2c71510fd2ca63cc870a960f1fbc1ef4b0586c20d2257dc6d30c5d283e24783e293130e0418548778bb621ae41b88088eaf118c3ab480f8272203a080c139020121a614f90e490c30f0488c485f8276262242bc139141d212609c90ac9083117c57d483f89a221a241cc45f160920be3778bb6905b04ec5834829899a2ca2411c6eb16c9204637690fc900b1bd487447bf848e41e23d8c6f52181197e376865e8cbb1bb432e46598dda1962082c1390209040e09c8102820f04e408346db8dd21b6a36ec6e90db91b5e37486d68db31ba436c4067827a019a034c13d00d1196e376865a8d671bac3594151828e0542182c2ef06090c26177830882a7051c0a9414f828e053a037c13d00dd01ae09e806a8bb31bbc2ec45df8dde177a060c13b018102ee09d80ba817b04ec05e40b9827602e205fc13b017d1ad637586b48d731bac35c46b18dd61ac235bc6eb0d6d0d26178834886970bc41a5434785e20d1a1a2c2f106890d36178834c8bb71bbc2ed47af8f7e1eba3cac7bf0f291dae3df876a8eeb20443ba40058f6200123d2c7b10f491d7e3d8875e8e9b1ec43a647438f621d0a394c7b10e511c863d887208ebb20143ae474b900a1d2a3a0c8050e811c9e40287268e3f201438f457b907215ea3f3c8390fcd1f7e41c87de8f3320e43cc47fb90ae1fea3fac8570fe91f2e42b87ca900321ac40047db90d61f6a3d5c86b0f551ffe43b87fe904320bc420475b905e1d6a39fc82f0e7d2076424882c8e4b2124392481390c2208a38dc8610e35203642f883e9017217c410457b905215ea2a5c81d0a95149e40985269013203429348079016149a3ddc8090a4d1ee64038526859b1eec166470b8f720b32002c70b00090f7e17983de87c70bcc1f1411f826e047a090c137024101b609e806ca0cf052c83341e1829607820aec14902b905660a4815882b705240ad430b85de0c2a091c137024543ce2c390f2a17f0efc85f4c298a1e30a2861c6f5218541fe379907e9833051460c40c78286031a568c13d15a12c5e2658b16a1db1bbc87f50b9828e43b20fdc24d03f501e60a2807880e705140394071828a01c203ac14500e9042e0a0810a826704fc099412f827e04ba81fc6ef207d032e0a180ca818b050c06246d18de61b42337c6f50cdd19b637a866c8cd71bd433546698dea19a2333c6f50ccd04b609f812c826304fc09846e58de21b92367c6f30d9d1b3637986cc8d971bcc36546c98de61b2203bc14500ed1ef6166852721721ef23d9c7b30599449e16687bf0f7944960928052a2470ea418a5121824a03ca88fc5790aea3e92844c2ef082a422288dc2ef22351e5e43b8796a23b412c3bd511b82921e3283ec14b20f9422624690888e1f1bcc378870ea1e71bcc37884b50be61a52852d04b0f3d2c763018b1c860f413c1834779828e1de284ec41d0615011e00d8046a0cb194c319505989620d72828c6f30de212bc34a504d85de0c2c31987c5109720bc4254155828e0552431c82f10c5311e6028bf5082a2fa20f1c14b03c5311617783068ef305542a590f30ef13106177909d208130f60a590649627052c5894a878dee1bd43798a86982b04940564bdd85de41423c3c78702b92ee60928058964706342d84b03988e445461e481f903e152a543cb23150e15645814b6f97ba31041098c1485d719fc33d82ea95130cd4544849316dd2aae5558abd8cfe2af2544ca8917712b26556867715912dbe5b783611889206640c9058961705248524b09806e00e4521472d96162c242c88abc8dff152c8268306808f044c02380050dfe1cb2582c13900fa08fc060475781820c845828756a23300240e0802522214426306854ea20f0a4c08750bf8dde07142ab85de80ef0f5c0ed8076a0ff0a5c367505b879a136c2a245dd8dde1772614c143013e04ca60cc3d500e92ede0de85da97371bcc12886150cd5043e0a0810e96cb0a1c35b4b558be642ea59dc4690a160f1c2a24b378afa1752594c3b906d12c9e2938c2902452c5e09c827b01b2040a583c459011e02f2571c13d004e13540834a2982720a0c0128106937307b40fb8e309313090c23287358a4e1cd405e40c788da031a387c5f30d2d0bae38786f30de21bd459482eb0a8214f429b82e905ca0b7c08780790406032c514898915c626e403d8b9b167618040048b1705f22c1a3c6c78d02b92c9637b86f521012c562fa905a960b1efc3e74afb80fa13445e7473790221cda568c1c7078601aa542c2f92201289e2f68648941f135c8848a0f0d711c3e51286f10a8214dc17582e905be043c5138a8515a201e43874ae18872029a568c6f70de62b845424a278dea1bcc17282df05f63062512c2e905be064a507c8710ed320443b449d78bda153a4dbc9b7144a283c06f89d6936f26dc53280d315f5)) (q (ReplayFast.packedGroup 6 0x6d42a083790dce1bfc5fd81b50a8214dc1bc8bf10af21bdc379872d06c224cc4b289490b1e25124b2c2f1103524ce1fb910116d20fe45a8472d836a0ba416f81990e591bfe2bc82f1036a0ba417282df05ae30e45af801906c20d2c49990488dcf43c45f8410d821a055c3738bf70dee1bd417482e5030215b2086c5410a5e0ba417282df05ae1bfc1d6810d0b06442c5ec410d9816289c37b86f5145615ac2a0852f0dfe0eb40da86f30a7a0ba417282df05ae477c0d890f9032a04340288a85024a032c5c78c0117462fec5a186a3016226ba086c1b50a8214dc1bc867117e21bcc29782df05ae09bc25e810d12ca2aac5448ac8944f06d451346ff8dce2fdc17482e505be0b5c5ec86f70dea15ac18b8bf105e21bc42e9908d036215cc5f48b7b07021bfa3c6c149083a085c3c64a2b8dce2fda4d1ca2b1502023c4d14b1f8422077a415caf901a2288a3e9c34d0fa6011639580448e5b1bdc379872c8fa320ac3e84b1ba0d6054a58cd04906892c0642a880695ff41bc574d06303bd23b647691e695bf12c41ad4acb94b6293c048899a94cb19d45324ab38d5e1ef2373cc4117e20bac0da85410a6e0de4373836116b11b9e2a891dd036a0ba416f86e7032a2aca373c6f70de62bfc2c88b008607189c18142eb8dee1bc42a0852f15960bac60f86e70b06173c2e6819f075a442c5f881b50dea14f429782e505ae153c2fb85f31632111456f822916de2ba258cc577208614f429782e905ca0b7c16b85f70be6205c2229045188e2f946028bd9163646aa175c2eb18162c362c1908d0752310417482e505be0b5c5f88be516f60bc42bb814b0a9600748b54b03842a41e2565c5530ab215440da86f705d20b9416f818b032a289c53e4a878c4a1b6a513cbfb1786063c5ac46e785d6302a142c2850f790f7642888750db50bae18b82eb0dce31042ba8a870cea1a8c5658b0d2142461c6008b1f0dee2514837908307ee4454513840f07ba2fd2513c6e70dee1bd43788b190c4e289c1f08b02a30f19c429b852f096e440e88a8c00a14306d42a0853722d92c360da86f70dea150429b837916192b2e6208a8705d606d437b86f50b2a440c8508acaa20715441758a87188216542ac81b50dee42848f88a7c95fb047c38b8526950f0bac18b8a870aa247c2545c40f07c50bae54581b517f6154c35182eb0cea300433882df05ae09ac33885370a5e2bf488a84b685d719c429b852f05be0b5c600911504d612dc1754a8b8aa247c454550f1891a2fd2620c1b517f528968c385989307084c62041b593062fc488181b506f60ea45bd801d144a302c2bc90f106be2c4440c518182e6056a545c3170dea1bcc54385570aa62a2a0dad1810369440e5f49103036a2fdc903c31b1685440e0da8317220548160fb8152a3f717d42a751dd8a8214f4199509f8afa275a83dd07b03c106d60da8a258afe1bdc3798a24986f427c0ad4c338e1a209a0dac1b518151c061788700964315f42a74b1f85e60bc46199115186d2bf637a86f3163e19dc57b42eb8dea1bc459082eb15f906d64c18bf10af20bc48ee86f70de215f42e6837b036a06c45bd801d1622260c5f885790dee1bcc40c835f0b5d06d61bd82e905ae06d482183a90a9647ec5f45203988a2fa2900c35f05f947fe8f085daa1e71f0c185470f85be0b5c38790f304d118be329862ea0a317dc82851fd8dee1bc41cd85cca3f71f1c62251f980361c1a8fbd0fb0f7547d60a5854aa3e712341f151bd85e646f28f8c2e905ca062a512ca250b6147be17b8312a3db084461e5135802a44d2872c01521c941ee83d83e0a3d705448f4c77b208a05728f3c81723cb204c2b046fd8dfa057237fcbc3028e1bfa8f1c7210f91478641b887ca3bf0ba417282df05ae2f628eec6f70de215f42e751db8afa17328ecc58106b1475e125866ca3ab073403a51d3827a202440387130ea201b416380c0a3a3136425e51cf865a0c4c235856aa39b0ad409851cb84a6032a53dc5f709660fca4bbc36112ee26a40038a7aa39301648e3c053238b073403c51c38fde0f8a8e0c4150615429685281dea37f0c5c18951bd88324522394c7290fad46ee23680caa37343ec3da51b7840a059a8dac21302b946ce10b815ca36312cc8c151af85b60b840fe4b61842a078a5afcb6116be0bb28d6c6530ac146ae1098158a353084c0ef51a78ca618128d2c3cf21ad468e4258788a3431054184519f87920c42864d0c90db946762078314a337103c1855199881e18d28cbc3c505f946561c9869aa3271a7c34a828b0da14646125866a845f0e4c1958310845b08bc168822ca31f18ac2b0518d82ea05728c5c21521811f363e68808a313127c2538544a30f20ac40a5185880e0fc28c1c5f707e9460618b8310a2ff05fc10e816690330d243ea8818a2fb0c5c17e517b8b06436a8bcc1ab22ef05f40b2517587f20f7a8b9c21522ad45c612187bc8d370c9418846998d36153434c516f82e205428b6c37905f945ae1788706a2d3085c8205167a18a026a8b2c7750599417682e834ca2c7215443d51618fce20228afc329062545762b7856b04aa456e235866aa2b311ec1f147ab8f561ed28abc1ed03bd4556319855902b9454e319862f0dd20a948a8cb650db9453e18d8308a29b08140b58166a297194c3034b07960e152a3e1c7c307bd) (ReplayFast.packedGroup 6 0x449c440885d215e189492e8af521ae15441818af70ac62bac1e084630f790c0e0a08a070a720b7433886cf15f2135c339813f14ba14040a189b5028a261449186e917f604d4313846515e61c5432f83c1076e1a8c575830315de0c34613525d826a449c41e8143136a05144c2853f05c60f0c88787bd0aa211943368af6a4b704fc52e85010556050c4da8145130a1ba429f82e3026a08fc11a824304762a0c5728af715ba496457a83c324b619b491e86250c822bc48578af308a62d9292dc5510ad21774575883b08c61c5292cc54305ce495e2b290d6a4ab01b4389870aa2cb023411a91650245494e09f81410cfe19dc5865251827e050433a8ad795ae298a927c41522e9493691b87c918891c0e38183e0a4971d640725249849e491e23980caa48b11742fe865aa48745ec37252418146143c097523f88aa13dc293523d84a2185c337523b83a601e2205c01b00091026204840b04e148e61b8835aa46f05240025235844a4182919c313078e0c52918c295039307240c9522f8be615fc34f522d86b60f141ae522b8afe17bc35d869ca45330a4236809f05a242d2913c4db06f14896409877aa447424c39f9063011203640f0434d8fae0d32910c5150dc9487e82c84b10a9a0fd290ec61b04a218828c9c58723252f661e285f705da17dc8c18bd907e5486e21b8314a43310a41f752178b0a0d72909c73f0efd479e588850506b5206e179881a96a72d4c58c5099865215ba5a9d21316a60dec8f3847b213204fc0a18b73014d48560c78150a133426420b8ba096e7103c84c4b53a422482c5f34b4b9696005400d8b5296972d2c00b8b72a427051409f805324232d5c00a8b76a41f0c5c906c16b0ae1482e0a2813f24130e7402951e7a3ce2fcc2589207975e480e00b8b56a3fb2fb400e8b76a3cf04fc0a082dd05aa479c5f991f192922fd2570c13f02862b828f3cbed003e2eba30ec6610c392c665ab801917d9000600080030af22c62512c6a31449477e3a89112a3bb14041558120a3b30a1c35a51cb90aa1cca8d5c08d17411c1638281e29667001c599428d8a9a0a3414885b4833712441f14197832e0b6c0cd510f838e0f0c2ee444f8486119405f910f00d9112e227852b089546262348444a07b00d415381228397091c0e5903ca30f090c32d412b82560abc09884350a120fd28b5c49107c144be2378467062544561ce8358a2170c542e885d30b062c522f5c5eb233e435a881c587217944062c283a306b143e62358666844308840b450f18572145409850e189ba1b3a86fc3cb00f1436634c869f0bde1b42868c51105670acc37250b38b9a17540e7c1cf21ad428618883151867140c619508f8d461822846d1f70d6941e6274810e8ebf1d7c3eb5061836205a20b1c16b02c5416e0a3814b1e19414612980a4a09302c400950438ca62fc42b04c47891a307a620c477239530e62579182986711a41744c1f869a42cc1f14c0ba3ae18ec2a74c0586de0c9c1384c018562028c287813297f7052c5f14bf7882e42625fac26b01d51e36177878c97e31f1c41245498a92151c37d4be98a1e04b25f2c09b06161d343e44bd988ce2f0e28582709747173c2ea912f02c92dee825871b208a0c24009815d081e02bc10280a896df15e4249834c96d30bc48304b598292084437e4b51a32218ec85d4b4388d619b259dc46707ca1122592c43b0bea0fc23d8c2550f612c763c88190813b027485a423d847a17fc32d4b158a1a0acc32386e496230dc48ec4a81852a16b43674a7f88f2095c06549d983b601e24d0c1750ac230cc0ae47c588d211dc054470f8d9e160c37bd0db0da11bd623c866e8de7268453f807d13b11bc630782910a9e160c3674545866215c229ec4af06b514be2f085d085db136c27083f285d717842d9417f82fe087c0b3410d821a4622133c10d04cd0ba6086905a85cb043459d42df821a436216bc10d21bd09ce08690d084e304342a24201821a0bb20ffc271059e09ca0dac20105b207fa086c10d05d62fa2086c10d036a161c387847b05be0b5c37986f10d320d741bd8259150217bc60082e505d22f948288bf50dee301429e852f05fe105422286f50f8a0c2a37ac6f50de6418c84181e107be180458e470f836a04342c3905117ea1bdc1758c4717d2423c1bd90988def04340da85870e1d06d60da8bfb16221bdc540854d021a47f41778be88def302c2ba86f70dea2c542b58317102e412c0868a810a9a42341bd91fd24052c560868a810a9a42341bd91fd181631042ba8bf717862fa40a382ef102e412c9038c44961b20ac53a4ad781a6283256ac0150e0d2b2656a8ad70cea2b4a555c60907c21fbc4214a89a2320f82540ca810a9d2a161a8854e9503161408642eb821a16148fe410d85d62c340864a3f8a020aac8704a2b85561b72513c31305f20fc24d7c205081e43f24b2c8750db9253e5098a6901a22bb24a4c4b301d925164de8a3f01b228da175c2eb181524ce082878795a21c4c3b3472d9026211c2b0914d0c650bae0868b2505d51bfe12184650cba1774373c83710b114de0a4878685d706d45fd82eb220614da2a0c17502b50bae0868537162a2fdc1758bf10af20bc437a86f30d463014329894f102e41bc40988210ac2469c0da86f50de60ba416f81951786053456745378a6e19c429784b717e2))) (q (q (ReplayFast.packedGroup 6 0x25bc09a8a2104f6444c3a882cd0e6e2e9c5338ba914e2449c3fb887305ba14e48d586d10bf6186453684d123bd035609a830301a2288413d91130ea2267c03d80d50181477e03e83fea3570c0c068821b027e050416e82e7160229d44118591187f06544a24ba98a860b9c2b390d6974f00241e08b4981822bce07b806e944304fc37786ed14e2496453940d5827e0c0c06882dd0a720354375870f14e90356181813f01a2235c5fd899f028a25bc06a80050fe20024533807b04f604d40a0912722260b343fb87510ed202f4571894f1442288e17a8a6c94432b8c5fd8145027e150c29c84d11452041c872837916e248241fd8b93082e0f8a3fec0070386477c060430382820c0c3558a228e870b7417381948d5b0c3419946ab8a720b74387465b8a620b5434489d724850c0e09f8141139e0a740a28963133e1a8413e83031442090c23286ab0d32196c2a886ad0376071c4f785c1143d1ab623282430dd60504171813505ba449c42e865f0bf617fc0fe89f68cb7090c3758141028a258c09a854305ce435c50f81c70786449c16687370eaa42a4439814105ce150c86b8a1f043604fc2a98a110cb61acc35b85fd09a6285c17a894e8cb70504173854321ae287c2a98a1110e605144b183c308ca090c37588cb027e273c10d8bfb026a163c2c5894f0cb61ad429385fd0bfe046c08b881f15a202f43a190748cb70504267865a8d571bac0a0814512c604fc4e7821b0a6204d42a182e705aa310c35586e5136e1404356855121ae287c0e390c88d5b04fc0a089cf0a021bac0a28963026a1ff450f81c70786449c3de885d0d5a197a3fec13f0282273c28086eb028a258c09a86dd10f621fc4408855224e197c0dd86ad13de1c542e183b714291aae3758141028a258c10d813f026a189435585510cba214442e8875224e06ec0e389ef143e170436c89b68d57189410d8c430dd605040a28963027e04d42a182e721ae30fc50f81c70aa6163c8938a11129e2174922865b85ea285a181c27d0dd61a8409f8141139e0a740a28963133e086c29f82e3026a150c17383030d3226dc32d90d70cda19bc50f86250bf6071c36c8879110243ec89386b50476133c4fb86a78c2e285a32dc21b028205144b18b490012001c508856913b910860038b4886071a8429f853105c60b5418186e50cd6160c2f7869c860704fc0a089cf133e050c31f863d13f602ac8d5421b8a6204fc0a082d5028619c418186e5043618fc31e80ab0842196c4cf86a701a228644fd809317411a9e09f81430156294453780911741196e09f8143015614e416e86710d9e051409a81410a860b9c52e898515f2281c4da8af315ca1bac26b82870126116427d823505462e9c3518ba90cc2435c57a81c707861ef2210c6710a620b5437286250a720b74367813f026a050c23f8491091609741608ad70dd6196c06986731596296c22c88070ff6108232dc6eb027e050c0558145026a05044e1896113f228140468235054611642108ba70ffa1fe435590f50f661ee403280be84bb04fc0a0865a84370c0c29c82dd0ce21b3c09f81410436097432dc0df01b219ec4ea425d8ce214c416a86e50c4a05140a0925b04ba196c33980d312c20f0c1db8a090b7e280232dc2c108ca090c29c82dd0ce21b3c56b86eb091611fc0a281350282150c1738ac90e2a154442d90d70cb61a9c3de899101a625840e38a089323051409f8969038e297a12ec53905ba19c43678ad7058214c416a86e50c4a264412e525b827e050453080d314152b5e09f814115ad26460a281410ce6034c153896113da0f0c2e08a088ce7051409f896907860edc52f85bf14ad0b0609f814102862644069899a84bb0afc15e82c1091611fc09f81350282150c173846515921c542a8885b1076435c32d86a30bb6297c0698a08843719c429882d506061b94312853905ba1b3c0a2813f026a150c17381430436435c613825d14ba261457c89b515ee2bd43758287048611940e383c30ce61ce487a912702320454354cad101ee02f212ec145027e04d412e825f133e03445398a7512de1aa45384c27828a04d40a08143140e288c5108963132a287c12e825f0d531bac1218465038e0f0c893867390ba20f432d86a30bb5086e338853105aa0c0c37286250a720b74367813f02821544339826104ba097c354821b13d728840688a728437267c3128145026a0504376824308ca1974428885910ba1e9c41b9127184e2b2492d80d109fe13ec08b8963142a286410d81bb0b96191c4f5525b828a04fc4b7910f037629c42e08a42984f051409f8c2701a225bc88783b714e216fc5354c27828a05044b1910f076e287c2df8a148d5314e416e86710d9e04fc0a08b0114461aa45fc4b0181a2135c53a499f827e05040a1899f01a22652564c6ed04861194580865c8ce7051409f81350282050c52e898515f2281c4da8af70dd6135c12184650cba216442d8837221e2bd42df8aef09fe0edc38a43038a720b7433886cf028a04fc09a81410a860b9c0a189b70dd2494c9288a5d130a2be450389b50a02135c18181c7038606ec57a8a831592435c2b285670b862bdc5758aef08ca00241e080371012474c38980f700d10c0e0a08a070a720b7433886cf15f2135c143813f14ba14041558143136a05144c286e9026a150c173925b059a) (ReplayFast.packedGroup 6 0x25a42a182e707860f0452f8a530cb7158c86b430381aa04fc0a0811d1386132c0a28969058204d42a182e70e2a1eec29388710fe61ce487a830314be435c92c8563145a294c0e1823f174d0c0e06a813f028204744e184cb0582086c16e8539060617ec3688ad70caf208c2c8874312890c0e09f814113860b7429c91d914c61b4430982a3a3be29620acc4c7098a27fc17a8a02823b05140a080d501a625841518a090786071c09f8159136e1ba408e84f50582086c29f82e3026a0b7429c86dd10fa21fc41b85dd0aa210843678ad709921c54232925b060619ba210c2dd0a72160c86c43038bf621e487d887f026a050426486b50e2a0a0422f89f10c2e280a151c13f028205644db86e9023a051406a80d312c213d4160821b0a860b9c86b85510d561b7456b869910f621fc44084c918862154151925b24b210844ed42a3828a05044b081350486119432f87150d5e0edc8938a010376170c4f64159823a05140a080d501a6258427a821b0a7e0b8c09f813502b228242e085bf0b721aac4f68a0100ae0a8c56b81bb006a0edc5c08b870dd61b848bd8b850cd62e0c92d86550cae2aca0acc11d0282035406982c1043614fc29882e3027e0b540a181590606496c8d58b2d13f202ac0468bab0dc22bca181c1450282034c4b089ed006a0f0c0e386ef118e037427a82c117f604d423283030e2a1ee43cd883b0eda069c2ee903d0aaa023437e430382820b7429c84c9141a0c0c3674159823a056406a43038d120a8a0acc1450282034c4b083c30dde13d416081350b8e172c50080370546056492d91ab165a27e4502808d08b22c9a0acc46502b10a8e0a082dd0a7213242628a0d1406058688486d082b305140a089610786071c377853f026a150c38a87b910761f942ee838b0aa2154c17f833313f904760a2814101aa034c4b088c701ba0b0410d8bfb027e0afc1558119022a0a9c15189b713da27e42e091ab1412496c1e1844f000e1c1c4ed878b02c205645ef86e12411035609f814101aa297408e8af506060aac15389b70b822b4a181c14101aa281c09f8a5d023a2bd4355882b050e135c0a189b506062bdc23282430dee05144c2821b026a196c4db85010dba21fc4408715224e0edc0dd8a2b95de170c569465b828a261409f8a5d026a17042df8ad315de06ec27f83b70f7906762808a2a823b050c06a89b506062bdc23282430dee05045038145130a04fc52e813505ba14e417386a910561b3c368811d01f60a0c0ce411d827e29740a082ab0cb626da07dc11d0786071c3de82cd01f603fc39b875515a2044c05e411d838e0472354c1c708ca090c1438a3f023b047408d8117059a1cdc3aa86a8947f0a1c26b83c3038e119412187bd0a4e046408a873915a203dc42f43038dee03540a189b50282281c0a28985027e297410d853f05c604d416e853924ba0c0c11f823504762a0c5728add24b246ac57a89b70786140453986d10cd61ec4415862515d6135c2318a3e94e7050c4da8141140e04fc52e81350bf6185c30a8af11056134422f908c8def035409f8a5d0436050416e85390dd21bac59889b710561a2437b430381aa497c92e8303028626d40a08a07028a261409f8a5d043614fc171813505ba14e417382cd0f6a1d5492190fb15d64954541800710722bc453986d10cde20ac2b184d710462bd42c8819d833a2ab292ac0d524be49741818145130a086c92c925507862bd292fc13f14ba050415582a3136e46ac572525d82820354503813f14ba0b7429c827f050e2b7492e882aa4ab050c4da8141140e05144c2813f14ba14fc09a82cd0f6a1d5487d924315d61ec45398af109a2117c03e87bd022e02f2921c7550e6e118c5d34a738bf6184c41584d70d690c0e0a289850386071c541925915e9035610d8145027e04d40a0899f0606034413d896f01aa1464291851f08be1164231846514da29bc5338a7314422cb44db8619187e449c0e181c714622ea45384c3f8a7e04fc11f823b1462293430b87b08c3314fc171813f110221cc36d86250cd617ec3098618965b14fc29882e305aa18f4579d2430cd5288609f814105320a7c5288835a35626da06ac13f060603440a2896f04f6267c10d82e3026a050416e80d51462001c0e1823f144226dc5968a710dde0f0c579829914a246ac5398555187e4444037807b0e66293442a88350cbd30fe09f814105ba0b9c0128c3e95e708fc0e18007059a1ff439b8af2965b051409f896f026a16fc2e08a6b00ae290c1db8b0905362cb492a4a21933e08fc0a2813f01a225bc0e1800704f604d4374829f0ffa449c16680f711021cdc037851b0db9035609f830301a205144b7899f043604d40a082dd0a72288406a82bd046a090c11d8a5114e6293492c8a71078646ac4db91910c4a190453784f90db621fc38a8b0124bb18543685191827e03440a2896f04f614fc1718b9b0cda46445808a750aa217ec35a886f248b20dc88751ab8a7e14c416a863f2486464206ac30301a204fc10d814101aa0a6c14c829f148629444db81612356482617182d5045146ae3708c068b7b196c36840d5860603445108145027e25bc10d813502820b7429c80d50376071c5218a710b7a2ea42e185c114ce29ac4db90d9078213f436786dd16022d9230cc6b514e9035618180d1027e0354526899f028a)) (q (ReplayFast.packedGroup 6 0x153c3078bcc94e31ae41de91f693d3071c1e189e894cb05040a28963140e047406a81c1038e27942d48a1e94c7050c0a089950c1a183c50b89f700fe2e42527c5a724a121ae1e1886b21d91fde1de80270f761f6c1b343fd827e050408e80d5245628fc35880d313d626dc27986e9028a25a426582c10bf604d4309861514b2291c22f807d04760ff2358c11d147e0b0406a922b0bf616240a2813f026a05044b089c313d613d44db86e90d62184c30a8a0313e2131422f823b00fe0ff65cf849107fa1fdc3f98b4d21ea1eec03180c08d6304fc0a089c3055613d456b92510992293c3584a3f81aa48ac2fd811d0b1204fc0a080d901be27ac4db867f09e60a7c51f89d504fa1acc527c96510cd28fe09f81430282262c309861513962704512c07f173d287e09f8141143e03445384a0da13e27e2502c007047e01bc07e912693f314fc171866d0bc203524f5c53105aa427c3724743823a1d0c57b4877823a04fc0a08b0c90930a7c36d482b8a7e0b8c16e853900fa01ec0fe840d15b51ff6839815c8f3703444fb4743827e05044f5472d823a04fc0a08ae5149e034c4fc470f8ca61cb237ec57f22711bde2e586988de315fc2f0854f0dae1a1c2d746d78afa17842e746b58bea10dc1fa46af8746485a355c1c70bb51a260e383c310ed196e23291708b7b0024554458b847e1ff2210c6610ad50a06330856c80030004380423d8aea289210dc24308ca439a0b0c1610cf619dc53b416194ca297208ec13f028203bc5d740d5827e05040778baf0a7e0b8c0a2813f026a050416e85390286086c06a811d01be03644c5895d0502274437781c70786058411e89b708420a7c36786dd13aa21e443e8875099209f487d88370f721ad42ee84650bf6154433789d2847b05840a080d5023a037c0a2813f01b2257414089d107861bbc09a82dd0a720c0c11e910f10761c5426484c513aa272c36786d10d12442211ec0d5023a037c06c830302c205040a2813f12ba0a044e883c30dde038410d853f05c604d416e85390aa2162c31286e10d9e310c4ea84c904fa16443dd8807128a43ec42a86b50bf619bc4e98555047a26ec0fd89c08b170c0c29882d50dca160c0a08145027e25741e186ef117e2fec09a82dd0a721c1c86d86d113aa132413e854b0f76162c87d86b6860b0bd44e24303828204fc0a1898b08b211944e68b2d13a50a96344854e82c3050406a811d01b2037c09f82dd0a72058413e827713aa270437886d082c3047406a80df01b204fc0a084f3136e13c44e485cb137e0a6c2e28143131613bc4e68b2d13a6090c0a2895d050227441e181c7117e038410d81352152154c4e2830d02c22c546178169060a42545ef428181aa047406c80df027e050414084f309e226dc2df89c88503035408e80df01b20a94140813f0282150c17390d70d56275413e84c90dd615440a2895d0286262c10d81350e2a201c43887cb0d6a0c0c4e2800906450c0e2fd813f02821aac4ea82e305ba196c4e985ff04062702152c13f028605044c5846308ca271432d89d28503047409f80d501be03640a086ab13aa09f4375814512ba050c4c5821b026a146c1db83c1139227142df85c30cb626dc4df89d3053e06ec12190c8823b035410d8145027e04d40a082dd0a720b0408e89c312d20a94140925b04860c0c28d83c3076e297c52b85bf0b861c3c4db8a4115ae0aa40dd828721910c0e06a82c10502496c2328243054a04fc0a0811d1386132c0a28969043604d418189b709e61c54293887f0e7243d42de86dd057e2e9c3218a53000e2ea451645bd81aa0b04140925b08ca04d409f8141023a270c26582a5060626dc2798715107621c443f814512d2086c16e853914be443c21086dd0dae1b3c15d86530d6a2b5a181c2a501aa0b04140925b08ca04fc0a0811d1386132c09a85bd0a4e43d439c871510b6090c0a289690a860b9c3578a570606435c2e085510d56290432f8ad7037600e42fe8ba700d6296437b8a52860704fc08e86af14ae0a9406a82c10502496c23281411386132c09a85bd0a4e43d439c87b90fca1c5441d824301ae05144b488d317f614fc2a18a5f13220c0c2ed8ba714a60ccc17f83870aee1c22357c2a501aa0b04140925b08ca04fc0a0811d1386132c09a85bd0a4e43d439c87151076090c06b814512d2234c5fd853f05c6150c17385bf0b96297c4c883030bba176c5d3855514a628b419981890e0e0e6c0b487a3040a078c2a585771821190e87a8739169116f606a828124b604fc08e853105aa13bc24484f114b6295c2df8a5f0b7a171432b81610dca190c2a741618dc2058232bc13f061a0e6c52985531869058629f853105ba14e422285f70d3a05841f945bd823a04fc06a84f114ae16fc181c551023a04fc52f80d50282270c265814512d2086c355910f15ae20cc87d865685030a9409f811d01aa05043578281060613bc2798a5b165a26da152c13f023a086c0a082dd0a721ba43758b31136e16f45314281827e04740a089c301aa0b0429f82e308be11642318a5914b6294c59689b70cb6264437b86fd0cda19bc91e86410c26291c5278ad7050201ec11d82a510911bf632d8991027e297c357814512d215442b48a2d000e01bc39b883b0bb91bde09f814512d205044e1802705ea295232dc54305ce196a357c13f028a) (ReplayFast.packedGroup 6 0x4d42928521077a0f0c1db894f143e28542d5859f0b4e21dc4f380670d6e21cc893823f046a090c4ee89fb0e8615946054067823a04fc0a086770b7e26da023c11d01aa16245fd8145027e033c4cf80d112de235c07f811501f60af412f829b14421d0c232806b10ee2c04411886d10de21cc3a88713029e030432180bf01ee0edc0238066829f047406780d1027e05144b7899f01fe045407d82bd01aa162412f806b160221dc41188712486299c43788370536290c14c8a51000e28c40e585510ace43b450f406b823a033c4cf80d101fe045407d8a210e86119409f8141053e26dc14d8a43053229440a2896f04f603542c48135029e287c1e181fb128a16b4534802709aa116441d87370fc21c5403583670706172c5354459828a04fc4b783c30d5507ee1e1802503221e4c3c88737106601bc2ef80070aa2072c518414f827e05144b785a714d2009c5ab4115828a04fc08e80cf01a225bc06a86ef0dd6287c53a85a714d2009c59540ff828a04fc08e80cf01a225bc0dd81c71486287c2e08145027e047406780d112de071c50f80d5028207044a285a910ee1a640b08c0681f704fc08e80cf01a209ec4cf813502820b7429c80fb0a32147c22c845f08ca118c5378a6d0e86299c5968c3f136e449c30c867124a6184c36640fb827e047406780d1133e03542c4814101f608d4121823b14a21d0c52691ab136e03f443b8b0124a6208c438886710ea03fc27c8a6f0c8227e48c88a1e81ff051409f811d019e03444b781350e2a0f0c36d8a1f0c4a27e207ec0d50a7e0b7429c8b9b0c2a48bc36640fb828a04fc08e80cf01a225bc13d899f026a050438591270f6a0b343ef883710e6490c53380fb01fa03fc3de84d509a2288c4a740ff823a033c068813f028a25bc13d80d50b12145c2ed8a1f01fe21dc35b81610b7e17045848a6a81ff051409f811d019e03444b780d50b1205042d485a7128a29a4012836881fb04d4067827b0f6a03ec38588370e26051409f811d01a225bc06a8589028201ac0128027128a253c2d586ab143d03ee0a2813f023a033c068896f04f603542c48141077a0f0c4a78a1f0b5625140128b1c819f047406a82e3028a04fc09a814105aa050c52e89b5130a033c0a781fb0e861bb423280fd245627ac4db82ab0a0203ec57a857d01fe2bbc2e18ad313ae06ec01a870b22ca1e6439681a702ae08a207fc135023a04fc52e8145130a050c4da81fb0e861bb4232814f019e050406a80fd245627ac4db82ab01f62bd428081150b120edc01b80ff03822ab42d4887709ae1c5443886b881ff1c2c3de871301fe01aa07ec143136a07ec3a184650dda053c0678145130a04fc52e811d01aa04d40a082dd0a7203f457a86a901f62be415586cd04ff1bf44db40fd822a05144c280fd04fe2ab40128b6681fb050c4da81fb0e8611943768115019e05144c2813f14ba047406a8589026a05040e081bb155a2b4c07e85ab0b8221dc57689b709ae1ae41de850123ed07ee0a78115019e05144c28143136a047406a85890a7e0b8c09a925f03f62cbc337855113d22bd44028a83000e2d1a0fdc11d24be053c08a80cf028a26140a189b5027e297406a8589026a050491589eb136e1ba40fd8af5038e03ec893851f08be21cc57886b90c262be20fdca0d01a9053e08a80cf028a26140a189b5027e297408e80d50b1204d40a082c9046a090c11d872d0e862b748d589b70a02053c30a861710ee2bc426b845f00fa1ae442b8871004a009c38a8aad129e0f0c2d58af4829f050c4da82430e8608d4396823f15060b1c06a853f05c60b7429c880516a22bd4366814f10ed04560a189b501aa14fc16e85390bf607ec57c86cd022a08d4121872d16a21d0a08ac0d505ba14e42fd81fb15f21b342bf8143136a14fc08a807d15e21034161c5f70a9d04560a2898505862ab40e080cf028626d408e8135022a148c28f846514521d0c3b4925f059904560a2898505862ab40a189b5023a04fc0a0886115d6045426a84d1129e0bd45784115828a26140a189b505862ab44308aeb004a07042fd80cf027e297408e853f026a28a45e787650ed2001c3a88a83017a1ec408a87430dda0b320fdc5fb028a26141618aad0382053c57a8025028626d429f82e303f61d0c4028b33150507ee2fd82e305ba07ea161c5fb028a261429f82e305ba03f443b827f0386071c5418af5100a1d0c0fdc5ff03f509fe07e8877028a261409f8a5d01aa053c57a85ab15da0ef4013827f0e2601ac01a8037145509fe0a2898501aa03f443b814f15ea16ac5768027028626d417182dd0ece445c0fdc20315b9053e26b86eb019e05144c28143136a04fc52e811d01aa162429f82e3026a050435483c30e8619bc92f855121da20ec41e88370e6e449c502823515061cb43d891ab15d626dc2318501101103f60678145130a050c4da80d50b5216b457a8aed004e135407e8767020e053c03d8adc829f0b8c16e81fc81fb05144c283c3038e03542c480f9906e176a067c11d027e29740678145130a050c4da80d505860b1414180fd04fe03e41438aad15ba2be42d48af50c1e001c0a78a830bf607ea307c145130a0f0c0a189b501aa162429f806f22221cdc22f846510762bc43a185df0aa248f20a7caad01aa168c56e8145130a050c4da892317f6001c3838781029e)))) (q (q (q (ReplayFast.packedGroup 6 0x29542d685a50a9e2b5c31b863b0c7217cc0b08acb01562eaa035c13f028a25a4171853f0cde019c2a881431336001c0e187330e6e1f2c41d85df14be158c0358a5280cf0f0c1e08a5f0ac6294a017c047023a03542c4853f05c605140a080ff0d6219bc033802f0582258405c811507860f04504856313f904560a2814112c2276c00381c3022a01b205cc145028225844ed8007038608fc09f89c305c614fc33785510b1204d416e81130232178450486ef21da27a441d883d0eaa1e3c05c817b03e6048e10189f08237110c1894115828a05044b089db000e070c171853f0cde154439987370f9620ec2ef8a090ac627f4035c463064500be171853f008e1ac4337855100d6189408e80d5027e050406f8115137600bc2f089d0805f04fc0a18141023a011c06f898b028a257400381c3047e22fc07080d50b122fec09a86ef078643b4418883b107a21d439b878f00de05ec849905f0e7e1c940178303136e045e33f8848805f1d5411f87150182131c2629075029a00ba033c11d008e03fc171853f0d6219bc2a880d50b12019c3d8811b028a050416089611412045c4fe411b85c614fc02386b10cde154408e80d50b12051409f81410286037c4ae898b13a2271408bc3c321da118c0048710822b011c08e813f028213cc27789b7165a273207fc13f0282496c06f89d280d7011c29f82e30d6219aa033c0470a7e0b8c0a0806714161ac44024067808e047429f82e3027e050406f89d3147e2012023c11d01aa14fc17181450282011c503896300d6070c0e389dd143e019c3a188050aca033e84f866c80cf011c035811d0282281c0a28963038e287c06781c313ba06ec4f782c7027e273c0a1899505aa119403380bf011602343df89fa80cf011c0358a6510ee05040a289630382279406a811d140e071c50f85ab1426134c1de82c5059604fc4e78589026a1d3c3a890fb100e1adc27f8067142903f6089811b17a602fa067c141028a258c0e189dd0286265417182e7001228442b3818a80d705040238a07023a035417182dd019e01ac13c825b04ee27944fb85a30406298c2a7406b827e050408e8047019e01ac4e7814512c600d44f78037142a172c4db86e9022a046c0898a07053a050c4ca853f05c604d407e81170e8603fc3d9911310ea1d4436d80bf0c4a117c3358613142d045e23282430f6d03f608a8141008e04fc4e7814512c601ac08e811b019e281c14e8143132a035409a80070012277450880fd0e861bb412187b310ea045c2bf86dd227226da08ac141008e04fc4e7811d019e281c06d88cb01aa2fec16e8539022901ae0678141008e281c08e813f139e036c46580d517f60b7429c806b022b19c436689eb136e19f4384406b8282011c503811d027e273c06d8143132a05144b188cb17f601ac00387070f02045413c8151177d04560a18141008e2654067814512c601ac00389dd0012284407e874304861bb4503813f139e0a7406a8135059a1ecc3ba8875022e15fc89c80d50282011c503813f139e0a740a18995023a0b8c09a82d5136e48bc280812322ca022c08a41178282011c503813f139e0a7408e80d505ba14e436689eb136e140436e40fd82860504023899501aa14fc3d8922b0c2a184c4fb8a25142d01ae067806b0282011c503813f139e0a740a2896301aa14fc171813500da1cdc07e81170e8619ac07f8b9b245627dc59882770599045e0a08145008e258c035813f139e050c4ca82e305aa113c045808d022b08ac4fd40fd82820514023896300d601b439788750e6e281c09f89cf053a050c4ca811d0c4a03f43a1844f011a023c08b89fb14321b6c32389b681fb033c0a08047140e04fc4e7829d01aa04d407f8115059a09e413b89e513ee168c07d80fc822b050408e80d5027e1ba413f8b3081ff050c0a08047132a08d411d89fb13ee46ac07e40cf80d605040238a07023a04fc4e7829d028a258c43b80cf0a2e134c267894f142e03fc0a789b7033a0454036872f03f621d45434115828605044ca8145022a258a0fdc0cf01fe05040238a0710ee09f4375813f139e0a740a1899501aa162429f82e3026a1cc439b90fb059a1acc12185fb0cd61d0a0cec047028204fc4e7814512c600dc50a803513de04740a789b7019e03fc0358a0701aa16242e1819d23fe287a0a7c141027e011c4e7814512c607ec50a814f006a172c4f7414f808e050443b80cf099e285c09f811d09a6253c28b8a0704fa1bac03589cf053a050c4ca814512c604d40a741fb8282011c43b80cf099e285c09f811d09a6253c28b8a0704fa1bac03589cf053a050c4ca814512c604d401b814fa2ca27ec8d5874304861c2c389806d022b002417a8a1081ff21dc09f8141008e281c08e80d50a620b5433886770d4a26dc372857d13ae2ff2067c141008e281c43b827d0dd601ac09f89cf053a050c4ca814512c6047409a80cf0cee26dc0338a15006e13fc8b2865b13f646ac3a140678ce214c416a813f0282047443b8047140e19dc4db86e50c4a019c2e28c2701f718dc2a740cf8282011c503827d0dd601ac09f89cf053a050c4ca811d01aa162429f82e3026a1adc433887110e621d48938235048608ec4fd874313ee46ac4db85010db61c54312845f0d4e19aa035c141008e281c09f89cf053a050c4ca814512c6047406a85890a7e) (ReplayFast.packedGroup 6 0xf0c0e089c713a216ac4a2406b80ca0a7c023802f023a036409f81430282037c4c58243028a257437680d50b1204d403584c7098a271c4e585a70b5a27444a2827913d2154c182406b81aa0474023806501b2037c033829f09e619fc017813f028605044c584650dda04d48a840678282051409f895d077a0f0c4e385a713a1019601786ed008e047406a8589028a04fc09a81410582119412180670bf648ac03280d3099625a44f589b709e601ac00483c1017202ac38a82c5038221c435c89450b522b5a035c047027e050408e80d500ce48ac03280d313d626dc279814512d2132c01782c108ca1bb42c4813500d6009c3fb849316d901ae023811d00ca034c09f814101aa019c91589eb136e13cc0a2896901ae132c2fd802f0582090c23286ed0b12295403580ab0b56167c4a28283004a2f3c03d8a471082153c3088a58815704fc0a28969026a297c4c883c3015501ae09f8a5514a6234c0a2896908ca2fec0038707019e214c17a87f30545019608e8047058205140a0896100d600244fe8159008e047409f814113862fec0a28961058201ac06e88c70e0e002400380d500ce48ac4f589b7055613d42fd802f048611943768589026a0194067885b10ba1c5489383bd078627fc50485ab0b4e279a067c8250486119437681350cbe1a242af4065828205144b0811d008e0b04035800913fa001c4ed813f13860354033922b13d626dc15584f5005e11943768589026a071c0e081bb00ca28244f089ed0f721c542b385a90f4e21c456b881101fd01ae09f8141023a0354033922b13d626dc02389c309ea05144b085fb005e0b0412184650dda162409a80cf01f2282403582c5038227842d585a913fe29c456b406b828204d4160814512c204fc4e184f501f2282415580fd077a01ac52789fe81f3071c1e180fc819f047406a80672456011c23f8c0680cf0504023811d00ce034c1608115098e1314501812301aa0474023811500ce034c0a084c713fe1314501814512c2033c50483c3038e00bc160824308ca162408c8113017e03e43a941238282048c4ff4119828a05044b083c3038e01b439b883b21da154c08c4123828a05044b0800902330bd44fe4115828a0504023811d00ce034c4b080cf141213d401782c108ca1bb406a8589026a1a2207fc141008e047406988c701ba00bc160824317f60b8c173818903961c1c0ab872d0f4602340f08218819f05140a08047023a019c069896109ea00bc160824308ca1bb406a8589027e04d407f80cf10121c543ef8871024627840e0811913fe169c08a8ad713ce19d43de89b7054e17044f6412381fe05042c482e305ba16a456b8811024504660a2814112c200a41b4411581fe16240a085ab0b4e279c35b8ad6819f011c08e806701a605040a28961005e0b0412186ed01aa04fc1de83b713fe28042d589e10b7e07044db82ab019e01aa07fc1410992131c56b85a713fd03f607e85270e7201b2035c145028225842c481350a420ef44ff85ab0b4e279c56b912710e61ada033c11d008e03540a2813f028225a44e18067136e03fc06783bd0786295452f85ab0b4e251434c802516d9019e09f806b145a00bc023811d01aa19cc160813f028a25a400381c30282270c265824308ca1bb42c4813505ba14e432188730a4e122c033406b827e05144b4811d01aa05040358991038206ec4a28a410b5629541de85c101fd01ae023813f0282270c265814512d200bc08e82c104861bb406a8589026a01ac4db80cf01fe0ef41e183b714aa297c52b85ab0b4e170c4a28ad714820a0c35b82a9237103fe08e8047027e05044db80cf09e6270c265802f0582119437680d50b1214fc29882e3026a0b7429c82d502861c54438882315ae1b342bf922f0d3e17dc415885f011608ac2248aca819f0b7429c86710d9a494205cc009078202ae321852680d7011c09f81411386132c0a28969005e047416084650dda03542c4813500d602ac2a885e110d6297a055c2e305ce062a035c13f023a011c160802f01aa162428d848909e213bc52b8a5b00d616fc52f813f0282270c0a28969048614fc2a186570d5620ec921833314a501ae09f851b0b12154403585df0bc2297a035c13f091605044e184cb0b120b7429c883321f6019e4118ad70dfa1b32017c047023a03542c4853f05c6051409f81350282050c01780d3099603644b4899b14c201ac05587b10cde2014529855100ce297c4c884630dde43b441d92430e2a08d427988350e5902ae023811d005e034c09f80d914c2132c06a8589028217ec91589eb07fa26dc56b84f324a20a1c35c886710ea02ac15f86dc815717ec017811d008e0364069813f14c20ff456b8287099603542c486b910de20dc4338875028248ac4f589b724a213cc035814512d214fc17180ab057a1b6c312866d0aa2159403385df14bd02ae2fd802f023a011c06c80d3027e29841fe8ad7050e132c06a85890d7221c4035813f0286266c0a289690a7e0b8c9218a530ad2033a035c047023a00bc069813f01b229840a1899b028a25a426580d50b120504516800700d617ec91589eb07fa26dc56b9251050e1ae443687511072296430b8a4700f62e7a035c11d008e00bc06c8143027e034c4cd814512d2001c0e18a6101aa162429f82e3028219ac337806700d601bc0128027128a)) (q (ReplayFast.packedGroup 6 0xc524ccc31b016205d4009499187f20f824c5c36120aa1ca41a5434d803e0e043de834c8497092c3374737870241744c4433f882e0bbc2a587c70fde1cdc1f1833f0e111e3e0a5878e930b1bbc376855c92df0cf41f147bf8f7e078a4b4c6eb0dda18124b1c1390276020a4b0c855008d253e3f786188e670bbc827873292471c9c3c048ed83d6388a46bc37b23351e163db81730f0a41ac41948d386de464a43bc0151b0521ce0fb8fe290e3063c85c486f8e761e722d1c80d0b451e3e00d878e90db075486b486ba0da0782434c1eb1a01219e0f6861890c307b40f58e2a90bf3d5c0c78d228e57133c83987b680871cac021485d81d2215e3ae87a290931e8c0f0484182e220f68f4883290731e2c8204835896a0d72419c1eb02a520ae0f58823842220860b8881da3d2054a40dc01b0e1120462ba8b12901319442b0480585de47e23fbc19f22d11fce0f586188f6f05cc3db47ed82d2091c0b247c383ae1e9a3dfd1670f3d1ef6177840a8f6f08440ae47b588f641f23d8c7c90fe2146a3d3c16502d2091c0c5479b9e4a05d478046fd82e648122cbc6fd0b2d036e3f4907d218a036c04d479583d60b023aac1f707f21d523c9d213010d1e460f780868f1f001491187f107c11df60bc85a584be16923abd11924091d56043921324091d3e3c192048a93105c17785488e8711b406247258e4a481239bc41706150ad615a812e8e67105c18444478a5214cc223473188720c4a397c17302e23182396c33b1b611c9638f87808e230d6428284ba8e0736c42bb8db68b3305542cc86fd903a1df237acbc720c91ae63e483088d6f05a489f81648d670b3c16d82d90456062c0b342bf8ca60afa358c6b10d66270406c8a4c8d67037c3cd46b193e22b740698a468d570d749168bc28d53087482881668d4f2b64522808f13611a96284812c8d331a64525808d13651a7e12490b48d33024c04889988d130ad409946438c8635b40f58dc6865b109419683128cfb054c339cae90efd196e26e86c88caf208430346478f061e9430b464383da07dc6b4464183da185a30cc7810f46185e0a9816b236e077a30ac2550cdd184621283128c1f105415e45a9885a0c4a2d2c78102a5168e32886068b3f1364270835a8b1705cc29e45498a921fc45074549803e0012244c489229514f610b815d23464192297c1ed235114961cd835d21420d62291c721104d146e185837b22b20d7226bd06b0f3a419a267c1ed163d13260ef817116361e72260c1ed02a512fe24486088917086440f433b8af236f219cc33906761c0a244c8210efd11fe23f85790aea376a23fcde10aee37aa22cc48d0af2206a227c41707fb0984248907c870712ec017436984c2124483d436798660d72191cdbd0aea36da182c7f122d50c0e47788ec858b04ec32d42c182962bfa15fc14b16050af61798b068577007c894421b8276086a15cc13d0b150ab60a587ec85570ab411542a9803a44ca153c14720d10a8e09d8756850f13cc434428382762b2213fc3b3247d09f60a5840a84f70c94602425f828e1c1a12ec46310c1096e376885e847f17c48c2421985de48da0fdc37123cd07ce00a85488383160c85e419d85de4272023c465008d061e2c09238830b061c1708184832311948c3417b8afa14ba04ec249013905862818b3a82b3007c5b7414f8b0e14f20a6c5f3216104d6158924082470ae4910411d84ae1bd208cc3d713b104562738a8081ff139488340fd89d641fa07cd1a1082a1f0a06bc47b081e0fd206ac5e10ad9033e2608529097d02e61fc881a815708940b4406b88c2154c32e406789ba1b32032c1bd0bb9011e121865c805f04fc0a080d50b120474023806501b2037c03589b7015600bc28b851b09e2272403389d504fa1adc43788370282051409f895d0b7e1aac4e84067827e050408e806b136e035437e82dd0a72019a055c2dd0a7219c412e806793d61b32017c13f0282047403589b7005e011c03280d90286037c4c58465028a257437680d50b1204d405582bb053626fc05c806713aa1adc4388715078617044e8406781aa00bc376811d008e019406c80df027e050c0a0898b08ca02ac15d806b136e02e406b8795057e05144ae8589026a019c404883701f2271c07e80cf128903f6014819081f3019c2c4813f028203e205cc13f02820b7429c84c9098e13144ea89c71396168437e91090d9902ae09f8141023a00bc023806501b2050c06f898b08ca05144ae86ed01aa1624055883d0172251413c81c101ae148426484c713aa271c07cc5a70bb6274206bc8730b1204fc09a81410a4e1adc03389d4817305040a2813f12ba04d405c8527077a0f0c4e385ab13a102e609f814101ad02ae017811d008e019406c813f0286050406f898b048605144ae86ed01aa04d405c89450156035e26484c713aa16b44e340ab823a050409f804700ca037c09a802f0dda03640a2895d0286262c12180b9128a119406a858901562754067c5a90d12274205cc2790382449a055c02f023a011c03280d9027e050c0a080df1316090c232814512ba1bb406a8589026a09f435b912710e2071c0e0871513a225141de85ab138d01ae017811d008e019406c813f0286050406f898b048611940a2895d0dda03542c481350cfe13cc14f806b13aa132413e86b710e221cc38a9127077a) (ReplayFast.packedGroup 6 0x9845c44a4985c60b7417382d517a209845d649f385de2be45a580050e0e1f243d181df13e629240f58989179129264c48b9493e72dc40f58b7493a32d0c0fe498f8af20a9a0fec1fd17e5257e0b885a48f6b2eac833426d93e609b20fec1fd12be263c09f8143014a1ed40538205081e0bbc5c489d1002e2d324e8c2ad0e0e11ec3d189d1005d257e4af8bfc93eb21845df47b5827e050c05280a7081e08143da49f3a206281a0fec1fd12bf2fcc09f8143014a029c102840f12bd1ed609f81410f69257e09f814112be1ed607580ed04b21ed24afcba704d907f65c681fd12be2fcc09f8141028602940538205081e077c3d187ef07c626be23d80ec931f04fc0a180a5135e029a0fecbaf17e607f44afc1ef03d62f32379c0050fe107f616e82e303fa14e429f840d028a0504173814313ea0fe46158b471492263c4af800700121bcc4f983290315292607b8b6693eb04fc0a089f51492034c068907a97571c1c3d14ba984da04fc0a082dd05aa2fd25d3d0db0b0e281a136c53104d91ae600286b89737192c2dc856a96a317d42f98b50970f105c20e8c3a968b2d140588b94970741944258b0c9703023c5844b6f96662d0c5a84b69988a00143e44b518a620b7429c82d504d612dc0174b49828a04fc1d48052940f14c416e853905aa281a5a1c13f02820b7416a91f096770b741738192966714c429c84bd15fd2cc617982f11861281e1348a06965f1c1c3c04ad5a0b62b52540d05b15010c1e82d83068c1f416c307448ba0b6122a22cd05b08b127de82d89f6869b416c1a6433fa0b60cfa205d05b08152cb682d9056900b416c40247bda0b61ef2399d05b0e65296682d8a588a93416c2a440b9a0b602e211ed05b04790ce682d83388e13416c38442a9a0b60aa2595d05b16d10af682d82bc8e03416c3804b1fa0b646f240cd05b10312c7682d91488df7416c37d46f9a0b61be2589d05b20bd2c3e82d9092903f416c40f4b0da0b641ba40ad05b1029152e82d854a902f416c40b4005a0b60012584d05b17b903a682d80e8960f084c8604b0382f205d45dd4b01a0b6439257fc02f05ba0b541354707a0b61c1a57cc145027e06c40284af788f609640174af584d200ba000d05b0af20002578c253018d2bbe23980c4856f0adc3254aed863615845f8830895d32ba485a4aeb8d96438420286ce95d311b423983f0856f0adc0b44ae583ae01e2356c3c70d592b7623384e304e12b6e15880a902592b6627e86e9038e432a56bc64d0dc9126e19b84c70f76200424d438b86020e2a569c5dd23c21b72565c1cd0ba52b2619b849a87b70f6c24c4ab3891e0392502ca0501052aa6147810e880b101453446a784921a9a050c24901412a1e0ba831b0f192a06179870694ef211c822904b082a084c8aa91a086d30fe41b44221835e0882353c46d01411a6634c86a694eb1364283827094e705c461b815294cb167c5324a7189b60d3c25e4a6f89b612f2529ca53013529b60ec816494d709dc11c87b294d317c41f94a6788ea199a366c5b30b5e0a5427186cc94cb119c355430786360c1a531c4d908ce140c1384a5f83d6385a52ec2611eb90cae195919f0ad5296e00a8dac873b005468b4147828e0e7239bc01d0e6d29661778706855b0bcc1564a5785de49321dac3b500c907ee2c081fa948f19f43dfc1eb1c411aee0f58e2682bf07642f5414b8296057a070c01b1b39037635d861a81b7105c1088a4701b6038406e87be948f084420b814b21260ab4523870494ab161c86d4a53a18a1fa41f149cf8296273a30ec5ed0c3929462f0856a949f1aec2d8469186ba1a442e64a4d8d4206342da4a4b882e292c1a0834317ed292e0a58bdd067a0ab24d9c587136520d62c38834948f1d2406f809a948b1bb458740db882e036c1f14a438f52098a520c6510ae106b611181ad02d1025609b813b01291a0e37486eb0d0528fe20a83de9463007c24782ac945b16144eb4a2b8b02275a514c5ed0cc2186a512c5751f31288e7cf85791f25066e20a819a94431aec2d74a1f8032343a50cc5791d1915be2f0856e942f15e47174a1584b6004a509c7c30bc22792508c57f21b528361cc831494171a342da4a0981620262503c4b9005d1d1e3a381de940b21bc0ef4a03803e006c6eb4a019f4215e47da49ff89ba16ba4fed11f1f811c160a587048707052c4fe426d85aa14e416e826d07050da60f783688b2f165c0a847938f26054a161c583058519ce339883293fb191c40f49f78036044c4fb909293f73eac2f78fa681d3006c08980e9212527e6328913093ef1d2404d49f1803234324f7c01d0032339a4f6c5ed0cc2187a4f5c6610c9127a60f7908e93cf00746d949e5875206c488590609037188430d825184a22d0a0a4c149103514962c2852493c315dc7d549db84c23c724ecc5870585057e108815e93ab07bc798479d8f3a20348a549d38886448a4e8c25903c5273e10891468e0b084438249cd83de0b024e5c0b1010d272600f8f84938b05e441949c3924605523f9c1470e0e1fca1d3c3a7072a09c24e0c1790f0220ca4dfd2051c3d26ee1d48d9c936f21740f149b5874a0c524d9c4b506b526c600b8cec8f870ea40d890ff0f860152074c75b01d1267e3f7884c86cf482c1b34387a2c20e1a4cdc2611f3d0e760c790e486cf44541ce831106ce))) (q (q (ReplayFast.packedGroup 6 0x25c2355c25b0116023c08180cd025e251234ccabb001225fa33bcab7001225ea30fc61f15720f0c4ba461f80120efc4be4543956a00244bc40e3814e02b423980e28a7f04940534539842214c682090a3013514963cf87e92279102680f81ed1e710e9e1d38c99193e07bc63443a7874e32f40fb8c6e874f07b40f58c74873717dc85d436788ce11121a5c48d16550ba688f89e113f90b9e2c3836685cb056c171c7a1061500be0178adc85bb00bc53242d5805e1aaa13dc02f14e909ce0178a6284e300bc1d3426f805e1022136c02f186509a60178bd884cf00bc13d410d805e043212ec02f04cd089e01782e8841700bc1724201805e43aa0fec02f04e506660178270832b00bc1004161805e14920a1c48f0e0105060928c15027f029c071c249019502364919134805f050c29c808d0a8606641bc81fd05de1c1c3d1802f04b205842bf8ba117c62d8485e8c02805f050c5d080e3082e07f4017847b0415038e071813f028205844a48bf282c302340cc814303fa0bbc00287d706be2bfc23d834b17d9051617781948287038c09f8141135e0582046cb57167e2cec0468ba100ba050c0588b8c828705140a1895912ae2552046cb7701c604fc0a0808d01d9082e1568be2811b11ec0a2813f04160dec02b819f16ae2cec0a2814312ba26345d0816105de07f4383878b15f202348208bd684172cec0a2814316ae25744c6816117422e040fecb53173e038a0b0c16117ce103c0fe82e305ce0b540cc919d22be082c11385c90316153c0b38b510455089e17387a684170b8c173818903fa0b544d1822712d506665a680e282c32f9c0b0920b24222d1c4e380e282c32dbc071813f0282058458c89491692308c1568c0c82c32dbc8fe8161033247f45a38b968333038c5d091b109662e4c5ca8437005e2e441788b9d04b21c1c3d18b6082c32cec5b780e303320bc459884b302c106660cc8b6e840710dc8d84199974247f459f8be3163a08540e08c0282c32e845a281450282050c4ca895b135a00945ae40e381c62ccc1368c0302c22f9c5d08baf01c60b7416a82ef083a480c3838b0906f609bc017847b1622066410180e3180d080e071853905ba1b3c383820313262e62101c53105aa09b407186e50a7e07f40b0844d028203dc5708a1d0cee286a0cccb6d13262d8a071c0e3175d065600287b081c709b40ca80e313a22e840a29207027e09a45c38b0906f6014a071c141032a481c136853f03fa14c40b0844d174204fc30f81130406038c0cc8b5b117d0666136853f03fa14c40b0844d032a481c30f82030736038e5d08113027e050c17787bd083a038c3f88b090d7227dc4ce837b041630e4588819901ee01f41ef8b5e833304fc0a2896d0286267416e82e704ba066451e4203a40e09b40b08c2d05de080a30fcba1032a481c2c3826d0a7e07f42988161089a2df45c282ef083a001461c87b116fd080e5b58b85173a03dc071419582c207f450382e30a7e09b40ca84070a62113416a822b05c60b741018ba1027e050c5d289f50d3109a60b08be6832b065401782dd05aa09a2224c5f707d90e6e0b08bb11712038c5be419584da14fc0fe853102c2113429c90dc82c309b40fe853f0a620b7416a8269005e0e6c0ca832922be11240b083eb095e153c2a185390afe45b20cac39b05ba0b54134802f0a6207f429f826d05c608ac173818b02ce268c4b58449095e0fac0b0866d03f2153c30f857f03290e6e16a826d0a62150c17386e516662bd41cd85cd130e2c4486b496b932e25ac5d049a396062cfa4cbcba1027e050c4d1496b92d6024c048899692d72e8409f8143134a023451741958a72150c1bc82e705ba0654171820305aa2fb45df8bfd16ae2e3c5fc81f712d52d7e17182dd05ce0b545af4bc786e216042d74af78bea28e62c2854e84db09b42fa854f0b0a07045994a27886e289a4e3cbc717e50d2e1a58579180d26a62078b08932715d42a5498d92b2255401389578056255a4aac1450282050c4ac898d00522552071cba1161e1d6c071496b86c2063c54b4967882e2c224aec95d12cd25660a08143132605140a189a9004a2562071c11301c62bdc5e8495d828a04fc0a0895d138e00944b5495d828a04fc0a0802b00522572074c49301d126f620c8b4692cf051409f8141147226f4013896697a3044c9258b12979b15e46234bcb87c231141fb917c97931e0c40f4b4d827e05045a680ec978f12c45cf4bc580fa229a5d0c1fd17412e960fe82e3027e0b740a18203174a305c5e28b9103ee1a625e1c1ed0cf92eee00c857716092eb683592049757005c3834ba98e321be25d3c17102a52e7e09f814101d92e265d88b5b972603dc5ad4b0397122c0c5ed4b8982e205d45e54b758e0e1e2a5a3c2f3168d2dc68418b0c90731c1c41c4b67a096205a0fec1fd17c52d3625884b517512d1e37983e293c7277c4c6807f13c52b8684287591625292620783170d71274616e82d5095e29220fec1fd15c227445f34b438e0e451257ac58516dd19ce0f58672949300bc5a182688d730bbc35c49f3881e0aa24e8c1fd027e050c4e8843b014d27464e889f305c604fc16a8143045202924f9c1fd027e0b7416a8143014a029c102840f13e629243d18b4715e92d2e17d83f2968f0bbc5a987069493077c0f18259005e12bc52481eb173e) (ReplayFast.packedGroup 6 0xedc24c84110a4d001e1488295135e25c414b89df05162a4c13a82db059e14ac228847508d211dc3b88aa3153a269c12181070062001c5e780c1004e1d4c54b871307862a842d3833121ad041e03081030eca1d4405e882d011604cc51a4061819a2742003c291052a11dc4d384751546090c3768469153a0a5c4ef877108a214ac09c828b15260b6413a82db059e00c4003802700c2018c54b810702062c5c06680d1153e28d4097808b04b613dc27c8a99154e1a2c53841078eca1da48558751059a1eec416829b09ee28d4546804f1531001e23b89a7000e29e423a8aa3048611a454e877108a2041c3b087650ece1e5c3a88713017a2b440488aa11522159c0e58189151a055c14d81bb034d26be16d80789357034406c8a350a122a7a3bac4ed1526143c2818a350d62121e14e8120890711dc06543bd852e0a5414889df05162a4c16c827505b614cc27386c109c6137454f80d90ede42ac03c89df152e147c5498a9f01b22a6c09c8971004e0ef406589a719e234145a7845f0f76120c2438cff19fa161456f476f8206147e065807a812702fc14a829100be024c54c828b15260a7414b89df01a209d43b78775215621fc0828103140e147c54a87710332139c2718a971536009c4d789708ee311bc23b807a8a3f02fc14a8291052e277c38b805f01262a64376813905b6118429383c107720efc4b88a97154201d427385a707460de205fc2950522017c0498a9905162a4c14e829713be034416d84c30a3e13442658a9b153e14141398199153a11cc23789a7152a023c121811f0ee21d4405f868d8012287232fc68f044f1a342a7405f852a0a2c1488a93053a0a5c4ef80d10a5a14ec02f84d509962a5c54f822707a20f3c1e28a9512e22a8454c8553006e0484059d2450ee5017e1d7829505160a44549829713be0344376813905b21a844d2805f0eda1ee4230845708ca2a5454e89a7079a031c4f08a9680bf0ebc29a8a93053a034437681390242017c85587bb08c2115c54a8a9d04160f5454c803712e1017e549829d01a2048408f83af134a0fdc37688f504ea0414081801501861c1c4d38843058a1194059899500be216c4b883d707aa2a8454a85530c12197a4d2ca9301a21bb409c8275153611743dd852721561c5c08180c300f5024e14a828b05222a4c14e829713be034416d8093134a1d843b689aa884719fc36e409385220a542118a9d052e277c268809308ce2a6a4d2c291052a108c54e828b15260a7414b89df01a21bb416c8275020627dc54d807b08ba031c04589af134a25c24fbc291052a108c54e828b15260a7414b89df01a21bb416c827308ce00bc54f850d154e286c23289a7018e022c4fb4a1b852a0a2c1488a930cfe0a7414b89df01a20b6c50d86dc88470a54145829115260a7414b89df01a21bb409c82db08ae26ac3b684230f720edc50ec07912e1108e16d8291052a0a5c4ef828b1526034414e89ab0ee21fec22b82cf09a2132c54d8a9f012614ac239846f134e2a540478301084618943138aa70d161b92049c29505220a5c4ef84cb153e130c04981989357048401880371355286e09c887f0eea1c5409083b7006226aa049c29505160a44549829d052e277c06885030a0e2a7455386270dbe21fc3ba811f0116024c0478a910d3e269a503c4ed0a2214142858aa7153e2a7433f86270db527de08f876d0dda04e44fb87b908ca27f606589a693ef0ecc1d88a9505ea2a5a4fac6130cd52786045829505160a44549829d023e1dbc85587170eda14ec1d78535052e277c09c827509aa0414013897107ae0f541e58aa1152a2a64377827f0f722a7423084631546269c3098257087610324e8c0d101b228d454f89c78a1204c24d7c29505220fdc03d82d905b6032c29d807881872a4c14e80d105b2047c04580c2935b0ee43dd90ab020a009c4d5c07512e101ee03d89a700fa2a6a03dc08100f626aa4d2c137076e00dc27f8b26855f0abc09949a389c20f340cc499d87a248ea12bc47904ae19aa4cbc62d0db50e2e27b838a932b04ec23287148c7b0c0404884228c3f18f4235850d15e50f0e1e1861e931b3c3c7cc818f1a5925fe1e290d2817f023c05f497d8bc2476a4bdc431136925e6200819892eb0bbc5b391a092db0064582496b87962b9243bc01710ed257623a83c703311e6e3cd817102f23d824adc17318d525661308cb892af0e4c0cc495585e21c224a4cadb026125161fc8e1e924707dc67c487383ee387a3eece4f03d63f623d0c7a103d621ca3d0ce3703da39623b1ce3b03da3972355c5e10b5d1a6675586779a1e063c76445bd8fea1f722a1c4f10762126a190c5bf0d290b2603a82c90096013451942c994760124547423b88a214ac29d813b081e08ec03d807d153e2a6c54a8aa109de11c43778527100e2a8c87a88550f96090c2a9806b0a8602fc20e8320847714ec11d82c900f219da164c4510a7604ec27782c90a4e1dac03c8b170b7a25ca164c53b0dde2ae4006800914fa2b944be423b88a204ec34c84ef0476149c37782c9155e03643b1423b8ed643d458b80c104762a4a34cc4510a5604ec5568a9f156e2b1c11d86ef0ec6030406680d10ea643d44a2871304fe04c45608031009625ec30fc1c700d9150e09d80790a86187c33b84cb09de1a6437687bb21561aac03d8a950012)) (q (ReplayFast.packedGroup 6 0x1b414b89df051609d416d82cf005e0482061c551052a0a440038a9500722a841df806d023e0a5c4ef828b04ea0b6c1678a9901f6030c54f808f09c600bc0cc8121953a11cc11d89a681871374061819881f70b3c35f897d1642294431b86e48187137404985cd0b0615ac33286c88127137434586e508421b22047ca9b08b60efc09c84f10e2a20ec81f910f14f22b944b8403980da047c14a8291000e2a5414b89df02720a2c54982d9059e023c551846101262a9c2dc85c10b7e2a3454c83b3018603ec01c8a9d023a2a7c27889a50a4e28d43b58b1700f6031e04f80c6823b137434586e513ae1b2201cc3b309ee1ee43f2838b006200e40e540fb8b4e0bf2061c2950522001c54a8093154e01b42df8a99076616e40478aa308c2047c14b89df02720b6c16784e3005e066454e8473134e030c86b84f70d7e201c372854f0ff61894322863d1521030e27185b90b8216fc0bd910922721b22049c2950522023c551806d05162a4c16d829f01f6066408e8a970b4e435c2a88093005e11cc54e89a709f2189c8579163008d024e16d82950522047454b85a721ae154403680fb0332030c1458a93053e001c54a808f1546118408f829713be04e40498a9d09f2189c87190af07660f0443d8a9912e2215432e824112d629e2049c29505222a6c2d3828b15260a7c14b89df05b209d4167846d134e01ec0d386291522070c51a80d10a02024c41f8121001200c40e5c07712e1070e051822a834f0a7c023885110a621d485586df162e2a644bf8a9e823b01b414a8291000e0d7c0d384f90239012e6008135009603344b88009107d069e14a8291000e2a541dc806d01f606641458a93053e023c5518461023e0a5c4ef813904ea149c3dc876b10ea42bc3138629153a2a44017846d134a01ec51a8103019a04d20c4c3b90272036433f854309e626b454c852700621dac38b8487020a28d4013804b12e103ee14a828b05222a4c14f8007152a023c551846100da047c14b89df0272139c26e8a97153e0ee433f84f322a1030e14a8291000e2a540478aa308c201b414b89df02720a2c54986250186066427384e309ba0622061c6d3011e01b40038291018603ec4f685ed005e192208eca9d005e0bf207dc5510a66189414a828b05222a4c14f86d3154629443648671219e1b64236887b12c2269a061c5330c4a0a54145829115260a7c0038a95011e2a8c230806d023e0a5c4ef813905b60b3c86b86bf0b4e2c8454b85f50772438c28084fd09e613e451a8a99153e2a7425b842f074604ca047c06d023e0a541488007152a0a5c4ef813905b20b6c04790d701861b142d38aa70cde04743348a9708a211c423589a700f62c8431d83b9153a2a4427c823501221cd2047c06d023e0a54148856514f2023c55381a70a9e16742dd85831532070c07d86c70cca06620e1c4fd052a0a2c1488a93053e01b414b89df0c4a198c33086df0332196c43c84e7153e200454b80d90cfe2b220d3c295052201b40478aa70aca29e408f8007152a0a5c4ef813905162a4c30580fb0c4a198c31c8199153a139c27184dd08aa062654b8a9b153e0ee414340fb852a0a2c1488a93053e0a5c4ef82d904ea19ac12b845108e2269c03d82b9023225c2047c2cf01f6023a08fc291052a0b3c37786e90dda2a845538aa3011e030c07dc6630dca03be34382a481870b6c16c90d70afa1b142a786370cd1023e16781990d821b942dc80fa80db0a541488007152a0a5c4ef828b152609d416d85290a5626ac0368a970186023c3748aa70a2a08042838a99153e03bc19b8bb50b0a0d52061c52b052a0a4416c845b08c211542318a9b15462a744d389f5088242d2047c3b9135613b409c89ad0a4e00c438b8487146a142428a8513153e2a9c54c867f093501b6148829505162a4c14b89df135614ac2768529000e2a5409c827500da25c40478a35053a030c440811f0312149c1d98a99040214145538423153d0626148829505162a4c14b89df135614ac2948a950dd22a9c10085070a1a2a640778a9d06020c3c5d9411f8a5613b414a828b05222a4c16c845b08c2115454d8aa3153a27d4281850d0c4a2a7c553867f0db5030e16d8717090e00c403a408f935604e4047406d85220a541458a93052e277c4d58007152a04e416c82750782047c06189a708c601b451a808f8a121454289850f153e2a9c54c8a9d0cfe1ba414f827f0f5e098a036c52b09da14a414e806d006e2a64100850b154e2a74374808f15f901b609087730eda1c4c3dc82cb00d9030e14b82950522277c1458a93000e2a5416c811f078213b409c82db034e28d406181890ee6024c3898aa3078601b455081c30b4e495c53c41a78a5613b428485150a1e027454f8aa7153a2a4433f86e9053e11545b2899683130f0429584ed0a5204e401b80c315321db4100850b154e2a7437484550f71047e29580c1801227f2003c297052a0a444ef828b15260b6413a83bd135e25c40038199135603040818105004e2a5c06582f500f5030654989df033226ac276876110ea1db43ff80c1031228d414e8037023e2a6410582010a0a2a745538a9f0cfe1b6c20c8498831313b42848515153e2a9c14f842281831d843ff876d10ea1dac54989df135613b409c8775153a121c51a85090a2a144c54f8aa715321ba414f867f0db6) (q (ReplayFast.packedGroup 6 0xa2c1488a93052e277c01c8a9f01b2132c003853b0a6a0b6414f867f09e6012c551861313ea189436d8879100212641ec840c809713cc14a828b05222a4c33f829f052e277c26586ef000e0ebc09c82d900be28d436e887f0e2a265422b89a7018e2a7201cc0070a7614d414b82950522277c1458a9300722a8c02586710d7a1a2c553829f00da2a5c26a8065153a0f94206406d875e0f441e683c512e22a5454c81c70aa613f4569404b852a0a4401c8aa3000e14b41d78535059e012c1e883cd078a25c454a8a99038e11842a9806d0d9216241b685df096e20c41ec83e50ff22a7418084f7083e189431386e5154d01b6003852d0a6a01b420384b680db012c1a8910880970a5414880391546001c2968535052e277c16c82cf152e1354025860d00da0f9425b808f154e024428c846108ca017c54a89a7146a027c0644091866a0f9414b82950522277c54b84d50dde001c29d852d075e04e4048844505fe0e3454c84fd070d024614a828b05222a4c14f829713be2a5c26a86ef000e0ebc09c862522120d4c54c84fd21c5023e51686e480db0a541488aa30dde001c29d852d075e0a2c5498275059e2a740328aa715ae1b944eb85c50b8e2a6454684f7053606f402f82c5146a02744d3406588ae1bbc00383af052e0a5414889df02720a2c549829f0c4e13e4871404b852a175c003853500961b2201cc5d7000e14d414a86130cbe1b2401c804b8afa16ca023d247134d00e6296853506da168425b83e90a9d001e1488295052e277c1458a9305b2001c28b852109a213542658a9b152e2a7c01c8aa7053e011c55184710c2627d433786250aa2019455090af10fa20dc2ec8589009501962d3804b8382196a023c29505160a445498039154e0a7c14b89df000e132c54f84d1153609cc54e84d5152e145c26182db017e189c51a8509033211bc23989a700ca2a842d391a50096154433883dd008d01961218a95153a189c549829f00d6214443a90ae8097169c137865a80730a54148829713be001c2658a9f09aa2a5c2688a9b059e141c13d846f08e211cc54a8aa3134e00e455085a70b72047201cc243059e0a54148829713be132c54f85070d161b9431284d1153614842a9806b0dfe21640de8837151a17642e385892212196a003c297052a0a444ef82d9000e2a54036811f00722a84049804b0332138c36384dd0cde2a7c551855300ca023c54c404b852a0a440258aa70126001c54a803915420efc036829713be0a2c54982d904ea0b6c16784510176030c2358479153a269c03d823b0d161b9431f8a91012208d405e81070ea6418441b8183207e29e2061c295052202ec54d845100962a9c0498007152a00e455083bf00da047c14b89df02720b3c551855301861c5429387b910b620ec3b587ff01f62a7409086e50c4a1774163865c82430a5c14a829113be0a2c54986710d162a7c06c83da81f70a5c14a829113be0a2c5498275059e11b44d3807b162e03ec3458a9e81870a541488007152a00e45508aa30aa602ec0258aa7012601b408f829713be0a2c549827505b60b3c0618a9d08da269c03d80fb0d162a7c278812081f71b9472b8625008e214c71a90ab04c2040a061c29505222a545518553052e277c09c827509de13dc27d8a9f153228d434581230b8a172c54681bd05422a44322854e81770a54148804b154e001c54a803915420efc03682cf005e11c407d8473153a2a8c34589a70aa61b9431286ff050606f427b8a8d0b962a62025c295052200e4550806d000e2a540c48199009611c455185530185012e03681890332114404982950522001c54a803915420efc08f829713be0a2c549827505b60b3c05d8aa30aa6012c2c486bf025e13e454e846d134e01ec72b86d5008e1b9c2ec412f8b1204e438a883b0bb102ee228813908d611e454e89a700f613e440385270ea21dac08180cd01a228d4097808b0d1a02ea0c4c06d023e0a541488007152a0a5c4ef828b152609d416d84e709c6137454b8a9b153e116c0c4404b852a0a440038a9508c201b408f829713be0a2c549827505b6012c0cc84e709ba2a5c0c48a9e80970a5414880c315360a2c549829f000e2a54230803915420efc036811f052e277c09c827505b60b3c29981a7153a11b44d3807b038613f42808a99146a012c54886290436011c0e381bd10a625c454690ab009a018408141c3858a071c50e41a789f2189c38a887f10b61b6c32c86710bf61b22061c2950522001c54a803915420efc03684e3005e066454e847309f2189c14189a681270a54148800700722a84036811f018613740cc809308a2154414a8291152a0efc14b89df02720b3c2c486bf14a21764331846b10761b9454e871509f22a9a049c291052a001c036811f0072030c26e819908a22a5455083bf052e277c09c828b15260b3c0498aa7053e15ac332846b0d922a7433884f922a1030e0618551052a0a4454f81a700cb0a541488007152a00e455083bf00da047c14b89df05162a4c16c827505b6066427384e3152e2a6c22d8189154e172c546806510761da428f8b16834f0a541458291052e030c1bd8551000e00e4036811f05b603ec09084790ad504862288a9313be2a7c54a8aa1077e04e403d8b170ece42ac41b87bb221e019427a82c912e103ee14a8291000e2a5401c8aa1077e) (ReplayFast.packedGroup 6 0x143c289921e822f03cc076828920f1013602691d48213194c8f28816820f075c038410584264632081c311062a0c9c21f819882030dc488040fba3c6004a078c05112d60162073c17304262072068c0ed055e03c2064d2250ac1031e2bc8fc4818712d44d986e111a5030605f8e9d08723fca05fc43708763a4a05dc5d5062a1b4c8cc40b7839a3062059c1d9048e065204ec6e10b06173a049c4690d59023e0f581ef1d69018620182fd062e0fbc20785350a6614a41bd830d07e601242a685f70be217d42a8835b089a0eb40188061011e024c0cf85c30b96013402781b30146027484d9121021209aa04ec1ff1d8602747728edd1d7a260c77e40a38b5e48c42d9409d832e1a6404e80b301463be475d8ee313063b5a059cab112e628dc05991dc8147343c1b08abd157d02765638aaf0cfe2b32049c535061a14a4299844d075a023c049811900f2173c16986e481270c341bd831700a2027c09281230dae173c17485d70ace3b0c7608699032e02740498eca813b324c77d89771a29024e34c8d0f0032024c52b8eba81270d844b686a30fa2166a047d17920c206c403c80a300a1018620780cd00c245e483081b100f204d4028406180c21ae4037c01f00d3005c697406180c201bc0348e451c2238f472382f104c2263a037cfc91fa2007c2498579165501a60348f2b19823fcc036c17100d7084c41e406985e2007c03487d702b24024799900b03da084c5a14069803e0bc491b40619ece38647af8d251ed6007c07b8261092605643af80e680bf420484c825522b6457a025c57d0d861aaa024c33305f9011e23481988073076c5654007852a0a4414b82d913be001c29d80390a3e0a541488007009625c401c8a9b07a20f5c55086ef07960b3c13a82d905162a4c14b89df008e134429683af0a6a04e40248527100e1dac3fa8103162e0fec0668a9f07b212e425d868f06b1012614a8291000e012c4b883cb15320f5454a83d715420a5c4ef80391536134429683af02720a2c54982d904ea0b3c27e84f709e213fc5538a9d153e28d4345861f162a1b945518a910c4a08dc2a9829900d642a442981bd21562a34081804900c1012e01c800705220a5414b89df05162a4c16c8275059e012c02f851d00d22a541e683c707a62a5c54c8aa1004e2b8c27e84f709e2071c3b38aa7153a2a7c389868b0c3e2b4458a8aa300622a4411b806105320402034c2cf04ea0b6414b8291052a0a2c54980070072012c02f89df008e2a6c26883af00da018408187650ece21543fa87df00de2a840478a99078a01a454b802710520fec1b2858d0902024600e8b2a811f001c2968291052a0b6416784fd09ee13c427f8aa7153a2a7c51a868b0c3e30043728aa31522189411b806a80df09d414b82950522277c01c8a9b09a20a2c003804b059e2a4c036806102061d9c3ef87650fea0b6402f804707920f3c54c8a9709fa13c40138aa7153e20a41ff868b0b1217ec32d406d859e09d416c829705220a541458a93000e00e4025805f0a3a14b41d7853513be04e40188069153213f427b84f1154e2a7454f868b0c3e2c545518a91046e0a640368aa1079e170454b9101151a009c25e81bb019a0402036c1c70aa642a2034c3c507922a5c55080270f0e2b8a032c3010711017e4ef80471536134429d80cb134e017c3778b39154200241e98a9480bf14ec1d78139101e149c013876b152e040c1e68061152a00c406091d280970b644ef853b0a3d011e54d84d10a76146422d845d08be114c54a8aa3134e2a741ea83d30c3e25c45508aa7053e011c3b780d1018e28d2023c7610ece21d441b90af221e18942a8866c8073001c14a829105b200e455083d3152a012c231804680970a5c14a829113be001c01c8aa1079e2a5c26a83d712e2009c1e48a9907a62a5429d83af02720a2c54982d904ea0b3c060804b0fc61f3c18f836506fe2cd4293404b8ed61ce408280690062018201cc0070a760ebc14b82950522277c09c82d90dde00e454f84cb00960f441e683c512e22a5454c84f100be2a7422a8301100e1f2c060831e80bf0a541488039153e001c02583c5153213c41e68a9507a225c414b89df09961bbc1d7813900be2a8c23085530e2a20ec887405f852a0a2c1488a93052e277c01c8a9f00be2c5c003804b078a2a6427883d112e2132c377853b075e14d409c82d904ea0b3c30989f50c3e10343128639154e10ec14f8ae915b2438c05b89a680bf0a541488039153e001c02583c5153213c41e68a95052e277c26586ef0a760ebc09c828b15260b641678761215621d43dd8461154627d430f8625022e2a9a025c29505160a44549829713be00e454f80d90996001c1d78275059e2a5c02584ef09e213d454e8a99146a0f2c1e38971152a009c0e3810512661d9c0188713185201bc00489a680970a541488a9705162a4c14b89df00722a7c06c84cb0dde001c1d7813904ea0194551805f146a012c4b8802700da04148668a9c80970a4414a828b15260a5c4ef8007075e14ec3778039153e012c55380d9099614d409c83d507962a5454c84610aa60cdc38a87b910761ffc1da8497151a0f642e39109081901b63778139004e041449990ab00621eec9148465134d019614a829100962a9c01c80070a760b64167861313ea187c31b853b0a6a0fd4206404b852a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf41f988af0a0612a46a191371106009c44e431d81ba0dd422082cc81bb162417882f305de14ec228846908d6119c23682fd06e203746a18cc11c7a3fac2148e93016222cc456842d0be2186c2d385ad226e22dc451889d063a00944508ae5110510b645c82f105de3fc4215c601044f06d445340dd88ce11a417e837108da11ac295853b0a660bc41798425085a39246668e95016222cc45c842b0e2612dc06e857f202217f411388ba8e27044417882f3116a045c773810b01a62272215c46b08da0bcc234846705fa0dc417884251c9210b474a8ccd016222e479a842b2026103c04b889f0e8a41ac38990111422048c45e8629115213fc600471385e20bcc3299205241a403237fc5f116411bce80984311fe51ba68e38bb88dcf17dc201849f07e51b7e2fb8199021a10d41fa46dd8aee255236dca09210e45d236cc2611c5d191600a8c4a8acf0f8c8438a0885671914159415f8ace057a36ac18f1a6118be7da86a31f6116367d785751f6915062a090e90d9d0dce252858c86db0dcc1b681988b9b16141ac455b908e204c329862f0ab61b4c2eb85cc8d9f05d42af44d199d213446c846c78f861b1619484fe8b4715cc32485a3102911ce23980a88d83440435783a309b62ee402c812909751af620a89888d5b15e440f46aba366166c3c546918a3a44748a7468f82f22bb22cdc2f10b35146600e83810a311a362bc8d2e8d0f103c60a467f822e0bf2337cb1521a20c52336c4150cd70fe40c44531882a1ec212bc23f059a103c12b44d7965e45ba175c46d0881093e12780ca808307ac7e5403f8afa0baa01ec4d70a8500ee177803b0a62026c5f28749007e2c3a01dc2ef00761f241858041007a20e201dc70d043200ec8204665a45a0d6c1b981988cc70fe43314611864e1842331c2f30f1d197e00386ca8cbb0e7c0cc46599752004a2ffc6590bfe2b0c3018ace8bff18042ff8ac48cb32a9455185fd153518fe2bc87088c7b481488c91748c772fa40968513062918e60b487ed0f4e0b4c11545b9802e16e231bc2f31f29189e178801d0fe5171e10985c68bbf05cc2ef461f83d621ac4194613802a2c3a2efc5df106518360b586728c172f2441946058eae26420a1c57706c2050a2efc25f0f01177600f8954829315dc17881488bb7123c4c845d9842605cc2e3c7fd22ad171610988208b830bc42bb881e8b73063c596412f87f204ba2cecb0f0e7e272a2cdc01d0e0d135624684d48b1b12740cc454383da1472293cd0f1a56098469d446f8a0a11bc21784db069e4352290c2250159147e21281bb059914760bc8152818717cc061451985de2da203dc07b13c504d61fc813480cb13dc03240e985e203a206dc2ef01b5145e1788a30826f007c09b45158bda27aa284c4db12fd14062828a7089ff0ea418841bb89b606ea237c46f13450ce6178833889fb1614348448b85de122a148c6610bda186c14889ec89f7153c30585ae81f70c6c0ba80fb229d0626179818880e70f5403944f9831e45ba277c18b030a091c0b4431d877e155c85f9105063913661e8837889ab2dc41f144d1831e36da265c50b0a1a1732254c46907aa06621cbc05307560e5a232d0a70bb502f623280bc893711847e789b91e3d090e2308fce817b090c05e819089331afc34b448780fa0f6a240c3a3106910461088672877310441dc89231a3111c676084151d89118e52187b288c311840f581ed1c8911864ea8e1088bb0bcc54091f488af04348c1445383d638921cbc397033107160e285de8883136c281819887b70f6c1ee8e0c885f136c28290c6817b443405e442383da063c856906688430b1c111c4a90331087e111821f0329107e2c384af06a910461dc81ef03da33ca206c5f507e90abe1578a4d151242e20a1c01f02850c1e1778306856b014c15a805487ff17d459043e9831e0d8489a43dd82e205e470d43db98e6256c63443c38dd243221e0c17102e632c21dec1ed102a203430243b99a3e21a46a0429f8dd20a7c4b28a6a876f139c2d086ce851f0a3c83c40dd89b612dc91385ef01b90ed600c8700871707dc8a581730e9e21121c3c01912a90dfe1b5819886cb05cc40e43378cc210842b881d903010c3e1798814851b1b1430d828d0c450c062fa8a26859b101c53442cb85de152a164c38d0d350b1e1fa83f3058b10c415cc40303310abe1fc81f715550a9653d811d13650a8620385f116960bf209ed09b22420a24087413b827604f209bc139026e2aca14bc579069504ee5c58bbd052e059c09d8139040a2f840f58a04852f05ac150413d971604ec5ea8b3d177a05c409e800f0e3a1cfc14b8962854304ec09c829702a6484c041429783d62f82145c0a914fe1932143c8090c990a0e1d28956809b0f2c026427f8e321d1213dc415209a0c2c8798601214909d63a6884e84b715dc659425788f61cda11dc503097908de052842f019508d65dc88d71829086e2b9854a839b007452c404f8a12072c25d80cf009e136c1ac41cb8a124732021c01500ba010c37d41c78222103c05641c387e206f618a92330a0a13648978198837714141e2819883670ca421b8312834f18ac30341898de60f7a0c1c48f07c2007c17986f2826b07bc3ce91a8825f077c43789ca82430bc4379411f8bea0fcc1f8849d084e066208ec4b106d60dbc2008199022e) (ReplayFast.packedGroup 6 0xe4c221849487270bc417982ef1fd60214194831105e20bbc1798feb010a0ca427f839300ee1594809816b0b7e04ac724889b1e6a225c31486731fa50e4e17982f105de3fac042832909fe473c8408a7f04aa456c72484970a160e4c13781070256066417e8883112613a403e8884810b018c042831705e20bcc80782f305e2353466682ef1fd605ac79a8185242a1dec38d80110d8e04aa261c46722d9125e17982f105de0c447f54495820e04ac24a408585e20bcc031900f05de3fac1888d4d12d63cd40c783a90109125617882f31d2a39240bbcaf102ed073e86b81cf14d90d9e17982f106ce0b0c7d0445fa32a0662228c451129624bc2ab88ee88a31144472855311d511462ac85551259112e44b85fd113110fe46c85fd11b510b617885ff085a10fc32990211e7a063c6a9443fa02e3cdc0c78d4e885b24fc48d860312a10d9e0b0836687f7017444b436786ce1b9c069436781a617dc1b3917b00c60bc417783fb23263e4a215c2ef1f250fee06984af0711083e1078ee086cf45ec03182f305de14341fd82c31ff20d9c7fd84452312112c29982ef05e63cb41788feb00060bf46a2835f031e38fc66188710f021c9c82991351dc2373c25a813c87f7440c1c44007800e1b421d8c921125217f4493438985de0bc47c9437f86520a821b1ca0903d61d1a18ec69b064a465a13ac6991a5e03dc711420f8216065c07b88c0838b12bc16640ff86de0dfa06ec17300d502160cb812b1111018e04280dd05e20bcc177816101fe0ddc1ba8441033213b421e850b0a1a143c37984311a9a0714808831106520bd48068a67199a194c49d894711b209d449f820f098a243c24a91c51006225c3f38063006e0e220e2c08501ba03fc1ba83770332142c18882f105e6021406e80ff06ea0ddc0cc843102c210fc74a843d05de1bcc207832905ea33340e2831d0c4607947e9821503be1e7c8628a091c910c7606e80ff06ea0ddc0cc85a70b42132a13ac94712a619d44a885a723b5071617882f3201a0c5c32890c323ae09540b38f6d042e268207fc08502c203742c480ff038a0bf4194832504ea10e421884370332089c2f886c31035089e261874305fa0bc41798a670192393c7288e4b0ca624ec49b893f11720ec422f83630b7a0fea064c2fd14ce1d0c18b82f101920a1418e82f102f2406474b81f70162089a142c2f1193633546698ccf03ee194c0da891a81930bc41428c9b19aa334c0648cce850b0bc4142831d9e763cdc7378f3d0ca602c445c428585e20a1418e8e9b1d2e03260649204863b0bc40589049115e228438d8ae50ef6220c0a8920500523542142c2f105de03048118725209109d6042825382c208c617882f31f41083e0cf8b36838b03fc04282f9062105de0588882804b05dc012802711f505de4648029118103fe042839301fd04ae17882f31a9a333402e8dd681ff021418682fd0a16058406e82f105e606642018fa0810b0214069c2ef0c6d028648f888d004e231a042c0850b0203741b880a106e60d5428580b580c20662050c3710b02027c1f282dc813f0bf41e38358810b037417882ef010a02d41d783751982028406982fd018a0f1c19783d518823cac04f8fed00a6350c0bc8dcd00ba221a069c2ef05e233040578c1b183a0fdc1f2840715de49249238ff11c7a29fc045809f0462094c0608fc90f2207bc795873f0e82246448888e111a2246c48a877f1086083c0bb84f50caa131c85c82850c1102d604280dd016a100c0cc843515dd02d604282ef05e2037406980491e56031466080cb011610d48bf80c1016a3f247b384610b89034e04280dd06ee066421a8742810b0bbc1788e3d0dfe021205ac40701ba06641bb804b00910216069808505de0bc406e8ff1016a04ac0cc86e706ee012417e80ff198202c405f81c5162a25f20e2c2f105de33040588e93014a048c4be412b85de0bc41ba82fd19820c5c1978f2b01623fb40bc81f70a3a0304064c653019102d617882ef01a6021406e840307ca06641d78375198202c405a80c1017e04ac19785e922b904ae17882ef1fe2306c60e80dd0b123fb43298667128e24dc26383630fc21f6c41d87bb09e613c44a9893b0b9616fc487882f1295034e04282ef05e210d474982ef05e238f40588cc081331bd489d408585de0bc471e82ef05e20374179840f010a1944069837706ea066421986f3086a3a4c04c82151f91026604c82750c65034e042865105de0bc42c488af01a622cc17e84cd062e3cac66080ff11620ec41b187e1107604ac7f681790ac2148c009412b8aa215a42b188a1038a22da07fc20b00c20fac59040d3915e037420180d31162142c2d6819901fe2272069c3b10b120bc417982ef08060f941f388b5098e13c41b187d90fca1ffc1c4849700620334069810b1139034e06680d301b2227c09588aa810b0bc41778c1b183a162445c831d1fe210ac1fb840307ca22d421688af010a16b445884510e8a1cec3c88fc88b5b0bbc17880dd0a1606646a183cb004e220a042c8af07ca22d420183f701ba1624042889d0e7a431422888b10a16066407fc0ff226e0f242db4451898e0bc417982ef081e13c41d883630fb21f6c3f287ff0f760e2424b86550182044c04b442d91720c7417d842b85e20bbc7f8842b11650c7617782f10be2101c30d86c3063a)) (q (ReplayFast.packedGroup 6 0x489c17684050bea125a006c20f02ee0d741b9846b0a06047c17583eb09620dbc16a822706be00241b380630216003408a881b01f90036177898d05de23f446e88ff11f2241c45188c1076609042ac800d00fa0a8a16ac3b106e60b5418fc54d07e5083e0bb8009063e261c107846b0a89083e17782f31e5a018c7fc8d45031e38fc1b780ff0882143c08b820e863f05dc1af800900c60bcc177839101fe11042768197062230946108f2d1fee263447e88dd120623fc47c8179098a0ecc22d87cd063d0e46004806305e60bbc23583111ff210b4796417785e60bbc0bb83910726058479643938a1603fc235839306be002403183b102c210b617982ef0a8e35147fb818f08a2175c436859711f2156448343b188d600242a2439380c60bcc17781611ff10e460bb835f00c60bc400182f305de3cd47f5900f1c9235340c7839102aa1e04393802d09fe04aa1c8c2f105e607ac7e9438d8a8e23344a080810b3105de285800906ce018c17882ef02ee0dbc26d84e909ce0bb420285f5036a0e3421c8743074e0e4c1d88391203e063c6a843b19c9a063c67e43a785e23cfc7378c9b1e76384c05888bb0d463ce21c9c2f1072613c43ee88a687270bc41c88df71ca2462c719439183ee23145e28916871b0eb47958fef1a863fc47e48ff321fe063c5838f6682ef018c1bc850b03321094236846b06be00241b3806305de0d3c1668545036a03f44c688dd11f2228c47a800d074d03f61778547031a21b422890011ffa39047ff8f2f0d4605da004c36700c6014c07e8227071a142c1c882b907260dbc1a780ff04160b34235846d0d9206d457282ef032e26342ff88f91112228c0048cc6872703f41c6850b07220ae402982fd08d2082c1b980608573119c15c4391871a0f1c1e282fd071a0f141e483cb00a60e4429a80fd044e0d9c03182ef080e1b240cb898d121223ec44489050b1e351c662805d1ba10e3607e8053071a11a4233835d07d62a1417e435d87e615341ae438d80a60e341b58441242d0e362e68052851f163c4824227844e10c421280ff071a0c34138c2c505f9089e34d8431084a03fc1b98356820f0b241b9835481fb014c05fc16101a5016e27480d080a7018c02985330a7611a42614053817e016c27f82f700a5025e21f88d4810b06d40cb842c80a70214029840300b610dc19481af061a0c5c29a80fd02d60bc420780c9044e06147258e131ca233f472792150e1e1dea02dc08500a614a407e816b00c60bc41778fef19823a4c2268d431e5648543bd871b0bea100c17882ef1c7a412418b82ed05f9014e17880fd05de021405f810704e23a4c66080631fde05ac2078d431e5648543bd871b218a0a3c0cc8e3d016241240078097062e016c08882fd078a014a147c2f105e60bbc21984c70de509c621882710d360662083c0fd017e02141b38063080e041c16282710d35041e17882ef07263a4a07ec08505e20bbc21c8f9281bf41ac90a40bf81fa021421280df058a0c9421c8af100c60d9c20384030d9202fc178810704fe0ec422584f309ea0a3c05884e321f2094445c8653204e1a8c81044e3864a138a27ac8bb001224c2279c325092a138e8ae856506551256178836719ae018c66886a319aa43e424a8cce88970bc444c8883051e02c466b86a319a10a3e74c86a31d3d09fe1788ddd19a63544278805d1105037e04280fd086210e421280bf02d60d9c03182f1081e041c06f831706520c940cc81af14ce0a3c2738af104fe334c6a88e4f09e2112c441427f87f60ec4178827f09c6333a13fc2f1089634246a9827f1a79138e66a8c7d1976026610a809888970bc402e8ddf1aee370413fc21504fd0fee225889287630bc47268e5319fa31c46b586a309c50a3e05f80fd01be0ca40428431084a0c940cc81af14ce041c21c8275835e0bc40648e4b1ca233f46388d6b1c9e194c1fd41af8be2206c26e82cc81bf021407e82fd01be147c18840df817e03f404282fd06be10c421c842502d60d9c03182f10a8e06bc4c3805f063a06ec2eb85650332139c27481b501a22fa414782f1032e07fc2ff83b104ea1a6446580df117d0a3e80f8d511e76063c2cb41af817e03f404282fd086210e4212836700c60bc40c290f906220c740dd819909ce13a40da86390d66065c0688689035e09ac2168eeb0d621f7479d424d85e20934128828f117222b42a988b6851f0bc4278828f125e225c49b894b0012163c668428f8bfa0a3a278ce9b19a602c4727428f927a154c4954251a03a405c3519018849b0bc445d8951113224c44a680090aa6333a07ec4f105e20bbc6a18dcd00c63fbc1b38ff5017e0214660810700ba224c07e88990d463fc42f886210c3638f41288a7f0ad2220c17e807d051e221207ec89306ce018c17882ef01fa221471e808100fa222c441824d237513c617882ef1a8637340318fef06ce3fd4042840708063fc436486a31982041c271c05d1131132e0c7817783ee166205fc2f105de021421b8d431b9a02fc21d8cc1020e01740bb8e3c87270bbc1788cc11fde3fd47f886a308062bbc36483931c79131e17882ef1c7a3f2410a8672892f0bbc1788fed1fe6018c7f783671fea43e47f886a30ca6254436484e309ce0bf224ac65312a10e4e05888ba84ff282413f9048810b0bcc17882ef1fd60214666832909fe) (ReplayFast.packedGroup 6 0x3a5c0b8838c804b0094448888500562222014c0770051010621a812901c5000e005800300f644042c2811501a60bf404f835906b6010411f846906e50106282807305e60bbc6e78cc31e5a38fc6a2805d00820b7c0cc88850946041a020c89305e60bbc71f853308ee0104441888b00fa2aa444240d38016000c03d81150b0a44040cf80d301922b7c07e835906b6025c0858505071e047c06c806305fa11dc1988949014e18e40c282ef041e07fc49088c71156121c47140d9801603f42c28adf0216032417786c9131a065c47f8909118203640da88f4822b002c0698401012d041e07b8ee081fb127403083568193002c0a740978b0a0d641ad838f06e501ee1c4800384a6002c0cf800d00f60c5c1928097020e01dc00180c909de061416982db05c2074418a8169022a01841f78199040203f411585f50c91045618a800b047e01dc006810d037a141403383f106021b942db854d17450326005819f001a01ec18b8325012e041c03b802900060bc40648fa2820f08fc1808a668193002c0068317064a025c03b80c9080626d40cc40fd81c6144c87740c982ca002c0068097047e01dc014839307de0fc4180854d062a14140cc84dd0b5e02d401a81230b9d02d606283a701fa0f6c0bc8284812f002c03b802905e2151c0048431086e10e415c8165033206bc06490f91c96394472783db0ca60c0a03dc00b00ee0bf48ca82c50625014e029831280ef100419382fc805300a4164810706e60e6405a4029844e15341f8840108060c4c1928a0d0331000e0b08253033e003400580030752448c8ca8611243643bc031800908620b142f581cf10da06640d781db01920f6c014400384a6067c006897b232a045403b807b0c2206642018119047e0c541c983ef0b7e128426e8301000600d44e3894905a2032a01ac13f0159000e23d86a5033e0bc45338639045a095401a8eeb204a408c7ec8261000500d61fd8035012d04668ca86110332100c08a8077001610dc21c81af14ce09d208ac611001609c4189407b8c2246541788dd9022a0c4c6ca840f00c610c421b8439058a073c0cc8ddf1aee06bc03d8da0822b0bc46ec8611232a002c62e8115074a024c0cc823f080601846ee8393094236546e08de11b16098401e411585e237643089195062a43bc2078063086210dc1628d77039e06646ef81af1b42365403dc58b1bb900a600582f111ce221c46e80291a5d0036005832905fa261c8af912f001242640b2811907920b140b082f105e6333479a8f6d075205c4095888680170ec4006836b00160f3408a82228017002c1b5817700f60bc41208009086e04541e783d1213209b46ee8d5121f20942136c4070639094680c8cd300ba0d72005c2410012002a120c00d06d60c4c111c391079a0bd4193822307dd002e2fd836b00f60bc40318367086e045400583cd079e426487c845104a1002e2fd836b00f610dc08a8535079a0f3c1e886c91262426444c800b0929000e0018113042a26da006c07b071247bc00683cd022900360bb807b048247bc5f48437086200241b3806305e2003429a83cf097a426415090f90d9211446ec8ee91d2e0944151425585e23a741758e9d1d2e194c74d4241a1de10e418982f508de0fba0bbc2fb07660ec412083c500f60bc417783ab04aa018c1b3817704da3fbc7fa820b09ce13a47e482d5080a426c140425584820eac12a82f100f60bbc1d98cc107620f141f68fc90a660cc411f837921aa11840da8e3d14a229fc29f88a701623a4a1d9c25504820f14194800d22bd0956120807b05e20bbc12a83a91fd9095612083c5022a0ec403d82f105de448c1d583b31f9208fc1f88ff10bea3fcc660865308c23cac0da81791236238412a866887db0ec412083c507560ecc0dd83ee876713844bc424184820ec603d823087270434224424186d6090418a439189b613841f7436b85e201ec215424184820452140cff11dbe1a8c13081ff125109061408439086a0d9c031807b05e20bbc29a83cd07a2330412082cd224a12f2140c07b05e20bbc1408e93232a0452140c2810d360452140c115001201ec17882ef0a5a14ec1e7836b089a0a047958e3d1fda33040628179071b02c4450436b80c601ec17882ef0a6a0f341e8824119810b56136846907e617d4226424185de0bc41b38ff500123fbc7f886c90d462264498800b801623c203cc1d707a201e207fc40106e501ee12080ff062a01ea121ce431c8e1a8c72240d98102180c722407b848203fc069921f06de042c1c68c3906e201ec16a81ff0d92065c06c420f841e3e0a06cc2ef1206230447b890901b219ec772407b81fe09040698c39243e0dac1b9840106de042c1c68371047e196c12182ef032e06d403d8e2084870bbc23c8197036a17fc12188f4871b0dc4177898c81ff0e7c07f434f85de37546e88ceb1b12374c07b86a311990b5620385f107d903fe1c682f305de09041a780ff05aa3e521c6c3990482099c189435d912a223c2a9889685d7254c4a1862d12390b5620083ee8547044c46d424186d60452107c99b1d81045617b800c81fb0bc447488f111de22842fe84f0801b0bec1af836700c60bc417982ef02ee003407e8379130e489c6a18e3d09d2139c7f58f2b1fea3fbc0c7838d080a1a8c7f840fd82ee0c4400682f105de0bcc7f5806306f2))) (q (q (ReplayFast.packedGroup 6 0x3b0c1368003102e207c82287830f4a0b04109815d02e6381489d8ef285833b5476c86fd1bfd0ae67338e690dfa37ca138cb2104e1087e03f8eab011e3b0c10f8ef11dda3b4c123c57902e6090210fc07f1d5608ec047cec3048e087c0478ec284ab3b646ff81f7240a181c0b58a40843f000c761821f1de23b4c2bc8254843f000c2f8854f0ae60a8418b821f190a319c1098794843f000c0b888170462084c10f8b7b1da10a8620382a1047e0bf42818a6e84d705c413542478572023e001808f0af2091c6428c8f18ce084c4e64247800615e40b882c10d5a08c43c18213048d0b060b88e0700d63b62047cedd1926382c109808f09910ae61598ed3191201b470142b38652101c1bf89870a020bf213fc415168d08ee203823f059a06bc11d407f80fe3b32123d2051bfd01fe755807f04fe091a127c0b71d8901fe03f8ecc8487000c4af407f9d563b0c15b824f04fe090c1608c8d00fe3212121cef7191e3b642bb824284ff000c86d857304fd093e50882b3191e321429782130f3e4114423824e856705c415985c705710ace1598ed8858305c409c85c71bfd0ace64182b31d7d0ae60018ed9191e344c0b8801916ea46d215bc2c31d890ace0f685c484ff205c822827f19050a9e3f4896e816f02dc11f42a3882a47ca14ac17b21a21b5a147c28106250a161268ec28503103c8f9427f82e246d475f4275903e1e0c4198e0884e315e42bb8efa84d709ac76e426d8af23bd476e817304d701ac705425584261e54701425380061c1a128c003054d093e820815d033e05ac36b80d50da61944318424d8af23b3a05ac439016909262bb8ec8848f0924765407f8426091c03f41c38872070c823424b82e6048a124cebf0bb23b1a123d06322ad090e0b882418426048a118c1710245087e10b8e6284371b5c012817a84030c6c4ba41db8006152c3e386610bda192c326840f057a0c241fb831714520a4417e80ef076d05f633085ed22be0804195817f087a05f40ed826f052108064c381650b8642620edc21f056e06520e7c18d007d072e2f6866113ae0cdc2b88247173506f6194811a82ef410c8d0413f882a0c6c821914e82730fe40fb92050c7a20743bf862b0cad04ae20c82171412428c8d9412980062f2427c40bf8ca202fa091c0030a6d047e283869323a1045600183828217000c0b8860a81ff1a3c4fc869081b3000c16040c9852207e44f640c5816203ea05fd04b208a0c24907815c816f10dc2188425080e06bc18e8198816b17c40e18776815b000c10d40a794a225f43288afa8143000c31f4085893e1012040c37b0a8101fe0018577161901f6207823e80f705d4207843b086e398475782110636446a03bd12b168d01d60f58792808f140c023406585a60b6c135406380062c2a029c2e302b901360f58dfc8057252405340278bea0fcc16e840c804b1444159400b8e12000e01382f1000610aa004c6490496193a001c0650602002c032807700060a0c18a800b00ca01dc001843108bd000e005802700ca002403b85290a6a100c012800322460ea427f898700c60d9c21c81af14ce031401580b50d96137416786e5063e42ca001c025001601942018535004e002403b805300c2043425084dd05be000c02685c30b92072c84c800d00e600ac03a823f0cce16bc05a407580124264005806500c2137429a8077021a100c0138063061a06bc333824c80e710e401a400d8196031412490968007002c032800900ee000c00688df121a230c1ed808100fa242c12788a480a7009400580650806002403b800321de0314029800d11be229448683db00fa01fc461890b09be0b340da4053862a019487784030a6a002c0138987062206bc53380b704e9009603284030a6a002c013800900ee43fc0b28167035601d40128987062a43bc8eb8274804b14d400490ff0016009c0328165035601d40b3840300ee01842e185c9021a137484c91d7004a018c21c830d0d4e06bc12640258016019403b80092132475c25081cb09ba100c013823f014600d4042869f04fd00260058065004e00248af8053030a310418a807322460e940fe80610942252401280a70b8618e2039c30100c9009600480650016457c18a802700a60c9403b823f0c2a0bc4201806109ba0b7c4b58073010a065c0128d5080cb009c118402580160092013c027017d00de22180ac804f002c014802700161732013c00b004e03f408a810701b1009e08a80c900160bbc20184070d92047c25880ff006e0f241e5810b032e263403d88fb118222240138d46806f047c07f803700620ebc1f284b10192045420184070d92042c03283d307aa0282032c00b05e20bbc0cb898d11f223ec46088fd1202242422a806509a604e427b86eb22c1028600582ef041e07fc48f8929014224942c78d46806f047c07f84b1094a101c201811501921b2400182ef0216065c4c688f311fa24248e68243119e0d3c01b888907ae01ec7cc411f88061004005858506aa04661c7865c822b002c2c08adf00c60324177823f03fe083c0da849b1225041e203823f04160bf203dc00b00f6041c2c885951269041e00589390b262532069c26103c1019e2c08bc7030e019c2d9409f878e080203dc00b12120a3c47d4073847e0be422b83f107de15342d985af00cf0a54033402b85e23dbc7258f37199e) (ReplayFast.packedGroup 6 0x10fe00b801b19c90b9e16587ef0f8e105428d40af815e02a473542d185ce0b4221ec1c11e35086610c853085a3036c7874053842e1074029413185a204c21e3c371030e2c4423d837b1795036e06d83c713b234c21e3c3c701b634ac2c390bd1a7214c410987a503be07ac67b40e5830e2c4423d837b2115036e06d80170b0e42f407289d91f0e3ecc219c1eb085b084c19540e593b2389206dc3c7002e161c10c853105aa1d64540878b0f0242f47c780db0f623a2c2078cb702e213e40ae8fbf040a061c716847b01ee4244072442ba17a3e3a213cc5b09f23712205cf8b028e32a21fdcf871f6614bc7d8417582e605d21e3c161078d0fbe00b801b19d10fb60f68242878f0f1c7cb8f8302e6161c2a791030bde3e742e38f9a878f0fbc4c683ed0b0e436c7cd83c71f050fbe2c3837107c3178405186f087270e4c1f043ed802e34b21aec1ed06b90f9600c8b2a854f105453b8213054e014a009c28520d605cc18d854300250f2e13c846280eb02bc03a424d82e246d2048c48d012109262bc83b2825f1054154407b80f604bc7618eab049a3aac2f990bb049104be097807b1d863aac126c24d07950f2600c8bcc856f470c165412f80f63b0c15b812f1d9a3aac1e4824984923afa1e4ceab14220f642388ebf1bfa3b2c87e914d0c7904be7668ec3025e3aac75f807b049309241e4412f856e28441f283ed1d7e398c6fe8ecb10c2320c10a812e87db398475a8ead1902106410a86db1bf50f9603d8a11056e3aac75f8dfd1d96218464183f907ca3b1c244854287cb457c8bf8329081e456c906863c87b707b406c43d78bee070a1eac1ed06d506a60d4917680ef007403b8b2a87a715e414043cf83da0f3612f861885030a5c13a837b0fde0a0418a415f89fe27940af90fe87973afc1e4c3b71bf90f1e0f682ee877b0b243c182a320c619021dbc1eb02290ece00e800a850f07b414343af83da166c30c42c186f60c5c05342b983da0854143c01d065509c65db826c84ab0734165424f842a0caa0c8c2530f0103be0fb82ee80ff07ac177407b9d7201ec0778ec300fe0ecc755824d032205cc142906b1d7e0d9c2608e0683233bcc77a8579091a02e47024175a08a412c370858302ba056c102819f029a235c2ea407f80fe03bc7638eab0bda153c2b981731d7e0d9c6fe401384da09d4005871b1026166c00c80130022157c2b0819123962b4203dcec5049e03bc03f825507663b0c2fa827100f605d41438ec30bea09c415c8b250876100c20083f5075e12f2143c28520d60b020bacc8b1daa042c702407b8bea3acc7568eaf190205d403d831b04da048c4098205050d0ae60b982b88767070403f43b18f060b2215cc285024641ac10882b884ab01fc12780ef22f60952150d04b04d9095615082cd04aa08fa127c0ef00fe3b0c1d883b31dda3b4c1278eef0e5607b47328c89048600744e98d8c87670c0403f410d886e1844919810d0d690ec67588ead0bea070c05b8e611d6a153c108857305ea37ea1d7c50700110cce0c7838284ab10cc213833303b714d425e40ef9d5603bc761807f0382076c1268ebf1d9607b41428c8320d62e9a0edc11f213e076c4eb424584a621220edcdfd04920a8c8318ec103b608141c88ebe81df01fc0778ec4823f0ca40e540ef9d5603bc1228ec30bea09c42a78ecb04aa37f4592843b03ee047a122c5f5080e0a84514832f047e0fcc26e804681df3b0c2f990bb04923aac76280ef048a09561518e6320c63b2c2678ebe848b17cc85d8249217a2c9421d83f70802460c22b8693065e193c10282851bfa41ac406825503d60362077c5f30cc2101c1488a2913da07e407782450c950e9e19e8b088727420c169439183d6077a1c4c2530f15047e1fb83f5023e0e221c6c18f05dd000e00186ac8713000c2d143838006135a1bfc0030cb10de600185de86e7000c309436b800616921b3c0030c150d7600185b886af000c3be43558006167215fc003057d0d3e0018b82866f000c1de40438006010a084c00302110cae0018b42864b000c4c9431f80061ed218ec00317550c3e0018ad48297000c0a5430d8006292a181c003139d0bee00191ec85f3000c38241478006051a17ac00313990bce001840a85e3000c40842ef80062cb213ec00304f908f6001823c85d7000c5ac425f8006097a171c003246d0b860018b1c85bf000c37d42db80061be216ac00316250b4e0018b0e8593000c40f42a380062c32142c003102909d6001854a84db000c40b400580060012135c0031601091e0018778843f000c61e4201800641da047c1e50c3901fe75c807f011e3adc7618c911db63bf400181710af209d2047c07f1d56023c0018ec304d6091c100826d0af22c34841821e84db000c76e8ee51dea084c20a8a7702e6014c3f4896f102d0806761817104da15e414282010591091e76182a31916324c1238c84848315e412042a380063b0c0b8826d0af20a141878b0d0462202c841828f23e60c5c8c742859daa01ac702426d9dba084c142823084d70a8c13582d3082a09b2169c0030af21352136cc8702e20b2420a848d04da47ca164ced100d63802151c32904d60a8c6428c6703d646a43d187ef051d0a8e246817122be103c1f1826d968e1fa400c9045236a3442135c26b1925087e1518c86811f3aac03f808f043e)) (q (ReplayFast.packedGroup 6 0xa9c05682e5017e0b0c6d9416f9b6605bc6dc414d842619c410082c902460364386816d03d2410414d826302762de41df40bf81b604846d8814d0ce2107c1a38415042609b405f8270868f0d0c1a0908a854f0d1c05682e501b60a9c6dd8db516aa05cc38183671acd0a9e1728347015a1894153434785ca02b42198daf01b6112410881571b7617cc08f834707b636e2224cd73037a36ea219cd67042620f40b88c58883f084c129842d0f161e8c0f491b5208241c40b6829b04c606943cc87ac877f1ea4535416f880e29ea056c16f05ca0074090859b0f161e8c1df841f015a42f220fccb722f60f561f68fc2878b3e742f990bb0b823e621dfc671042610b48da852f20e241040f4816d0346098c09d87a922f62ffc535416f85ca036c090816f002a036c697416f84a61e2c002816f03da0b242b990bd077e436c81143bfa36a05c4656438b81b6388a0b7c2530f4619c4177836b03be07840b7816d041a09e41318beb17de1eaa172cdad077e0b9406d812100f60f147c48b551f0e3e3c53d83f714223e341c58e1e878b2d541728f8902e63e3c5088f8d0272387a172cdad05ca0efe1c4801d0dba3e2a172c38901b60b0c1df8f870afe42f46d6838105fe3e3c20a83ad1952067c17243bf8afe42f47c18a1108d50a8615086bc875b1b5c0bd86f10dc60f141d6438981b63e121aec3f724010d364c287b2868f2c843814339886e08fa199cdad054f36d46b380dd1b7504861618120849b388c2198fa882eb0a9c0a6c1c11b7504861268db30666048406d824d1406053416f81751f5905367d08a030552103c16990631f0e1b840a68515040a455c7d8433381b6093450182d320c6160c86d83fa849b048406d824d1b620ccc19c85f303e10ce600f848a866736c400f848f04fe36ea126c0db0242006c3de87d7049a0e0428c848f03ea0d1c19c83f706be45f214fc66d1c65071e10281c6849b19c409d8f850b0604dc402884d0f461e2c00d841504fe121414f41f5891e0d320f8c5730a9d06863368e2282931b747d74137a17a3ea2090c0db083e048409b81491bc6317c1998cee829304dc09080db029106460c8921482933ebc6988fa106c2112209bc121026e036c6748db7028636c209bc12101b6107c540878b026e06840fa81f122f605246ab8d3f07aa35720f8cd4f1a7a05cc0f841f595021e8c3c081f5028645ec12681730f420daa126cfdf205a14bc0e0902e83eb45ec0fa818f242a0bbc0b9901903da3f520fac6710382116a0d0c2d321062a043d1878b0f0206842388d3d189a05c40f8c1c108a906868bd84710382119c0b884f91fae46d481041378242036c20f8a810f4645ec09b81a10292351a0d0c14303823f34802852f200504de6a18fef1f920d747f8412182422d5406d841f1422094c3d183fa8243036c20f812105a6420c09b8b5503e211c450882d321062a043d181a10bb633e429781ed1ab20d5c62841a195021e2c0d08d4083e32d5454087a31aa634f42978a111aa104de6a18a111a92176c67d412181b6107c09b81f116aa36c42478a11024207d4397824d071237241f68c6487132a045a38825081e46fc8d6424d9b86171c6f341f59b8e37946f68c6307120412090c12108e107c66d7813781b6107c18782d30f161e8c841846116aa11b42388a11026e068429781ed06d6090c0b98cdc834306840b98379236a396a0d0d031049a336a09bc2d3210611c43ad8137061e20943c585891f1a176c0c18e3502e646041b581a3034207c40fa86010ac215741df86ef08c911c6507846f881e457a236cb550b1219c42368a1108b70c3c3d1878b08de11c429781ed08b6406a238d019204605cc8da446f861e1e2c0028c13181e3f647ea817323020b241b581a3034215ec0f881f50e1511b62bf90db217a11ae2f0805e88cf32ec669852f19a9118620f8f9305a6420c18787a30f1615fc85e8a1108be176c718852f03da090c664445f9f9e401c1268cc688b705cc1b543d582e60f5222ad1b51aa50a7e10991b520e246a431a816d053d107e00f801b1361036e4ec80da8433212c05340db81b6086478940db88aa036c41a84b5136609a410c841f1a62061c1b78faf027a063c741821123d605c4657441f8432107c06d44558432036c25a8835136609a41af8db31a620dc47d78449995e02360c7808d09f1107e25a8835136609a47c340db81b608644ec8ec484d730e420f8429086a0db201dc417042200ea10cc26b09020862135c26b1a2e09ac22482191b22005441a837b0b0e2c2420a90bd1e351126135844084330864755826b84d61204224445182e247aa224c2190b0e37f475f8c8302e220f4109844888972dec3bd4427842609ea172c17105c909ae1358427089620d41bd8d2b0b0e42f469c821304f645ec69b444b8432343c213c26b084e112c41a837b08a200542c390bd1b76084c13d917b1b71114641a837b16121054129878113660dc42c390bd1f7e13e465b444b84d608646c38015000a161c3d88415089342f476644278896296c129878113660dc41af840b084d09ae10c844904d60584696426b93660dc41af8161131a36bc1358caa8897086475f444982c23b02168c31b0d9d086616880db0b0e345c00b821908790b46168844901b610fc2c390bd0b0e036c10c8f1a8893036c220c1611e1d) (q (ReplayFast.packedGroup 6 0xcd423f838b1b2e0e5617a8d62871703a4151823120c6455c631434d835e35fa196c0e9076615dc2bc90371e8e07b44108ce0850f0c04143430d82e63c32163c3b3058b15dc2bc8fe4850f03a4143821106190a1e19a82e9076609246d6410d8032007467440a9a32a02a207ac477005503a616180e9021a36b46de857901ea3642124c0d91b7207b46c8410d849203a42cd828702190ae609b800a855f15e47dd42878be2093e0f8827484930ecc09bc5791f2104362cd87a30f02007400585791f8a043430b8f1c821b07b40f78e1481d303a40868d9d01d217dc09b801d001615dc85d8f08826f04dc02d80b6826f016c07481370bee092400e80050b8242ec7b14249803a09247be81ed06ae3292124c01d0bee166c002800b0f46210c2e08573049207b4833915722e6452c8d3825907ee1a8434b824f040a29ec8789096849f2c8473c424996423de209bc01d1e0e3d847ba81371ee6284436e8f70826f00740f6824f07ae39da074c30101d210e409b82490af23c2c6d58f65003a08fc6538f7f03da0d5a124c13701d210e416487830766367c6c7823f18ae150c6d3422f8af23d72074c22f0aee03a41d98d7081d308bc2bb80e9076636a2117c28704920abc37f822e84933dec1248da4850f39ec1248d7081d30a1c13a82150b3603640748d8e845f08bc14342af9f0209246d442879b3e09247b2422f842a08bc7858dab050e3dfa117c2150af2000c13a87a50b36363c8ab8da6835f0ca4398405b8586016a0bec407035d019e1b88066823f05f408f422388020b12101c4b1022d07f62c0866483cf007c50f40fd86de03f20aec57f149d05361fc82ae826f016c09b80b7066a053421c8315062601cc03d801f1f123c541e78fb6829b3e2405b83011b6a3c547428fb905723eda09bc05b1ea904b60d991cf00be0acc2f8822f015103a60f58d6480b70cd4196915f0652261c1178283074a10e4162805b025a0bf403d82b303fe03a41af84e903760ddc0da86b10c86218420583b881d33c344ed8f1d1b2203a473540f5876e359a054c42109420b1a039c4390c22088c0398513015101860f5876280b7128402d80608183128420240a983fa1284030408b933e283a044c3950d3501d606d8f1080d3004c78640379e26004e03480db006e3e8c01b834d00d2004c03a80cd079600c4338841f07f501d601b834d00d2036c03d801f0d7610b41fd403780ea00dc1c54075869a004c01880db011204ec045807503cd022e01b808b1be9022601b81371c4901d600f815c806f022c1a680db006e02242fb80f502e603740f5883d040a01d420780c108761a4466a407587e202a41fb807481eb0d3403480db0299022606d81371f4200de01b834d02e620cc3c0874101ba07ac045801301b60de400f807b096646c453d840f07ee022407a909b1d1631ec10186911cfd00de06d8013026e0d3404583c500f603740b988331d0604943bd9045209620f48c08205033e3ecc01b82351f290f1600f837881170d3403480db011605341a6817305d61e141c4c01919ed003e058800e869b34ac06d838902e63e1400c8ca904be1e0427c8f8b142226fc7c6430d842e3e3a0f3c07b03c312cc0a18a7a826f07840f3830d078a04dc00980310276057400c81731896341c67b831b06990fee0e08fb8861b0c340b981e703c201a406d8cad0636388c0a6834d889620ca0f3c13b07f60f140b981e1002600c40ae801919ee0d9c03585771a722d5469a415d82e60dac12981e703d21e043c5882502a246040ae81b7041a06943cb834c87f707841e280db1a5e3e4c0b980690026036c711814d06f201ac33980171f520814126807a878b078403480db1f46389c0f583c50797006469943c5848632c21dfcb7b05bd0ade20a82b6871301a47c4430d80d2036c7d142e5881e0c5c2ad877a85772ca40d2417590c203620b6ca590f4504e60b881388287426c272813c80d30b0c0344137861a0cfa034c06901b63e840a180191a6101a615d801300d2036c0ba813b019a00c409b816d02e20b941c48573061a42f46fa806b1d150e26085833f1be90b9601880cd027605b40b8917b10c220845398153040a067c3bd904b046905b63388c6d168205b42b990bd196e0d1c20f41379c4632b40f5810b0b8a04da0bac2bb0026036c0ba86c505c90cce00c8d0685cb388465581eb02e21714172815282eb388c6568f9302e2457c20781750c7a3e9a172c78307890aee7c381e1871234ac00c82530f0232a40b884f91c3e07847c542a7824a1ba2126c443182907862bf8a11217a3e3409c8f8e82db07ac14282a301b241ac831820d040e20cc0aa81e102da0f2a034c2c300d2036c03d8fa1003e050e12987a322f607041fd40698286036c03d806922f6123c00f824d04fe07047e183ed196d093600f8517000a2a04207878b0f46457c1e286250a5e117a034c14301b601ec06d806901b6002c2b990bd049905d686d85731c46042c656416f86520aea09bc573026d050e00980db00f60e24247801f1a561b147c1827f028610ac2bf8f8a829b3e8c71187851d01048600e8fa0817f005469740ad882e0aa2009c2e501b6048403d80ad054e02fc0098db302de36d48d8872b1ae610ec19940139b6205340ba8db5002631620bacdb11b6a05cc0ba414d8ce2107c1a3814c817f) (ReplayFast.packedGroup 6 0x28520d3c03d034e0cd41db862704ed069e01e8335034e099c13bc6c70e59099e1c4800a834f00f450b83b283130074143403d84ce00f40b3829d011e07ac1fc8189034e26ec4c341a7811e07ac1fc8189053615cc13b4189803a166c19581891086069a14ec03d0136099c01e8167011e0a74194915f130e103c1bd82870ae615dc86d846b1ef10a760f5829b0ae60d5c86d8f7285370d9c0bc8f5484ef36747aa89bb0a8613fc172912284cf385c01ec03d03d6023c08a86470ae61fc442290db0c4e099c1fc91752296103c8af827684cf1b1c6dc403d807a0e241e7838922be261c1bd840f0652023c1338287857a0d7440c42778d8e36d201ece2702ce023c0bc827703da00f4323867d04b21fc44138845040a46b48d38169062e1a841898311081e456437b42778712002c133c57321b638aa0ffc3df06ba0d220b3c16718da023c0f58ca303fe191c1fc87f1108a0f7c8a5840f22be32c20b3cc6d03d60d9c06c816b040a059c651425b8af232e2126c48d00ed092610a8b1e80e7448403942418032312a0ffc57904b632d45088cb8824f12dc26f80ea81e303c40b2408f801a3c4c006808f024e3d4c0068caf02e207fc4f38e2503d601ac33988231f6608141268e8283ff114c121414983d60d5a093c157066a0522047c00d1e260cd403d8127001a007c19a8f53195e0fb400981711f62033c7da81ff14020014169849304c221948318685150641c406986a1030a023c7d94127824e0cd403d800d003e08e61138e24845b0494078422783d60f320a4c00d1ea605246d982270b12057a113c00d14263eba0a4c00d1e2600740a4801d001a0f3c7d88a111402002a111c3b12429085e0f591a883bf191c42241c3801a3ed20dcc5771ead049e0068f1282270a14151906b20c6034c014cf0b1eee1474653400d801a00a421c912281770d841da4029801a00a421b9122816f3ea405ac0191a71026e00c8d2280b71a3469d405783da3dca01cc2b91f0900a601486c5001900a60148e7d001a00a4891840f02c202dc7a68f891f1e0c3429e8f8d0be22c8416182e9042e448c20783a900b60a8c164857d0e92212c386809b0c6a45a408886d3033e015c2e980390bd5016e10b82a30592212c38687f7017500a60069123081e058405b822d0586016c09381b9042213fc533816100523f0c7e38fa90af2044a014c3a90276448c20784ff062e058401880b50296058409685730422194c2ad8ae70f3e0b7c0ef8341005106e67408e891d163a1450c8213069d052e1578fa281cf039c788412d818e3e9a093cf511eb239d47aa8f5b045e0afa05ac211040209c4091827501b209b4376874b208a026c820829d037202d2089c2f51c5902de00683a920c2057c16181b10cde2cda039c22b024e03ca02fc0151a1d00ae00a8d228053388c0f78fa6801b00a40e18029029600a4006802b06023ea2006c00d0053089c0148313062a0e64133400d8c4a017c00682c30652016c398807322be04b4212843107d60f9c2f380d1033213a417e400d816e00ac0068d2f0226418c1b941139f0a3e9c8b98e8080bf1894015807b047219c40ff811306520acc02f8731036a01cc8af85e10bce10942188be904460fac656819905fa0d7c27486b10f42051c1dc41138ce2189411d800d0ce207fc312802b1f0a3e8c7d38e8104c2194c08986110c76199c530423980560b0c7d541c3805636c20d9c1611e2106be0b08faa8347094c3c087a311da185a0a5c02b1e2104c61db8e228213006c13082f881d307ac06940a183d6006c130824480b717c405080b6805703a4015801300b63642065c1b9053602d613b82390575016e074805b0056004c00e83d70bee02d485d86dd1ce102d600980690422166c3c58f15231a325a054c5791f8d02562bb85791e8d01ce02f854f065216ec188402b80560ce403980951b59028615986110151025601580730be22c84163407380e600ac6c880e9016a17c40f880951afe084c1188c54812b03a4108823101b207ac6294073805617c40f883b280570c0401580e900e602546e48dc31b96364c6e381730af2000c084870d062e46cc3988d74812b00ac03980e9066a003400e809501423ca204ac09502e60ecc2bc8e910d563fa204ac01d01423f82039c02b01d201cc04a80cb1b32365c6cd82130af20e52065c0e90e620c5c0658173026207b40a9877b20d6204c14291ad0af237c2098c0e91bde09046f640cb81d2379c6f480cb1bc9025604a83b301cf15e478e4095803a02540f683b30af2039c1bc83650426397a073c42d2069025600e83b30af240cc81d83790ec6039a039c0e9012a04c403985791bd237bc3958d9a812b007404a800b0af23aa47398ea30bb23a9a04ac01d04220c0c17c859b05be09dc3c5884d218a025400582eb029615e411c81b9034606bc7a28f4b1e92194c832863108360f0a0d7c7b703da40ca098cd7f1afa35bc6c080cb842607b42bc80d8805700ac2f0812c80e70844124402b850e00ac2fa81c3036635ca015c1af050e0cd4015847f001a35e46bf8d751afa35ec6b78d810ca61a8c19b402b850e0cd40d9800d887226d4877873108721844039802b001a04c406541b3876615dc2bc8ea4835f06cc14381af1cf906ce0d9828701d20cb4109834d01d20cb410983b30aee15e481c432d865a))))) (q (q (q (ReplayFast.packedGroup 6 0x153a01ac3891c4500260048f8700123c4c87f816b20c2081401a917b17863ec2004c079006a014409f815d0012022c7c14009a1fe41840d8857f0be606b491a809d0dc203b42f080b3166e1afc1d58695097214cc2238008811705748308205036203c403d8f851f1a3e3c247841501160f8c36987e90dae211c8328f8882bb284401a413f80a201e47c28f8b1e1a15dc7c590ff02d6088c69540ed83621fb487f90610afe17cc0d6809d0dc203b2028c05121fe05ac8308205148e3c3a028c079006a04fc0ae818b00a22d5401a807b0afe28440d89061040a43fc0b581d10456022c36985cf0bca1e9a0e8c6d70da6022c11540ed8bca02cc12e849880a3057401a8b55006a05740d8906121fe08943f6805103ae03b4116857f0dae178434585b1133a16ba0c5c15d006a2d540ae813f00f23ea40c580348343153c0d089fa831715fc3388e2303d6153c4fd894f249d057609f8079006a07040ae807b03a2062a045c415011618d2115cbc31f85074600f848f0bba15dc13f8fbe8317057403d90ff02d64184102917b00de2a0433e878103da102490a8d3682bb08940ae90ff02d64184102867303621fb402881d701da11ec85b82b71c59057611290ff20c205ac102867303621fb483090ff00a2075c076847b00b20dec8458e50827f00d41158b55006a43fc0d887ed04923c6c78a816b0316325c2f281d1027e057478c422583620892124d061040a06c401a86d702f61b841bd8a111e3609ec78c422b80f23c4478b857720c2081401a843d045645ec78c422b882a183c06c860104e10896092914082ef3e3c0bb8f8c841f32ac0d4ce21138a3e5a0bfcf87011e3e820bbc31b02f205da0b2c1371f0903c60d88165024a03c20b6c3cb1f4505960b486b7056203c2064c1ad035205fc148819480e7006469540358d8e01cc7ca807300f23c3c7cf8e211f263e0c2468d2d006a01ec10780e910ae421201ac07900e63e4c01a8f0f1c423e0c696801903d6089473f8cab06ae0d547cb83f707f205fc0648f9a806b01cc7ca80731f3e01e47c9848d1c423c3c7c1803500f6083c07487a30eba4214696403580e63e0c7ce80791f2638846968cab006a00641248e7e80e701e4039807b02ca3c4c7d08e251f6a3e1c00f816d01d10596039807902ca01ec115906121fe48d4102816b051e105c15d849107fa27245a342bb8a923eaa115cf1d1e1a418491a8205089e39aa0b2c07300f20594500807b0bba3e820b2c07300f2059403d9061040a0aec1158e2d1f8e15e41db8f8e85773ea47d5841507fa3e12115c48f003e09fa0b2c0731d563c6c78e9061082a08141fe8f0c81e7388c3398f8480e708ac03c81b120c243fc102816b00e648d40798e250ce63e1a079c28f082e0b1c16e8e1f1c5e12340b2907d0222096402c80f301d60eac15d42dd882e0b7424691f305561fc465487a507210b763398f90858f388c65683631f090a3e73e86731be901ce0d887ed20c201e40398035824a01e401a828f027908ae78980791e3a3c442468e0d20c208140d88c97055639ac91a822a8557105c2b3422b9e3642241bd8bb9058d01ce163822b05560eac1588072845b43fc0d8822d0c710b5e00280171a7501e61d181b100f24402163d14100b1059620b8a5280f3015403c816481db03cc16b80ec857f12ec29683a123910a3e14784b70a56050201ac5290a66111401a423785e60c12112c125044a14843548236857b00347874127849a3642039c12700e50aee26f84b681af007415480d71655009e2588026857310fc43b8d0a85672a2c60a42af9e7e3d1c5dd8d20806f00dc782429d891a0f9214dc5330a5612da022c01500890a3e28184b70a661112145c2dd07e90a1e1e881bb224909de247827e84cf10ec20642318bea089421d828a808b017402282de842b006468b41ff882a2c220a7c371029d069e23d83f2831312c4166416f87f227a20b3cf1d1d560c7419240dd86e203f406e41438802115a089c5751e2d020618d808081bb041c58840818102311205cc36d06b102d618d86b88113002c363810c807b21848bd8e2e80530004009803d015200f4014808f016a00143f887d70652457c4c3840f06f607fa01ec029065200040098213007a15e42bb808902e201ac717408999c231e4306856e807b000410980290026023c01e8171236a20f4005878b00321fbc8af840f23e6341201ec3b30052002c00c86c5189100a60008013005215e47e385790026084c01e81710ce638ba01ec013197100a601480010016006401e817106ce340a01eccdd02e60d9c63b40298002084c118800119620374636400180023d6c00080290ae615e43638fc7007a0ebc6dd403da1b63f0a014c3b71c5a0006000915f130e142c1bd840f065200f40b3808f034e00a41178113091a47cc5e680b90fd600644f787d51a4e02241a2826f2401044e047915f081e261c1bd80291a5200641248e7b06520cd40b78189183e01ec6d5847b024a050c33f40299c3a0f2467a4001834e00f40b3808f000207ac133822f03d60cd413a82c902260d9c06c87ef0f0601ec0bc8205042a00a46d18e770d0e47ca133c01d06ae0f4c7bb4001834e00f40b3822f011e09d4136871f0fde204c70e91f3082610641ee8e1b23e6103c22c848d051e0c5418b837b0ac2157c00084cd0776) (ReplayFast.packedGroup 6 0x219a04fc67103da0334078809f16aa15fc3388d2f1f423ea400a81a0813f19c40f680cd013e03c600e859b05de0dac19587a3108606fc119906704f20a6409d82630f5225a43d9409f83da34bc0788fa48047000400380231f623e9c7e28d37025a0e0414e4023996a008c5aa8fb11f4e04bc7e140239f7a34dc0a383611f4d001e01e8007054a02840da81970046190c268865f154a36e46db86a31b79008e01e8007054a028409880231a6a00541e7402383da0a940788d3b0aea0ef2003c09f000200f40938007014236dc000803d024e001c050809f1b7207b41918dbd0d46065c67484d105de197c2cc8aa5004646bc0388980813f000401e8127000e028404f8faf000200f409380070142027c7d881ed0c5e065c69886d500ba197c4c08aa5235e01c204fc001007a049c00380a102b207b404f8d35002a0f3204fc159000200f4093800103da03c40038d3b013e33da0acc001007a049c00380a102633ef469b8015031e218417740078b0e12d44d9818706de04c46dc8db31b6e33a426881ed0846001c0aa82590f061a7429885f31b7504c625a818713660d7c0988faf1a623ec436a913503da270a098c4b5030e26cc1af883506f604c40f681591a6a0054022832b06d6067c102816282b312d40c389b306be04c40f68587028e030c69c86470a6104c669b81471f79049e62c8127195e04c4322800a829b05540c78c4a826332e42ba8131000a00540508c4e82631f243f883c71965049e25a8187196a31646598c4b03da03c600a838c80ff15fc1f0403d807a01fc75f4087802a344203fc03d1b5a00f4000807f01e23e143de87d7010e45ec7c840f1807a01fc0008f8d01e23e1c7c287bd0fae021c1618f9081e33e140fa80f10ae642f409b40f180361ef43e487f101e23f6c2ed8e3881e31af414f407f800200f403f80f1011e3e1a078c7bd0b0a275c2988f8e80ff00f403f8f87000220141618f9101420c947c540a19622019c2f285e10b861e9a03fc58500021ef47c685311f1e07047c88945046d00f6078807f000200f405040bd94020b2a050c07b04fa1f5c00d917b0142021c1138e2e81433eac0508e2280ff000401e812700f500f605e803d026203746fe805f0cee01fa098c0bd00023b2c0f6861900be296205ec03d0002049c047c5f1147102264e2831b02f2468418d856106fe1ccc05e403d8002022401e808f1d8a00046fe81eb0b0a275c76680e50d32017c177408f811200f4765805f079d00f6093808f04fa1fc409881eb0b0a275c01e819b1c5904c609d85fb100a1e8c00d83570656034c0988a55145a3f1a098c27d109e1f2400d91c1082a09fc8d08209070a0df423e8319148a454a093c8050f461e044308616811f38940508a551f690226641801b044e31b2043c38102b101de10d8168800300047878001001a022479180871e520584790848d0af201dc6c940898002022404781310af2049a098c08700023c72044c0010365012e2588088800300047c18001009636ba081cbbb0e520fa2025c0870002012c51183b31f25027e0f581df02dd02262f8828b14d1012e0008d2d0002022400a83cf1f36161408183710bc2012c05185cf09f615ac0bd8331013d040e00a898d00fe3882044c001195634b400a825f0f0206a2000c0011b5a00340b0817f010e0004044816102ca09347c240898002021c7c84001810e00040b08dbd020636c2000c161010e055c0988001003a02241e78573027f275c09641319a5e00540d141038af20222059c283020502be1b889b2810f021c7c1800d010e3e1c6d681611f0a00748bd8f8d015e3e248af8e1f081e19aa057d17b1f1a3e146548f0d003a21cc1ab408781663c3c0068f131b221104788801d192e3834002859b05b645ec3f887a30e763c648ba913b03de0fe42078205010e0d5405740b3826202cc6d78e210c4e3e4a059c13f1ace388c00e83cf016504fe0ab813f1b6200040448b550e0504fe113801d017d04c60b08daf1a5a005452a83cf1f3503ce00a8d3081e3361c6b383ef044d02ce0ab800101122d542b9857713ae3ef203ec07d1a560024001807d016601e47c2801921fe05ac2fa8b2103223e2a05dcf8503123afa059c07d1e1902764d4823e80fb000c03e90ff02d641841028079001217d459080f3013a19cc67b409d8032094c195878103d64854714407d800648d404e9061040a002473582151c1a0b4c3a48a590f4644ec64b8f1900fa2822001c009000617dc059833501e201ec0f885dc800702cc19a8131045a01ec00190ff03621e9c0ec906103620cd40b280bb004b15f459085cf004a1742098c0b3066a000c0b281b120c20a54078807b01773e442498f8b017634aa001d0ff02d64184102800301660cd40048131045a01ec09f86ff0ce6285c0ba413f85d219cc36c821e826343fc0b59061040a06c400180b3066a0a5433980f100f638bc1788e28800704c405983350362418414a8205045a01ec4ed81e30f4a000c78e413181660cd4830820501e201ec4ed81e30f4a025416440b380f23e14059807920c2002437f820521fe05ac7888bc31f4d03ae09280ea816701e47c290ff02d6418410280b317860272059c0b300f23e9a076c2611d9502ce8bd80791f0a027403c82e900f204c204ec0791e2100263638008811711ec0a6405193f6)) (q (ReplayFast.packedGroup 6 0xcd4508803c815b00dc0568f110b0a3c6c1ce8042815b28b47884037815a02bc04e8001006d02be0008eff1e1a02b403a838103823c642138f1a815b027478980af015902ee00e8f10815f3c341ce8045010e1172056cf1101570e0400e82971e3902a61cf85e10b0a03542b7847512ba0db44ff81fc813b0af404e858521ee2bdc0008eff1e363c341ce80ac80cf1784033409d80023c3405485f5164200f478885f5013902a6055803d01523bfa055ceff1e2202ac508801d1e3602b678c8e0d03de10b2055c0e701533c4412b8f1b1e323834109913b039a1e8a051cdaf18b203fc6da40a1867e0d1c4de833d12cd027e50c8e80812b02a47d440919c5215d4717407f9d1a15d4743404585be412c1699083078d010e0028530800f096c65640018002001c7864001800e00046c8403d80ee3c42000c07f008a00040038091007a1bfc788801d0702166c16f87a32096383464b8d171e32010c18581c72275024603f80450002001c01e8f1107fe0e0400e82df209639ac0ce8f1a807b01fc00080071e22007478b82d50faa00f468b407f8b0a0114048807f0962416456f922d073e04741b79219033101fe0228007057201fc04f808700150246022807f013e0254048409f811e028204ac5850962416456f839f04060dbc0688133059e043a048c07f0002001c15c8a590596021e0898f1c80ff0b0c02240778aee3c5a022c00700fe021c0488c9d1a3a00041c0801d000e0b5402283070faa067c7a0803d1e8601dc590409180020e0400e800701220a5c6908ca1008a0c1c7a28b21033e01da048c2d50faa0cd415780950695021e000807f0702007419a800705fe0b543ea8087193a34740228307007a067c7a083ad1e85021e000807f003a0b7c82580070d7a10f203fc00700fe3c44003839d000e3c4c0008a591086001400080070b0a383478e85311e36275c0508f1902de3c5a03fc001000e45ec03f8f351a3600547098f3b0cda070479e407f80fe001c1ce407f800e3c4c00080071c1a45ec03f8eab1e3202bc33680c31e3501fe78c81ef0cc501c669a85751a7500f61c08bba805b006c043402587de361a008cfa9213e3e9a003c007002236b2011c4170289004600080070022008c01286ff1f0e427c8bd8137070200740168381012100b60ff8fe8804b00040118011000e00f4012823f080e0b342078a7b08f60b1439b40258002008c008800722f632a47c382c507020074012834b1fc900961c0802c80470044003803d019a02ec0088007004600945158f84804b00f40038011004628447c2857d06e207ec0c38b1109460e3c137819905fa0cc423a828d004a18e42e180a2804b08843e2821d032a06ac2f28024804700440038023145a3e12011c00700463e147c385850002001c1738f8e8047008c00380399f2215d47c540238022001c52a8f84802300440118007000204dc12a40338bc60662008c023002200f400089f32361008e01e8011000e008c03880a1006600e2038c007007a00440118f911f1a3e147c586a3096216142ba835b1c3e34ac1af84ca806700546954023854a3e12008c001000e004401180331fba15e412a4033804600040088381000e00cc59085f9195202b473e80ab033e0cd40b2801d1f2234ac246805d0fa500ce1c08ca91f1600b60818d2a8047001c7c3802316aa00040088007195205dc5aa857f00020e0400e89671f1e3e2473e86bd0bc201fc110917f0f8234ac1af9179032a1c8c35f8b232269008e0038f87000e000400881c11f163e3c2bb82a08023001c01e8011004602847c24023815e3e12008c0071f1600b40118007000200447c68f891a5601740c7819722f206d470f807103ee25c2008cf910aea0044005402d800e32a2011c007007a00046548f871f163e1441a89b301860dec1af8f8f1a56470400a805d031e1f04391802c800f001c011803322f60cec086800a8067001c019803d004606246d840338046359c0038023000200cc51c8db0806707ac2f785ed1b7604546d98db101ca0c8a011c0070002008c0448032813b0e0406b40898702007404e4033800e008c01e80330001014633085f10c360a4457540338be20624697801514b2093a011c001000e008c19a859b22f602f400e82df20961af400585730af2275c7e3402380a20224019800100a202240038fa1195a3eac2b982e90046005434640238bf6296416f8023109a412c7d1809f13ae3ea204fc41523820b048d04089800e0004044809f002a34c42c289d7024d004613a87c70e3e0042093c58505ce005469c409f8002001c00580898112005469880150ae6275c04f40f19f8e15d47df409f9a7634e42ba80e51a69022611c82df20960b4c84180050ae614c44eb8fc70aea0f1c7df4051800e01440448033817e002a008c179063600440198c4481132954003405194aa15cc33885fb00a1008e16f904b14b220943c08088800f027c00080f1007a008c00381ed003a033412a859b05de0dac19585790f4604ec0df82330552419c2078279053246c40934007800203c401180070586166c09682ca81e3001c00080f1000e3e9a011c023013f001c6dc8db1079e0064674402380460004003803d013e07b406680f1003a166c177836b06561e8c0df823320ce0a6413c813b076615e4093cc0908c503c6697801514b2) (ReplayFast.packedGroup 6 0xf601e81d3228500a60438eff010e010c0438f51007e021c02281c1005101162b982c31e9e3d4c02e90bd1eb500fe0438f4c802b00dc073805f00fe3bfa008c01500ce004401b80e700be0784031401180ce004402f8015010e07047a880291eb63d3c02e802185863d4a008c031002a019c0038087008600840b880d71f5607ac036861f0486016404a80110d021cb41ff86050241005603380ab010e00dc046800702c200c42b9837115be00fc2d985d7002a36cc6d78db5025e20941684015808a03946968f97002a0de2022c03116220dec003804501e600540978d33138233da022c031000e01141838fac811b058401880071e9e3674588837106f600fc01583071ea9019e03880ab006e021c7a6800702e236b46958015066a02b4018857306e216cc01f85d700ce3e22043c07f00010166092800702e220845398153040a067c3bd8059209608d4511407182ca01c478680131e9a01fe91a800280e30594000803700263d32033c0070636001407c4043845e3d4201ecbb921be450a01ccfe100da40d2018c03102c202f401c80671e9d00e605e8007008600f4043807102e200e40638015011900e605e8043007a001c0438171012200c403f8af7007201ac078407f80621abc23d80bd008600f4003808702e202442c6804f0c0a01fc05f812b024d010e05e80310ae6036c69182c3217a3d4c7ad80430056005c0ae8d9c807302f4018803901b63d32063c0bd00620c8c06d8d9c817b01e4018403d9eba15d47ab4031807a00c4381815f00fa02f201ec03d037200f47a840318062000201ec2e9002600f2045cd4b001a355203ac37108020bf2011c573004501a60c383710115001e03a800700be01d4034800680bf004c06d805f1e21019e5128132800f001c0338cb9195e05842ba8cab19660dc48808c4b028e3162053c1f70c0a481433c84be811b0c3c3c08087242a0dac71481eb0071019e00380750ae632e42ba8c9719660dc406e806718da440456f8cb5078207dc012836a80f301e40004075994601d403e8caa81070024006807d1f2501de2fb814307e1018e0048efe80c3008410a848a80bf004c0108bc1027600dc01881c11e36084c10080d9024609b482280cb2081008619a85790042004c030813300be00f40098a111e3200dc5aa86c51c1a3c6c09a8f1480c300840098335007a0184010801307363c4a030c021002615cc0308063026e436c5aa8f191c1a3c6c1fc80a680c700840308013164238342f980fa80c3004c03b405d868e10541d382ac8043008400c85791a750086010805d0af201847a581eb0486338a030c5790ae60cd44eb80e7018e0fb465c405d8ae615e470a8e5f13ae01841218c78804315e478e842d066a07ac06b400f835e0cd4073800f00520592007c5730386275c00780211cae40cc66f8fe102e20fb41a18604804300340b980631fce38ec65f81f70c0a0d0c121400f801e047c194816302c23eac0148f90801f38bc1948163197205c40418161004240946af801905be1c6c0468ea7001e01743628dee811b0ca404640219972020c1948021011b046c2354083811a06f4194816302e2008404188331fcd020e194878104a613fc0b08def003a4092010c32902c605c4010846f0c790086006832902c639548158cd91d4207dc0b880b1048648143bd87810e361d04007808300423552046c32902c600340b0808d202a3954814902b19b217040b8874e811b0ca40b18161011a394c8138cd702724092046c32902c613fc69d8cb91f8202346de416389fe00da031c16302d2058c0098e2f02e6018c151886305921e0c1258207041a09d42cd815302a207a40ee81b70d06069409d8b2882d3004c50b416386f205cc41987810b361fbc8358785066a004c00f883d00f6081419a82850af20d0c7da8a1905661cb207dcf1b082a084c53b852501f6325a0aec4811d71056600f85771315051e00a8044828b0e7c2569216826f004c78a41339e1e004c7cf41318e220d6a07cc8270abd03860708d85002a3432053c415147e03e487987e9062e0dec42380a680a710748d9878d00a61e2418b837b043104be3e387ef078d044e246811280a30b3411f840700a2055c0e58a29065e1b0c02340c59c1e3c7c64c8e6d018a3c92071cb250876099c02080e3024a4742093c57313ae45ec078411d9b9236fc0298d7480b30ea402c4115827a14cc0a0404f8b0a02ac35791010d82136c02782be8227124476140eb84ca0a4c075410f9a76005c76740ab8746440435780ab054d04361998e8081ab29fc5288c4101a9041610882aa80971604025410384220b82072c1611c41035e71785791c45034615383d12249033625886ae818702bc00540ad815a3e0a05fcfc50aea3ef205ecf990aee3e4a046c361011902ee8b58faa80df01bc0f38ec2815f043405f8db0815b05847c2405f801a05fa012c05f004902ae29d8286813b15fc510409b81363d4202fc01b00bd01f603e80008007000c00040758d8e0002004c009000100de6c8809d1e26000477f80371e1e058403a80ab142200f405640ab82c23c440b080e701760a0478e4075806e3c3c0558075076615dc0558f17015e2d5423540af9e2e345c78a8f0d16aa325c78d81f3208a0412055c0ab01ce02b605d800a8157110401bc09d1e2600dc05680ab04aa))) (q (q (ReplayFast.packedGroup 6 0xbf423482cd0a06023c0088671097a005426e8a2880371ae47af4015802219c4203800d059a076c0244011880e0054008801b0006000400683d9019201f47238f331fea40047e88ccb0116007e00c8148803743dc0c480fd003600442f88407059a0fc41a884a506a6000417e84a90569006e0088407164a000a008c0111eba0056008801b003e00cc00a401b803e00540e2840714f63b0c00d800e803f2764508840714f617c400682cd07e2021403d847b094e014410584a9056a2c940018f51003e29247b48d251c320564781405193b2101c17e808514221364166850914f6129c15a8b2500060d7c23d8f5100de010a008d17b02ae0034008803d0f4a01447c880691e3a1c343c18171236a358427c82e32072006406e902680d331e46718217194101460288407164a001416b872100e201ac0348e3a80e3356c77a801903124072035c06b18f232843c28c7e80d71c343c1918d042237e44e28e7280d3101c5928cbf1d2226647f0406790be00ac52f8154803f007c4f84007800e0e1a02ec00704a9016e00383b680b3001c0854057800e04a2029c00705f5012e00380d8808b001c1284043800e1c02020c007054500b6003858106e22b7c880802c807f001c1ed403d800e0b22005c0070136002a01dc007091500e600381748067001c1d94031800e030a017c00704d900b6070800a805741ac014c0070509009e00382748047001c1234021800e177200ac001000e002c00a89d913de368200ac013006d003e00580078042005419a8031000e00341cd8a22800f00240038015001e39d40108f4f001a3d4c018822f14223d645aa846b1eb63d547a684190132385a010c07d002a001c1178021000e00540078e75045e07040508f5a802b008c03c80148047020c00ac027002a05840038f4f000e003c0188029005639d40118f530962061a015c0071d7100a60038f4d000e003c73a80070052297477f825f0f460c7c5b0800700623d6484f8f5a80530b7c002904b0fe2001c018814f078e3d4a013c0071ea2001c018802b0202367200acf51000f0054013801301ae001c00a80310202359a003c015001e37d40138013000e00540188e2f0052387c08488231bfa012c4304029802a05847108e250076387a00ac015004f009c073805f1e19009e01b81010061005600a800f005a004c013800702e23a0c74680291d1228b4745806b1cf900b60168007016200540b885731f0e04ac3aa8f8f13ae3e32016c82b000d00a61fc80a6804f004c00a8a01000e05c40078573013e04ac05880950eaa04fa00ac015000e05c4009800f0ae620f4419806d04221dfc8318e8d1d16027c07480271cc50056018800d1f06001c0b88013001e0ffc00a80290af23a447f48a8700a600e2014c00f0062001c7478fdb150e014c7ea4015806200347c183ff000e05c4007857306e22b7c8808b11012e0dec03a811d062e00b452b401182663d3a007c0330062003c1bb8375005e00f400a8029002201ec022801f001207047a78f5b04ee3d4a01ec6df085201da019c03f005f00a406b800700ae00a4008806f01ce090c0f58164802b00c4007837506ee02cc17b85a8801f00c40078a11010e00a4008807b00de005401880070026385c01781791ea23d540e7803c805f0dac0fb8f58801f00cc043802900220bf418b8007008601bc0738171001e0efc511400f806600a40738007010e010c0b8803100b60044037807b05fa15cc0069195001e00bc06b8329064e033c500818d01ee061405981130b6a13ac4ee4033808200cc02bc029010e010a020c03307ee00a4008804100ae021c03d81831ea5015e0148033008b021c7a84041873600c201ec01f1c2e03bc7ac4033800e00c401485730a9e00f42fb85f10bea100c20086cd006605c409681650b8e0252019c031006e0104019403d807a00fe009801580520054786403d8052004403d83f7006215cc01e86cd007e00a40088007006215cc0738a01025a05c42f08a8107260b7c1b5814b0f162094089904b03ee02040078e46807f00a400f8a0101ae04b47d5836900e100f62b980310052004403d83f7000e44242da818d007a0e0c8b7801f0f021fbc05d8a00807b00a4073402f8706001a014c03102020044018802906e207ec04b842901ea01d2014c029002200c42b9803f06b20d6c098838f0a66167c26e8161178e17840244029805200440188573005e00fc1ac835b007a42ea01fc371006100f60188573085e282a017c0310ae612bc2fb826b23060fcc134839f071e00bc19085b68053036c4ec802903aa002477f8f5301b600c42b98371013a385c0348f588053064c16c89d900120604014803d006215cc88083a30b5613f42a7403d93b2036c008800901c200dc255818d000e0bbc129878102a244b400480db0062001c01f8a1100ae1e6a014c1870061004601e8029000e021c0a2801102d605e40b88f55007f00c42b985e10ade15b4054847501710046008818d007a00a402280870062016401f8d9c80b300440c6803d02a21e0404380590056094a02cc011031a00f40148031007f00fc1028b1106e2061c1c784a302321f1417e827308e501160558028807f1144003403d805202ac01b4029802200a401b80e7007a03ac0e440298052001c0b88011031a45bc3bd904502b6067c3c08253015e) (ReplayFast.packedGroup 5 0x14c0058003008e00041cd80110046218402e805b0b020dc456f8045004a00fc12283ed01da006a02dce23005b01646564011805a0042029c003008e0004029400b8006011c000800b00a73d34010ce1f19523e3400ac17100a9002e0238101008615f400581010006011c000839b1eb20084029909b2242049489b828900ca045c0c985b48007003400a8002808f011c0398371220200da00ac23100fa00547c140219eb200847a681ed00b601447aa81791945016e59083eb01aa14fa010c1011ea2008403d405380d601ea025c17100a101160348c8312b20112021c00b0026038c0258069008632da025c001007e02dc1ea403f82e201b42e38060807333dc625806d1a71008e62c8171000236e402a8d668017002c03e8015801a3c3c02d800b802a002c03a82110002008c25880390099008e00080db0422008c7e2803f1e39008e06d82110096008c78e404b80a6012a011c0531d55006e8fd8fc6802b002c77f802d10be008c0f6801a8017002c0068f4f001a3c3c03a8211002a3882005c00b00ea00041088039009101d603a807d1cea39ac63d80591be901d60068e7e80e7003477f80491e1d01c601590b880d72974022404d8d5e00da025c04d009501a60008cb480c30004715405b801a016c710405384c2014a02acbad0051014658d802880933c440308f0c808f0ffc0014043842600fa00dc0011eb100560f5804a80233d4402e8d9c800300040478f85000200541af808f059a00cc23d8042800300541af808f047e103c2f884070002004400d809b006a0434108801f1e222104656401f842a20ac120401b834e010c7a88e811c46040c6564011802a023c11f80110ce217c421a8429059a0bb40dd84bd01a200c2000c08f080e003403e8003000203247108f0f1f2e3e4c655801f1a59005611f8407059a0bf4281801b0006000400a80c90182024c25481b100a9006e11f840705fa11a418b82cd0a0611ec047840f002217c4006801b089a0124197804709ba030490e862100f601bc24181e503f20b3c11480a502220144069826110b9014635c8f82809308fc1668503080e0bf4234800d00361134047840f002219c42f8817d012608ec2549125006e01247c28f830112028a024c00d080e00dc04780af05fa0c5c11f840f00a1006e11f840705fa11a418b82cd0a06023c20785f1001a2c9400a80c1020e011c254832f009200cc00d80c51f0632a407f8f88809301240348037072e0154088819f0a7239aa034c051006a0f04208810c80a3001416d87c920d60c241074049813601247a78ca301fe3d52024cc951e0e02d4781403380e63e1200ac23f080e)) (q (ReplayFast.packedGroup 4 0x1bc00a801300060064246801f0072341c0de80170022001c1bd8b72802b00c4006c161000e000c00a80010012002c00d800d03d6007401e80590f06053200ec0010012002c00d800d00b232ca00dc01b18d9000e000800900063e1c0f5800b009632ba00dc0010012002c67b80571c5100360008009001634ac65480571f15002e007809b001a009c0058f5702c204bc003401780020a9c29a852d096e04f200ac041005e420c82583c6802300040a0829b022900360008f52801716240338f4c800f00040048f4f1e1e32ac0b880111f05000e712800180160034013800300023e340388e1e8007001c187800280170054006818f1a56000e6258007000600340b8800f003a01640288e23011e2182003c007001613440068007007a1e0c6d6815500022182006c037000f00540068d17000e27640668166800f003468b80071e21003600180170076003200bc01b0002000c00a8013021e01bc880835f007a1e94010818f002e08f476540219a56149c8338d368037000400180cd00860082006c00b001a26340008f9b00e2388200ac00b1e2e000c0058d3500023ef400a81711965000e001800b1dfe217c0008f59005642e470b40158016015401480df1c5100463df80508017000c023800d00163d3c000800d1956388400a8f9a8017) (q (ReplayFast.packedGroup 2 0x3c748ba805f22f63c9a003c001000e000c7868049006e383402f804d192e11ec02781051cd5000e000800d0012002c0018173007a1e0c007883300660012007c03d001a00d4002400380020034004800b0026003c0b680031a7600647d54003800200240068033001600d4016800100120034019800b006a) (ReplayFast.packedGroup 1 0x200140018f12800b00040028003000e018a002c00100060bfc031803708823c447069123042a103c00283d30fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31879 : (runProg 6 (evenMask 217) (s31879,get4 s31879 0) p31879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31879 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7786,(R u1 Z13 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5140,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u98 Z2164 98),(R (R Z6484 u21 21) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2962,(R Z7193 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R u32 Z1532 32),Z5357,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,(R (R Z6779 u68 68) u82 82),Z2306,Z2306⟩,⟨Z3125,(R (R Z7335 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z692,Z4347,Z692,Z692⟩,⟨Z1770,Z5759,Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R (R Z6914 u70 70) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R Z7490 u82 82) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z4811,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1990,Z6150,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7067,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3495,Z7632,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z249,Z3793,Z7810,Z249⟩,⟨Z1403,Z5184,Z1403,Z1403⟩,⟨Z2212,Z6573,Z2212,Z2212⟩,⟨(R Z2997 u114 114),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,⟨(R u32 Z1577 32),Z5439,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R (R Z6805 u68 68) u82 82),Z2328,Z2328⟩,⟨Z3158,Z7382,Z3158,Z3158⟩⟩,⟨⟨Z748,Z4527,Z748,Z748⟩,⟨Z1843,Z5867,Z1843,Z1843⟩,⟨(R u48 Z2462 48),(R (R Z6958 u70 70) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,(R (R Z7514 u82 82) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1154,Z4939,Z1154,Z1154⟩,⟨Z2018,(R (R Z6246 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2768,Z7099,Z2768,Z2768⟩,⟨Z3559,(R (R Z7660 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z320,Z3847,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5224,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,Z6684,Z2234,Z2234⟩,⟨Z3035,(R Z7259 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z591,Z4131,Z591,Z591⟩,⟨(R u32 Z1631 32),Z5483,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2347,(R Z6848 u68 68),Z2347,Z2347⟩,⟨Z3194,(R (R Z7425 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4667,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1887,(R (R (R Z5983 u21 21) u68 68) u85 85),Z1887,Z1887⟩,⟨(R u112 Z2484 112),(R (R Z6989 u70 70) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3418,(R Z7546 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2822 119),(R Z7120 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3642,(R (R Z7681 u21 21) u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z365,Z3868,Z365,Z365⟩,⟨Z1485,Z5265,Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R Z6742 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,(R Z7293 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z638,Z4263,Z638,Z638⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6877 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u119 Z3248 119),Z7454,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z967,Z4757,Z967,Z967⟩,⟨Z1934,(R Z6076 u70 70),Z1934,Z1934⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7036 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3451,(R Z7582 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5091,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 Z2867 119),Z7151,(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3677,(R Z7722 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3759,Z7795,Z159⟩,⟨Z1364,Z5144,Z1364,Z1364⟩,⟨(R u98 Z2176 98),(R (R Z6491 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7200 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3991,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z5414,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,(R Z6786 u68 68),Z2310,Z2310⟩,⟨Z3133,(R (R Z7340 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z707,Z4363,Z707,Z707⟩,⟨(R (R Z1789 u3 3) u51 51),Z5807,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),(R Z6924 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,(R Z7496 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z1040 u68 68),Z4903,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1999,(R Z6174 u74 74),Z1999,Z1999⟩,⟨Z2734,Z7073,Z2734,Z2734⟩,⟨Z3503,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z263,Z3806,Z7826,Z263⟩,⟨(R Z1408 u89 89),Z5192,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2219,Z6584,Z2219,Z2219⟩,⟨Z3006,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4075,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z5454,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z2334,Z2334⟩,⟨Z3166,Z7397,Z3166,Z3166⟩⟩,⟨⟨Z768,Z4547,Z768,Z768⟩,⟨(R u98 Z1847 98),Z5872,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2472 112),(R Z6970 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3380,(R (R Z7521 u82 82) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z1180,Z4957,Z1180,Z1180⟩,⟨(R u119 Z2022 119),Z6282,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2775,Z7105,Z2775,Z2775⟩,⟨Z3589,(R (R Z7665 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u96 Z1445 96),Z5240,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R (R Z6713 u68 68) u70 70),Z2238,Z2238⟩,⟨(R Z3046 u115 115),(R Z7265 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z616 u68 68),Z4155,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1638 32),Z5501,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),(R Z6854 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3205,(R (R Z7429 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4701,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1894,(R Z6026 u68 68),Z1894,Z1894⟩,⟨(R u49 Z2501 49),(R Z7006 u70 70),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3427,(R Z7565 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1229 96),Z5065,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6370 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2829 119),(R Z7126 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z3651,(R Z7697 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z375,Z3874,Z375,Z375⟩,⟨(R (R Z1513 u85 85) u89 89),Z5280,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3100,Z7304,Z3100,Z3100⟩⟩,⟨⟨(R Z644 u9 9),Z4287,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1656 96),Z5695,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6889 u21 21) u70 70) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7462,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4773,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1950 u34 34),(R Z6092 u70 70),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2674,(R (R Z7042 u74 74) u89 89),Z2674,Z2674⟩,⟨Z3456,Z7600,Z3456,Z3456⟩⟩,⟨⟨Z1312,Z5101,Z1312,Z1312⟩,⟨Z2115,(R (R Z6460 u21 21) u85 85),Z2115,Z2115⟩,⟨Z2878,Z7162,Z2878,Z2878⟩,⟨Z3699,(R Z7732 u89 89),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3763,Z7800,(R (R Z164 u2 2) u3 3)⟩,⟨Z1374,Z5152,Z1374,Z1374⟩,⟨Z2192,(R Z6502 u89 89),Z2192,Z2192⟩,⟨Z2982,(R (R Z7206 u74 74) u82 82),Z2982,Z2982⟩⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,⟨(R u96 Z1558 96),Z5431,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6791 u68 68),Z2314,Z2314⟩,⟨Z3143,(R Z7352 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z724,Z4423,Z724,Z724⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5815,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),(R (R Z6935 u70 70) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3333,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z1119 u21 21),Z4910,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2007,(R (R Z6190 u74 74) u89 89),Z2007,Z2007⟩,⟨Z2749,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2749,Z2749⟩,⟨Z3528,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z300,Z3826,Z7840,Z300⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨Z2226,Z6602,Z2226,Z2226⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7239 u74 74) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4091,Z567,Z567⟩,⟨(R u96 Z1604 96),Z5463,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2339,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2339,Z2339⟩,⟨Z3179,(R Z7404 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z774,Z4583,Z774,Z774⟩,⟨(R u98 Z1858 98),Z5951,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2476 112),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3393,(R Z7536 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u119 Z1193 119),Z4979,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z6314,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2782 u114 114),(R (R Z7110 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3613,(R (R Z7670 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3858,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5253,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R (R Z6729 u68 68) u70 70),Z2242,Z2242⟩,⟨Z3052,(R Z7270 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z621,Z4203,Z621,Z621⟩,⟨(R u96 Z1644 96),Z5508,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6858 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3210,(R Z7435 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4723,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1905,(R (R Z6036 u70 70) u74 74),Z1905,Z1905⟩,⟨Z2628,(R Z7013 u70 70),Z2628,Z2628⟩,⟨Z3434,(R (R Z7570 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1238 96),Z5069,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z6398 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7140,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3661,(R Z7704 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3878,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5303,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6756 u68 68) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R Z7315 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4307,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5733,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2403 48),(R (R Z6902 u70 70) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7473,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z992,Z4800,Z992,Z992⟩,⟨(R u98 Z1956 98),(R Z6102 u74 74),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7055,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3463,Z7618,Z3463,Z3463⟩⟩,⟨⟨Z1322,Z5116,Z1322,Z1322⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6464 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),Z7172,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3706,Z7773,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3769,Z7805,(R u1 Z201 1)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨Z2205,(R Z6524 u89 89),Z2205,Z2205⟩,⟨Z2991,(R Z7218 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4043,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5435,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,(R (R (R Z6795 u68 68) u82 82) u89 89),Z2318,Z2318⟩,⟨Z3154,Z7372,Z3154,Z3154⟩⟩,⟨⟨Z738,Z4451,Z738,Z738⟩,⟨Z1827,Z5853,Z1827,Z1827⟩,⟨(R u48 Z2457 48),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4924,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2014,(R Z6214 u74 74),Z2014,Z2014⟩,⟨(R Z2759 u50 50),(R Z7093 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3540,(R (R Z7655 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z310,Z3830,Z7848,Z310⟩,⟨(R u32 Z1424 32),Z5213,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,⟨Z3028,(R (R Z7246 u74 74) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z586,Z4111,Z586,Z586⟩,⟨(R u96 Z1608 96),Z5469,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2343,Z2343⟩,⟨Z3184,(R (R Z7411 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4615,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1879,(R (R Z5963 u68 68) u74 74),Z1879,Z1879⟩,⟨(R u112 Z2480 112),(R (R (R Z6980 u21 21) u70 70) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3399,(R Z7541 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1206 32),Z5056,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z6332,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2815 119),(R (R Z7115 u21 21) u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3617,(R (R Z7676 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3862,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1466,Z5261,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3073,(R Z7284 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z628,Z4243,Z628,Z628⟩,⟨(R u96 Z1648 96),Z5592,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6868 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3233 u55 55),(R Z7441 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z958 u51 51),Z4742,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6056 u21 21) u70 70) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2648,(R Z7025 u70 70),Z2648,Z2648⟩,⟨Z3445,(R (R Z7575 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1245 96),Z5075,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R (R Z6404 u21 21) u85 85),Z2083,Z2083⟩,⟨(R Z2861 u55 55),Z7146,(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3671,(R Z7709 u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z3882,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1521 32),Z5314,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z6763 u68 68) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3113,Z7327,Z3113,Z3113⟩⟩,⟨⟨Z677,Z4331,Z677,Z677⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5745,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u48 Z2407 48),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩,⟨⟨Z1005,Z4807,Z1005,Z1005⟩,⟨(R Z1974 u70 70),(R (R Z6123 u21 21) u85 85),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u49 Z2698 49),Z7062,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3488,Z7624,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5127,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2146,(R (R Z6474 u21 21) u85 85),Z2146,Z2146⟩,⟨(R Z2942 u89 89),(R Z7187 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3716,Z7777,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7788,(R u1 Z14 1)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5141,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u98 Z2167 98),(R (R Z6486 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2965,(R Z7195 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3975,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5368,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,(R (R (R Z6781 u21 21) u68 68) u85 85),Z2307,Z2307⟩,⟨(R Z3127 u57 57),(R (R Z7336 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z694,Z4351,Z694,Z694⟩,⟨(R Z1786 u51 51),Z5784,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2428 112),(R (R Z6915 u70 70) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3323,(R Z7492 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z1037 u82 82),Z4812,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1992,Z6158,Z1992,Z1992⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7068 u82 82),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3496,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z251,Z3794,Z7815,Z251⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2214,Z6574,Z2214,Z2214⟩,⟨(R Z2998 u114 114),(R (R (R Z7230 u21 21) u74 74) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,⟨(R u32 Z1578 32),Z5440,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2330,Z2330⟩,⟨Z3163,Z7387,Z3163,Z3163⟩⟩,⟨⟨Z749,Z4535,Z749,Z749⟩,⟨(R Z1844 u34 34),Z5869,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u48 Z2466 48),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,(R (R Z7515 u82 82) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1165,Z4940,Z1165,Z1165⟩,⟨(R u119 Z2019 119),(R (R Z6248 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2769,Z7101,Z2769,Z2769⟩,⟨Z3560,(R (R Z7661 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3848,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),Z5230,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,Z6686,Z2235,Z2235⟩,⟨Z3037,(R Z7260 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4135,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1632 32),Z5491,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z6849 u68 68),Z2348,Z2348⟩,⟨Z3201,(R (R Z7426 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4683,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1891,(R (R (R Z5984 u21 21) u68 68) u85 85),Z1891,Z1891⟩,⟨(R u112 Z2485 112),(R Z7001 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3420,(R Z7547 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1218 32),Z5062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2823 119),(R Z7122 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3644,(R (R Z7685 u21 21) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z366,Z3870,Z366,Z366⟩,⟨(R Z1490 u21 21),Z5266,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),(R Z6745 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,(R (R Z7295 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R Z639 u9 9),Z4271,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1653 96),Z5652,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6883 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u119 Z3251 119),Z7456,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4763,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1945 u34 34),(R Z6082 u70 70),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2671,(R (R Z7039 u74 74) u82 82),Z2671,Z2671⟩,⟨Z3452,(R Z7583 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5095,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u119 Z2869 119),Z7153,(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3679,(R Z7724 u89 89),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3760,Z7796,Z160⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨(R u98 Z2179 98),(R (R Z6492 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2973,(R Z7201 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,⟨(R u96 Z1549 96),Z5415,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,(R Z6787 u68 68),Z2311,Z2311⟩,⟨Z3134,(R (R Z7341 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4371,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5809,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2432 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,(R Z7500 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4904,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z2002 u55 55),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2736,Z7074,Z2736,Z2736⟩,⟨Z3505,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3810,Z7831,Z267⟩,⟨(R Z1409 u89 89),Z5196,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,Z6590,Z2223,Z2223⟩,⟨Z3009,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),Z4079,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2335,Z2335⟩,⟨Z3167,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z771,Z4563,Z771,Z771⟩,⟨Z1850,(R Z5879 u70 70),Z1850,Z1850⟩,⟨(R u112 Z2473 112),(R (R (R (R Z6971 u21 21) u70 70) u85 85) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3384,(R Z7531 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u119 Z1181 119),Z4959,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2023 119),Z6290,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2776,Z7106,Z2776,Z2776⟩,⟨Z3591,(R (R Z7666 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z335,Z3855,Z335,Z335⟩,⟨(R u96 Z1446 96),Z5241,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),Z2239,Z2239⟩,⟨(R Z3047 u115 115),(R Z7266 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4171,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1640 32),Z5503,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),(R Z6855 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3206,(R (R Z7431 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4711,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1896,(R Z6030 u70 70),Z1896,Z1896⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7008 u70 70),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3428,(R Z7566 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1232 96),Z5066,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z6378 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2833 119),(R Z7127 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3654,(R Z7698 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z377,Z3875,Z377,Z377⟩,⟨(R (R Z1514 u85 85) u89 89),Z5287,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6751 u68 68) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4299,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z5712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6892 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7465,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z4775,Z989,Z989⟩,⟨(R u98 Z1951 98),(R Z6094 u70 70),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7045 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩,⟨⟨Z1315,Z5103,Z1315,Z1315⟩,⟨Z2121,(R (R Z6461 u21 21) u85 85),Z2121,Z2121⟩,⟨Z2892,Z7166,Z2892,Z2892⟩,⟨Z3701,Z7769,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3764,Z7801,(R (R Z165 u2 2) u3 3)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2201,(R Z6503 u89 89),Z2201,Z2201⟩,⟨Z2984,(R (R Z7207 u74 74) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,⟨(R u96 Z1559 96),Z5432,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,(R Z6792 u68 68),Z2315,Z2315⟩,⟨Z3145,Z7362,Z3145,Z3145⟩⟩,⟨⟨Z735,Z4427,Z735,Z735⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5816,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2436 112),(R Z6943 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3335,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4912,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u119 Z2009 119),(R Z6198 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2750,(R (R Z7084 u82 82) u89 89),Z2750,Z2750⟩,⟨Z3533,(R (R Z7652 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z304,Z3827,Z7841,Z304⟩,⟨(R u32 Z1418 32),Z5208,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,Z6604,Z2227,Z2227⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7240 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4095,Z568,Z568⟩,⟨(R u96 Z1605 96),Z5464,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2340,Z2340⟩,⟨Z3180,(R Z7405 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z775,Z4601,Z775,Z775⟩,⟨(R Z1869 u68 68),(R (R Z5954 u68 68) u70 70),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2477 112),(R (R (R Z6976 u21 21) u70 70) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3394,(R Z7538 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u119 Z1194 119),Z4985,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2035 48),Z6315,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2783 u114 114),(R (R Z7111 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3614,(R (R Z7671 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3859,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5258,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R Z6731 u68 68) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,(R Z7271 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z622,Z4211,Z622,Z622⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6860 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,(R Z7437 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4727,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1911,(R Z6042 u70 70),Z1911,Z1911⟩,⟨Z2645,(R Z7014 u70 70),Z2645,Z2645⟩,⟨Z3436,(R (R Z7571 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1241 96),Z5070,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z6400 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7142,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3663,(R Z7705 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z3879,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5304,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6758 u68 68) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3107,(R Z7319 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4315,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2404 48),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7476,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z993,Z4802,Z993,Z993⟩,⟨Z1958,Z6110,Z1958,Z1958⟩,⟨Z2681,(R (R Z7056 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3464,Z7620,Z3464,Z3464⟩⟩,⟨⟨Z1324,Z5117,Z1324,Z1324⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6466 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z7173 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3708,Z7774,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3771,Z7806,(R u1 Z205 1)⟩,⟨Z1383,Z5181,Z1383,Z1383⟩,⟨Z2208,Z6569,Z2208,Z2208⟩,⟨(R Z2993 u114 114),(R Z7221 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4047,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z5436,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,(R (R Z6798 u68 68) u82 82),Z2319,Z2319⟩,⟨Z3155,Z7374,Z3155,Z3155⟩⟩,⟨⟨Z739,Z4459,Z739,Z739⟩,⟨Z1828,Z5857,Z1828,Z1828⟩,⟨(R u48 Z2458 48),(R (R Z6951 u70 70) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4926,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u119 Z2015 119),(R Z6224 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2760 u50 50),(R Z7094 u82 82),(R Z2760 u50 50),(R Z2760 u50 50)⟩,⟨Z3542,(R (R Z7657 u21 21) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z314,Z3831,Z7852,Z314⟩,⟨(R u32 Z1425 32),Z5214,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z6646,Z2231,Z2231⟩,⟨Z3029,(R (R Z7247 u74 74) u89 89),Z3029,Z3029⟩⟩,⟨⟨Z587,Z4115,Z587,Z587⟩,⟨(R u32 Z1627 32),Z5470,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2344,(R (R Z6831 u68 68) u89 89),Z2344,Z2344⟩,⟨Z3189,Z7418,Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4639,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1881,(R (R Z5964 u68 68) u74 74),Z1881,Z1881⟩,⟨(R u112 Z2481 112),(R (R (R Z6981 u21 21) u70 70) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3412,(R Z7543 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1209 32),Z5057,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R Z6350 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2816 119),(R (R Z7116 u21 21) u85 85),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3618,(R (R Z7677 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z353,Z3863,Z353,Z353⟩,⟨Z1472,Z5262,Z1472,Z1472⟩,⟨(R u48 Z2253 48),(R (R Z6737 u68 68) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,(R Z7290 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z632,Z4247,Z632,Z632⟩,⟨(R u96 Z1649 96),Z5601,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6871 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,(R Z7442 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4746,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6066 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7026 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3446,(R (R Z7576 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u96 Z1247 96),Z5077,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6426,Z2084,Z2084⟩,⟨(R Z2864 u55 55),Z7147,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3672,(R Z7710 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z471,Z3883,Z471,Z471⟩,⟨(R u32 Z1522 32),Z5318,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R (R Z6767 u21 21) u68 68) u85 85),Z2295,Z2295⟩,⟨Z3115,Z7331,Z3115,Z3115⟩⟩,⟨⟨Z678,Z4335,Z678,Z678⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5746,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u48 Z2408 48),(R (R Z6908 u70 70) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3319,Z7482,Z3319,Z3319⟩⟩,⟨⟨Z1015,Z4808,Z1015,Z1015⟩,⟨Z1977,(R (R Z6124 u21 21) u85 85),Z1977,Z1977⟩,⟨(R (R Z2705 u21 21) u55 55),Z7063,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,⟨Z3489,Z7626,Z3489,Z3489⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5133,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2158 u34 34),(R (R Z6476 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2946,(R (R Z7188 u74 74) u82 82),Z2946,Z2946⟩,⟨Z3719,Z7779,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3756,Z7789,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2168,(R (R Z6488 u21 21) u85 85),Z2168,Z2168⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7196 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3979,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z5389,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,(R (R Z6782 u68 68) u89 89),Z2308,Z2308⟩,⟨(R Z3130 u57 57),(R (R Z7337 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z695,Z4355,Z695,Z695⟩,⟨(R Z1787 u3 3),Z5785,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2429 112),(R (R Z6916 u70 70) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,(R Z7494 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z4854,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7069,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3498,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3799,Z7816,Z261⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨Z2217,Z6575,Z2217,Z2217⟩,⟨Z2999,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4067,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z5441,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z6816 u68 68),Z2332,Z2332⟩,⟨Z3164,Z7391,Z3164,Z3164⟩⟩,⟨⟨Z761,Z4539,Z761,Z761⟩,⟨(R u98 Z1845 98),Z5870,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2468 48),(R Z6962 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3375,(R (R Z7516 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4946,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2020 119),(R Z6250 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2770,Z7102,Z2770,Z2770⟩,⟨Z3561,(R (R Z7662 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3849,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1440 96),Z5235,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z6688,Z2236,Z2236⟩,⟨Z3038,(R Z7262 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4139,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1633 32),Z5492,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z6851 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3202,(R (R Z7427 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4693,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1892,(R Z5998 u68 68),Z1892,Z1892⟩,⟨(R u112 Z2487 112),(R Z7002 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3422,(R Z7556 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u32 Z1219 32),Z5063,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R (R Z6358 u82 82) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2827 119),(R Z7123 u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3647,(R (R Z7686 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z372,Z3872,Z372,Z372⟩,⟨Z1502,Z5267,Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R Z6746 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3092,Z7300,Z3092,Z3092⟩⟩,⟨⟨(R Z640 u9 9),Z4275,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R (R Z6887 u70 70) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7460,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4767,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1946 u34 34),(R Z6084 u70 70),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2672,(R Z7040 u74 74),Z2672,Z2672⟩,⟨Z3454,(R Z7587 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z2110,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2110,Z2110⟩,⟨(R u119 Z2870 119),Z7160,(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3680,(R Z7726 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z7797,Z161⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨(R Z2185 u74 74),(R Z6498 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2978,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z518,Z4007,Z518,Z518⟩,⟨(R u96 Z1556 96),Z5418,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z6788 u68 68),Z2312,Z2312⟩,⟨Z3137,(R (R Z7342 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨(R Z720 u74 74),Z4395,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1796,Z5811,Z1796,Z1796⟩,⟨(R u112 Z2433 112),(R Z6933 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3328,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z2004,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2004,Z2004⟩,⟨Z2737,Z7075,Z2737,Z2737⟩,⟨Z3506,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3813,Z7834,(R Z270 u2 2)⟩,⟨(R Z1410 u89 89),Z5197,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,⟨Z3018,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4083,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z5459,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2336,Z2336⟩,⟨Z3175,(R (R Z7400 u82 82) u89 89),Z3175,Z3175⟩⟩,⟨⟨Z772,Z4575,Z772,Z772⟩,⟨Z1852,Z5883,Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3385,(R Z7532 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z1191,Z4961,Z1191,Z1191⟩,⟨Z2025,(R Z6294 u82 82),Z2025,Z2025⟩,⟨Z2780,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2780,Z2780⟩,⟨Z3594,(R (R Z7667 u21 21) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z336,Z3856,Z336,Z336⟩,⟨(R u96 Z1450 96),Z5242,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R (R Z6723 u68 68) u70 70),Z2240,Z2240⟩,⟨(R Z3049 u115 115),(R Z7267 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z618,Z4183,Z618,Z618⟩,⟨(R u32 Z1642 32),Z5505,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6856 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,(R (R Z7432 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4715,Z894,Z894⟩,⟨Z1897,(R (R Z6034 u70 70) u74 74),Z1897,Z1897⟩,⟨(R u113 Z2515 113),(R Z7009 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1235 96),Z5067,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z6390 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7137,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3656,(R Z7700 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z378,Z3876,Z378,Z378⟩,⟨(R Z1515 u89 89),Z5293,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3103,(R (R Z7309 u82 82) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4301,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6893 u70 70),Z2401,Z2401⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7468,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z990,Z4778,Z990,Z990⟩,⟨Z1953,(R Z6098 u70 70),Z1953,Z1953⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7050 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3460,Z7605,Z3460,Z3460⟩⟩,⟨⟨Z1316,Z5104,Z1316,Z1316⟩,⟨(R Z2130 u97 97),(R (R Z6462 u21 21) u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2921 113),Z7170,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3703,Z7770,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3765,Z7802,(R u1 Z195 1)⟩,⟨Z1376,Z5167,Z1376,Z1376⟩,⟨Z2203,(R Z6516 u89 89),Z2203,Z2203⟩,⟨Z2985,(R (R Z7214 u74 74) u82 82),Z2985,Z2985⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4035,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5433,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2316,(R (R Z6793 u68 68) u82 82),Z2316,Z2316⟩,⟨Z3152,Z7370,Z3152,Z3152⟩⟩,⟨⟨Z736,Z4435,Z736,Z736⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5849,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6945 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3337,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4916,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2010,(R Z6202 u74 74),Z2010,Z2010⟩,⟨Z2754,(R Z7087 u82 82),Z2754,Z2754⟩,⟨Z3534,(R (R Z7653 u21 21) u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z308,Z3828,Z7842,Z308⟩,⟨(R u32 Z1419 32),Z5209,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6606,Z2228,Z2228⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7242 u74 74) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z580,Z4103,Z580,Z580⟩,⟨(R u96 Z1606 96),Z5467,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2341,Z2341⟩,⟨Z3181,(R Z7408 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4607,Z777,Z777⟩,⟨Z1871,(R (R Z5955 u68 68) u70 70),Z1871,Z1871⟩,⟨(R u112 Z2478 112),(R (R (R Z6977 u21 21) u70 70) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3395,(R Z7539 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z1195 u85 85),Z5007,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z6319,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2785 u114 114),(R (R Z7112 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3615,(R (R Z7672 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3860,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5259,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z6732 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3055,(R Z7277 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z626,Z4227,Z626,Z626⟩,⟨(R u96 Z1646 96),Z5540,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R Z6861 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3223,(R Z7438 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4733,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1918 u97 97),(R Z6044 u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2646,(R Z7021 u70 70),Z2646,Z2646⟩,⟨Z3437,(R (R Z7572 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1242 96),Z5071,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7144,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3665,(R Z7706 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3880,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R (R Z6761 u68 68) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,(R (R Z7320 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4319,Z671,Z671⟩,⟨(R u98 Z1749 98),Z5743,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2405 48),(R (R Z6904 u70 70) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7478,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z999,Z4803,Z999,Z999⟩,⟨(R u98 Z1962 98),(R Z6114 u82 82),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2686 49),(R Z7057 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3465,Z7621,Z3465,Z3465⟩⟩,⟨⟨Z1325,Z5120,Z1325,Z1325⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6468 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3710,Z7775,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3773,Z7807,(R u1 Z207 1)⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨Z2209,Z6571,Z2209,Z2209⟩,⟨(R Z2994 u114 114),(R Z7226 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z544,Z4051,Z544,Z544⟩,⟨(R u32 Z1575 32),Z5437,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R (R Z6799 u68 68) u82 82),Z2326,Z2326⟩,⟨Z3156,Z7375,Z3156,Z3156⟩⟩,⟨⟨Z740,Z4503,Z740,Z740⟩,⟨(R Z1839 u34 34),Z5860,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2459 48),(R (R Z6952 u70 70) u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3355,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4931,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2016,(R Z6226 u74 74),Z2016,Z2016⟩,⟨Z2762,(R (R Z7095 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3553,(R (R Z7658 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z315,Z3832,Z315,Z315⟩,⟨(R u32 Z1426 32),Z5216,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,Z6648,Z2232,Z2232⟩,⟨Z3031,(R Z7257 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4119,Z588,Z588⟩,⟨(R u32 Z1628 32),Z5476,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,(R (R Z6836 u68 68) u89 89),Z2345,Z2345⟩,⟨Z3191,Z7422,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4659,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1885,(R (R (R Z5981 u21 21) u68 68) u85 85),Z1885,Z1885⟩,⟨(R u112 Z2482 112),(R (R Z6984 u70 70) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3413,(R Z7544 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2817 119),(R (R Z7117 u21 21) u85 85),(R u119 Z2817 119),(R u119 Z2817 119)⟩,⟨Z3619,(R (R Z7679 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z354,Z3864,Z354,Z354⟩,⟨Z1476,Z5263,Z1476,Z1476⟩,⟨(R u48 Z2254 48),(R Z6740 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,(R Z7291 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z633,Z4255,Z633,Z633⟩,⟨(R u96 Z1650 96),Z5603,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6872 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3235 u55 55),(R Z7443 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4751,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6070 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7028 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3447,(R (R Z7577 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z1255,Z5083,Z1255,Z1255⟩,⟨(R Z2105 u9 9),Z6432,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2865 u55 55),Z7149,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3674,(R Z7717 u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z472,Z3884,Z472,Z472⟩,⟨(R u32 Z1523 32),Z5323,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R Z6771 u68 68),Z2302,Z2302⟩,⟨Z3120,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z679,Z4339,Z679,Z679⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5751,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),(R (R Z6909 u70 70) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,Z7488,Z3320,Z3320⟩⟩,⟨⟨Z1022,Z4809,Z1022,Z1022⟩,⟨Z1984,Z6134,Z1984,Z1984⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7065,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3491,Z7630,Z3491,Z3491⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5138,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2159,(R (R Z6482 u21 21) u85 85),Z2159,Z2159⟩,⟨Z2958,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2958,Z2958⟩,⟨Z3724,Z7782,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3758,Z7794,Z158⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u98 Z2170 98),(R (R Z6490 u21 21) u85 85),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7199 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3987,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),Z5413,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,(R Z6784 u68 68),Z2309,Z2309⟩,⟨Z3132,(R (R Z7338 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z697,Z4359,Z697,Z697⟩,⟨(R (R Z1788 u3 3) u51 51),Z5788,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),(R (R (R Z6920 u21 21) u70 70) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,(R Z7495 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z4900,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R Z1998 u55 55),Z6166,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2724 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3500,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3800,Z7817,Z262⟩,⟨(R Z1407 u89 89),Z5189,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2218,Z6582,Z2218,Z2218⟩,⟨Z3005,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4071,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z5442,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R Z6817 u68 68),Z2333,Z2333⟩,⟨Z3165,Z7396,Z3165,Z3165⟩⟩,⟨⟨Z764,Z4543,Z764,Z764⟩,⟨(R u98 Z1846 98),Z5871,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2471 48),(R Z6968 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3378,(R (R Z7519 u82 82) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z1173 u55 55),Z4953,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2021,Z6274,Z2021,Z2021⟩,⟨Z2774,Z7104,Z2774,Z2774⟩,⟨Z3572,(R (R Z7664 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3852,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1444 96),Z5236,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z6704,Z2237,Z2237⟩,⟨Z3044,(R Z7264 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z614 u74 74),Z4147,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1636 32),Z5499,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z6853 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3203,(R (R Z7428 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4699,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1893,(R Z6018 u68 68),Z1893,Z1893⟩,⟨(R u49 Z2500 49),(R Z7004 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3424,(R Z7560 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1221 32),Z5064,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R (R Z6360 u82 82) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2828 119),(R Z7125 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3649,(R (R Z7687 u21 21) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z374,Z3873,Z374,Z374⟩,⟨Z1508,Z5272,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R Z6749 u68 68) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,Z7301,Z3099,Z3099⟩⟩,⟨⟨(R Z643 u9 9),Z4279,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1655 96),Z5684,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6888 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3264,Z7461,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4769,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1948,(R Z6090 u70 70),Z1948,Z1948⟩,⟨Z2673,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2673,Z2673⟩,⟨Z3455,Z7597,Z3455,Z3455⟩⟩,⟨⟨Z1309,Z5100,Z1309,Z1309⟩,⟨Z2112,(R (R Z6458 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u119 Z2872 119),Z7161,(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3684,(R Z7731 u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3762,Z7798,(R (R Z162 u2 2) u3 3)⟩,⟨Z1373,Z5147,Z1373,Z1373⟩,⟨Z2189,(R Z6501 u89 89),Z2189,Z2189⟩,⟨Z2979,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,⟨(R u96 Z1557 96),Z5423,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6790 u68 68),Z2313,Z2313⟩,⟨Z3139,(R Z7345 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4411,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5813,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R (R (R Z6934 u21 21) u70 70) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3331,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1114,Z4908,Z1114,Z1114⟩,⟨(R u119 Z2006 119),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2748,(R Z7082 u82 82),Z2748,Z2748⟩,⟨Z3515,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3823,Z7835,(R Z272 u2 2)⟩,⟨(R Z1412 u89 89),Z5202,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,Z6598,Z2225,Z2225⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5460,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2338,Z2338⟩,⟨Z3176,(R Z7402 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z773,Z4579,Z773,Z773⟩,⟨(R u98 Z1856 98),Z5943,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2475 112),(R (R (R Z6974 u21 21) u70 70) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3392,(R Z7533 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u119 Z1192 119),Z4964,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,(R (R Z6302 u21 21) u85 85),Z2030,Z2030⟩,⟨(R Z2781 u114 114),(R (R Z7109 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3596,(R (R Z7668 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z346,Z3857,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5247,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,(R (R Z6726 u68 68) u70 70),Z2241,Z2241⟩,⟨(R Z3051 u115 115),(R Z7269 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z620,Z4195,Z620,Z620⟩,⟨(R u96 Z1643 96),Z5506,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z6857 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,(R (R Z7433 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R Z905 u50 50),Z4721,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1899,(R (R Z6035 u70 70) u74 74),Z1899,Z1899⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7010 u70 70),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3433,(R (R Z7569 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1236 96),Z5068,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z6392 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7138,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3660,(R Z7702 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z379,Z3877,Z379,Z379⟩,⟨(R Z1516 u85 85),Z5298,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,(R Z7312 u82 82),Z3104,Z3104⟩⟩,⟨⟨(R Z668 u69 69),Z4303,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2402 48),(R Z6894 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7471,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z991,Z4779,Z991,Z991⟩,⟨(R u98 Z1955 98),(R Z6100 u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7054 u82 82),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3462,Z7606,Z3462,Z3462⟩⟩,⟨⟨Z1317,Z5110,Z1317,Z1317⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6463 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z7171,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3704,Z7771,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3767,Z7803,(R u1 Z199 1)⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2204,(R Z6522 u89 89),Z2204,Z2204⟩,⟨Z2988,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4039,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5434,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2317,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z2317,Z2317⟩,⟨Z3153,Z7371,Z3153,Z3153⟩⟩,⟨⟨Z737,Z4443,Z737,Z737⟩,⟨Z1818,Z5852,Z1818,Z1818⟩,⟨(R u48 Z2456 48),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4921,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u119 Z2013 119),(R Z6206 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2757 u50 50),(R Z7092 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3536,(R (R Z7654 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z309,Z3829,Z7847,Z309⟩,⟨(R u32 Z1420 32),Z5211,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨Z3026,(R (R Z7243 u74 74) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,⟨(R u96 Z1607 96),Z5468,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2342,Z2342⟩,⟨Z3182,(R Z7409 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4611,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R (R Z5956 u68 68) u70 70),Z1873,Z1873⟩,⟨(R u112 Z2479 112),(R (R (R Z6979 u21 21) u70 70) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3397,(R Z7540 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1203 32),Z5053,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z6320,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2786 u114 114),(R (R Z7113 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3616,(R (R Z7675 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3861,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1458 96),Z5260,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z6735 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3056,(R Z7282 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z627,Z4235,Z627,Z627⟩,⟨(R u96 Z1647 96),Z5541,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z6862 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3232 u55 55),(R Z7439 u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z936,Z4736,Z936,Z936⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z6054 u21 21) u70 70) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2647,(R Z7022 u70 70),Z2647,Z2647⟩,⟨Z3439,(R (R Z7573 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1244 96),Z5072,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z7145,Z2840,Z2840⟩,⟨Z3670,(R Z7707 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3881,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R (R Z6762 u68 68) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7326,Z3109,Z3109⟩⟩,⟨⟨Z676,Z4327,Z676,Z676⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5744,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u48 Z2406 48),(R (R (R (R Z6905 u21 21) u70 70) u74 74) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7480,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1001,Z4804,Z1001,Z1001⟩,⟨(R u98 Z1967 98),(R (R Z6122 u21 21) u85 85),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2687 49),Z7060,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3467,Z7622,Z3467,Z3467⟩⟩,⟨⟨Z1327,Z5122,Z1327,Z1327⟩,⟨Z2136,(R (R Z6472 u21 21) u85 85),Z2136,Z2136⟩,⟨(R u113 Z2936 113),(R Z7180 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3715,Z7776,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z3774,Z7809,(R u1 Z212 1)⟩,⟨Z1395,Z5183,Z1395,Z1395⟩,⟨Z2210,Z6572,Z2210,Z2210⟩,⟨(R Z2996 u114 114),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,⟨(R u32 Z1576 32),Z5438,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R (R Z6803 u68 68) u82 82),Z2327,Z2327⟩,⟨Z3157,Z7376,Z3157,Z3157⟩⟩,⟨⟨Z747,Z4519,Z747,Z747⟩,⟨(R Z1840 u34 34),Z5866,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u48 Z2461 48),(R (R Z6956 u70 70) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R (R Z7513 u82 82) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z1148,Z4932,Z1148,Z1148⟩,⟨(R u119 Z2017 119),(R Z6230 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2763,(R Z7096 u89 89),Z2763,Z2763⟩,⟨Z3555,(R (R Z7659 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z316,Z3842,Z316,Z316⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,Z6670,Z2233,Z2233⟩,⟨Z3032,(R Z7258 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,⟨(R u32 Z1629 32),Z5480,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,(R (R Z6838 u68 68) u89 89),Z2346,Z2346⟩,⟨Z3193,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4663,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1886,(R (R (R Z5982 u21 21) u68 68) u85 85),Z1886,Z1886⟩,⟨(R u112 Z2483 112),(R (R Z6987 u70 70) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3417,(R Z7545 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1212 32),Z5059,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2821 119),(R Z7119 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3620,(R (R Z7680 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1482,Z5264,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z6741 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R Z7292 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z634,Z4259,Z634,Z634⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6873 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3236 u55 55),Z7453,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4755,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1924,(R Z6074 u70 70),Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7035 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3449,(R Z7579 u89 89),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5089,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6446,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2866,Z7150,Z2866,Z2866⟩,⟨Z3675,(R Z7718 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z475,Z3885,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5345,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,(R Z6778 u68 68),Z2305,Z2305⟩,⟨Z3121,(R (R Z7334 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z680,Z4343,Z680,Z680⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R (R Z6910 u70 70) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z1024,Z4810,Z1024,Z1024⟩,⟨Z1988,Z6142,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z7066,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3493,Z7631,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5139,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2162 u34 34),(R (R Z6483 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2959,(R (R Z7191 u74 74) u89 89),Z2959,Z2959⟩,⟨Z3733,Z7784,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31879 ok31879)
