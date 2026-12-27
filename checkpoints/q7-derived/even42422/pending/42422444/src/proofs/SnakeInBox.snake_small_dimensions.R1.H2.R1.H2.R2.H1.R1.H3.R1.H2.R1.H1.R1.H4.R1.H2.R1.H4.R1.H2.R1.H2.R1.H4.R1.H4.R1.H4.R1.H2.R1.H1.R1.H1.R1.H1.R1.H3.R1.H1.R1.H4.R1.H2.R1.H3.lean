import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s13629 : Store4 := (node (node (node (node (node (lf 1204363) (lf 179226167279687) (lf 1711438235534524476) (lf 13557137420)) (node (lf 963857191877664914) (lf 8929188018558074372242) (lf 3293511) (lf 135255769563254)) (node (lf 130304007577765) (lf 14832853205) (lf 7526983236581629083676) (lf 130304007577765)) (node (lf 4094124077) (lf 138554573168812) (lf 9371927861033094037534) (lf 4094124077))) (node (node (lf 10403029131) (lf 120410282221707) (lf 1153061708849987774) (lf 13153894420)) (node (lf 6862900449933387776138) (lf 1761367) (lf 3482023) (lf 6862900449933387776138)) (node (lf 11879702673) (lf 14967070879) (lf 8043591149838238384156) (lf 11879702673)) (node (lf 4228341807) (lf 16577880275) (lf 134151224172660) (lf 4228341807))) (node (node (lf 918828891648401546) (lf 130305886822541) (lf 3440913) (lf 137455328985108)) (node (lf 52228882915351) (lf 14564384981) (lf 3506557) (lf 52228882915351)) (node (lf 134702859460773) (lf 1826977) (lf 8043744272225569259548) (lf 134702859460773)) (node (lf 17114325167) (lf 136905775538391) (lf 129753177833494) (lf 17114325167))) (node (node (lf 10403111059) (lf 5436416017) (lf 3424553) (lf 15839035428)) (node (lf 11544101029) (lf 138003676356763) (lf 7896026197850478526480) (lf 11544101029)) (node (lf 12416639129) (lf 1908841) (lf 7527109338470707314718) (lf 12416639129)) (node (lf 1515681) (lf 113643749955257345633878072) (lf 17248583748) (lf 1515681)))) (node (node (node (lf 172045) (lf 1035945575865442498) (lf 139105067245789) (lf 137449019981844)) (node (lf 84628054252200188107210772) (lf 48933972369477) (lf 3195219) (lf 15839412306)) (node (lf 130304812884109) (lf 16980353237) (lf 8855148809891132719132) (lf 130304812884109)) (node (lf 8389107765) (lf 13577380161131920359472) (lf 8043618184630142189620) (lf 8389107765))) (node (node (lf 13624369291) (lf 981897982089117834) (lf 1056881) (lf 137452241600532)) (node (lf 15944730714125) (lf 65426780905495) (lf 3375481) (lf 15944730714125)) (node (lf 16174686381) (lf 17114587295) (lf 7379535384781250838556) (lf 16174686381)) (node (lf 8523341879) (lf 139104664576213) (lf 738678858970333196) (lf 8523341879))) (node (node (lf 25840603766799) (lf 8707854109071898132620) (lf 3277079) (lf 15838920726)) (node (lf 86441664369572614550765582) (lf 14564368537) (lf 3506559) (lf 86441664369572614550765582)) (node (lf 1499191) (lf 1777873) (lf 9371927859933582409756) (lf 1499191)) (node (lf 499769) (lf 140204444672183) (lf 882794047985975322) (lf 499769))) (node (node (lf 29139004497941) (lf 16174948559) (lf 3309875) (lf 1654834)) (node (lf 12215238824) (lf 8191345281055680184474) (lf 6862891440528599253016) (lf 12215238824)) (node (lf 16711622837) (lf 132506789404841) (lf 8043618172535514284062) (lf 16711622837)) (node (lf 1630403) (lf 9445854497302812229816) (lf 135255769227382) (lf 1630403)))) (node (node (node (lf 565269) (lf 114912455614661) (lf 9445872510601273245884) (lf 11006148628)) (node (lf 972878685320454294) (lf 134704738771155) (lf 3408225) (lf 2048236)) (node (lf 8707709976289488437388) (lf 6376087639) (lf 6862945485923151052828) (lf 8707709976289488437388)) (node (lf 12685107381) (lf 1153054011597586608) (lf 8043699252721969889338) (lf 12685107381))) (node (node (lf 42333143965709) (lf 121509793849541) (lf 2105585) (lf 16778870804)) (node (lf 51129237069837) (lf 9076798002144061571222) (lf 3506553) (lf 51129237069837)) (node (lf 168229171789875) (lf 761937) (lf 8043618171436002656284) (lf 168229171789875)) (node (lf 12819325111) (lf 139104664330421) (lf 137449759145996) (lf 12819325111))) (node (node (lf 113811198713999) (lf 113813078204559) (lf 3473689) (lf 107763145932836)) (node (lf 270361) (lf 1794139) (lf 981891931620196380) (lf 270361)) (node (lf 1107989974287310998) (lf 1990887) (lf 8043555122140730982430) (lf 1107989974287310998)) (node (lf 96718788214909369626001440) (lf 140204310323415) (lf 129753177866266) (lf 96718788214909369626001440))) (node (node (lf 1237015) (lf 14027432081) (lf 3408193) (lf 13557596228)) (node (lf 10920940896786848227364) (lf 6241869901) (lf 8043492068447412797464) (lf 10920940896786848227364)) (node (lf 33539064487963) (lf 132506789159081) (lf 9371783745845017919518) (lf 33539064487963)) (node (lf 5704851525) (lf 140204578660539) (lf 891789696731086860) (lf 5704851525)))) (node (node (node (lf 13423149200) (lf 14564270277) (lf 140204578889919) (lf 891820483057057812)) (node (lf 50031738724379) (lf 134705007206597) (lf 3514795) (lf 50031738724379)) (node (lf 3288702993) (lf 8523603999) (lf 9297933718055750565916) (lf 3288702993)) (node (lf 12685058205) (lf 16577896691) (lf 9298140900131284402234) (lf 12685058205))) (node (node (lf 112711552868493) (lf 121509793849485) (lf 3514795) (lf 16779149332)) (node (lf 990895282853224602) (lf 5973401625) (lf 3391869) (lf 990895282853224602)) (node (lf 64324987412501) (lf 106390194915959185433296928) (lf 9371783744745506291740) (lf 64324987412501)) (node (lf 12819292335) (lf 2023543) (lf 13557309460) (lf 12819292335))) (node (node (lf 10035389090458612408334) (lf 999913480378728590) (lf 3473693) (lf 108862657576996)) (node (lf 1319065) (lf 138003542139035) (lf 6862891436130552741904) (lf 1319065)) (node (lf 8120639529) (lf 1908967) (lf 8043591150937750011934) (lf 8120639529)) (node (lf 1564833) (lf 66528440393833) (lf 882795697723179044) (lf 1564833))) (node (node (lf 47832447049751) (lf 1728595) (lf 3522881) (lf 15839313990)) (node (lf 15637815465) (lf 6241820701) (lf 6641539521041959993372) (lf 15637815465)) (node (lf 138001528610971) (lf 139104396091565) (lf 8043744273325080887326) (lf 138001528610971)) (node (lf 116561655931074) (lf 1135045111048782010) (lf 1107962482066096140) (lf 116561655931074))))) (node (node (node (node (lf 1597579) (lf 179226167328839) (lf 1711438235534327868) (lf 15838838796)) (node (lf 963870386419859607) (lf 8929206032956583854226) (lf 3490121) (lf 16376217716)) (node (lf 130304007577741) (lf 14832853197) (lf 7822131141761518780444) (lf 130304007577741)) (node (lf 4094124061) (lf 131957301805228) (lf 8043618178033072422952) (lf 4094124061))) (node (node (lf 13624254603) (lf 981897982156300482) (lf 1056895) (lf 137452107366420)) (node (lf 8043492070650799079562) (lf 65426781003847) (lf 3506545) (lf 8043492070650799079562)) (node (lf 16174686383) (lf 14967038159) (lf 6863008536317934354460) (lf 16174686383)) (node (lf 4228341791) (lf 16846315731) (lf 16778535041) (lf 4228341791))) (node (node (lf 918828892453707914) (lf 130306960629901) (lf 3457297) (lf 137455463219220)) (node (lf 34636696870927) (lf 14564384969) (lf 3539325) (lf 34636696870927)) (node (lf 103366442524836) (lf 1810649) (lf 8855419025868775440412) (lf 103366442524836)) (node (lf 17114325151) (lf 136905775538359) (lf 10805755926) (lf 17114325151))) (node (node (lf 14161207443) (lf 7583965201) (lf 3457321) (lf 135250937036836)) (node (lf 12080971941) (lf 138003407855819) (lf 8043618164838932889616) (lf 12080971941)) (node (lf 16711622839) (lf 66528037642313) (lf 7600896314765679738910) (lf 16711622839)) (node (lf 1450145) (lf 136905775554793) (lf 1654945) (lf 1450145)))) (node (node (node (lf 303117) (lf 1646665) (lf 139105067245757) (lf 10334978068)) (node (lf 10330573028833030774806) (lf 64327135158341) (lf 3293523) (lf 16778936402)) (node (lf 846773498580074636) (lf 14832803997) (lf 9150296715071022415900) (lf 846773498580074636)) (node (lf 4094009373) (lf 13577380161131920359472) (lf 8043618185729653817398) (lf 4094009373))) (node (node (lf 1155085) (lf 1495245659191222284) (lf 2105599) (lf 15839346708)) (node (lf 33537051025429) (lf 118211661586583) (lf 3408249) (lf 33537051025429)) (node (lf 16174686377) (lf 778333) (lf 7527109337371195686940) (lf 16174686377)) (node (lf 4228243487) (lf 139104933028053) (lf 1157515273583230988) (lf 4228243487))) (node (node (lf 43432789811215) (lf 8707854109071898083468) (lf 3375385) (lf 16778444822)) (node (lf 1318945) (lf 16711885001) (lf 3539327) (lf 1318945)) (node (lf 65424633258007) (lf 1777825) (lf 6862945487022662680606) (lf 65424633258007)) (node (lf 499761) (lf 136905775440055) (lf 111061480194074) (lf 499761))) (node (node (lf 46731190542357) (lf 14027448465) (lf 3391797) (lf 1933362)) (node (lf 15436464296) (lf 9224371956933029675162) (lf 7895909108658213191704) (lf 15436464296)) (node (lf 16711622825) (lf 128108608430249) (lf 8855274911780210950174) (lf 16711622825)) (node (lf 1663171) (lf 9445854497302006923448) (lf 16779149473) (lf 1663171)))) (node (node (node (lf 565285) (lf 119310502125765) (lf 14093889002893308837950) (lf 137449959620628)) (node (lf 1269787) (lf 121510330785989) (lf 3440993) (lf 1269787)) (node (lf 12819226767) (lf 8523604059) (lf 8043537106642709839900) (lf 12819226767)) (node (lf 12685107373) (lf 1153054011597390000) (lf 8043735281518988918842) (lf 12685107373))) (node (node (lf 42334217707533) (lf 130305886871749) (lf 3416479) (lf 15570108436)) (node (lf 85837127663781805736230924) (lf 9076770979996205891734) (lf 3539321) (lf 85837127663781805736230924)) (node (lf 168229171806259) (lf 1056857) (lf 8855274910680699322396) (lf 168229171806259)) (node (lf 12819325103) (lf 1135043461982863572) (lf 88521021014036) (lf 12819325103))) (node (node (lf 927828394321764490) (lf 122609439694991) (lf 3490073) (lf 1126007669988556836)) (node (lf 270353) (lf 121510733439179) (lf 878304192522305566) (lf 270353)) (node (lf 3825655833) (lf 1892547) (lf 6862972508620426952734) (lf 3825655833)) (node (lf 1564861) (lf 140204310323383) (lf 1098966830100152346) (lf 1564861))) (node (node (lf 30238650343447) (lf 16174948553) (lf 3440961) (lf 15839297604)) (node (lf 12416524453) (lf 8389369947) (lf 8043618169236979400728) (lf 12416524453)) (node (lf 4228341787) (lf 136904835670185) (lf 8043681222930297585694) (lf 4228341787)) (node (lf 117111747322053) (lf 1144052860663513306) (lf 945832893064839180) (lf 117111747322053)))) (node (node (node (lf 13423149208) (lf 15638012101) (lf 140204578693311) (lf 111063828299796)) (node (lf 50031738740763) (lf 990910679573217476) (lf 3539297) (lf 50031738740763)) (node (lf 3288670225) (lf 14967070935) (lf 6862972507520915324956) (lf 3288670225)) (node (lf 12684992669) (lf 16846332147) (lf 9371927876426256826426) (lf 12684992669))) (node (node (lf 112711552966797) (lf 130305886871693) (lf 3547567) (lf 16375513108)) (node (lf 990895282853224588) (lf 5973385241) (lf 3416479) (lf 990895282853224588)) (node (lf 33538661720085) (lf 1827037) (lf 8043699236229295472668) (lf 33538661720085)) (node (lf 12819292319) (lf 69827109511223) (lf 1318932) (lf 12819292319))) (node (node (lf 10035389090458612408332) (lf 999913480378695822) (lf 3490077) (lf 13557334052)) (node (lf 1319057) (lf 122610245066955) (lf 8043483056850111528976) (lf 1319057)) (node (lf 8120639513) (lf 16577781959) (lf 6863008537417445982238) (lf 8120639513)) (node (lf 1548465) (lf 66528440295481) (lf 111061681578020) (lf 1548465))) (node (node (lf 1252047979033067543) (lf 185823237144659) (lf 3547567) (lf 16778838086)) (node (lf 1515689) (lf 8389369933) (lf 6715326497336932417564) (lf 1515689)) (node (lf 104466222637210) (lf 132507057627309) (lf 8855419026968287068190) (lf 104466222637210)) (node (lf 116561924366530) (lf 1144052310303523002) (lf 137448348876812) (lf 116561924366530))))) (node (node (node (node (lf 1597587) (lf 1035941177416278210) (lf 14020102025498824769596) (lf 135249326424076)) (node (lf 963870386419851410) (lf 8929206034056095482002) (lf 3391821) (lf 16510435446)) (node (lf 130304812884133) (lf 14832853149) (lf 7895918118056491204636) (lf 130304812884133)) (node (lf 8389107771) (lf 138554371571884) (lf 8043618180232095678508) (lf 8389107771))) (node (node (lf 10403045515) (lf 927853687049044106) (lf 1056893) (lf 111063962533908)) (node (lf 8043618172539944263826) (lf 47834326425623) (lf 3539313) (lf 8043618172539944263826)) (node (lf 11879686313) (lf 17114587351) (lf 7896026204447548293148) (lf 11879686313)) (node (lf 8523341883) (lf 2007157) (lf 88520081440780) (lf 8523341883))) (node (node (lf 918828892453732493) (lf 8707854109071898132676) (lf 3490065) (lf 129755929296918)) (node (lf 52228882915343) (lf 16711885015) (lf 3359103) (lf 52228882915343)) (node (lf 134153036562613) (lf 1810641) (lf 9150566931048665137180) (lf 134153036562613)) (node (lf 516153) (lf 140204444672231) (lf 137449759227926) (lf 516153))) (node (node (lf 14161240211) (lf 14027448525) (lf 3522857) (lf 16778559524)) (node (lf 12081004709) (lf 120410684874907) (lf 5829873772398985314328) (lf 12081004709)) (node (lf 12416622761) (lf 66528037642281) (lf 7822257243650597011486) (lf 12416622761)) (node (lf 9445588753034933305504) (lf 136905775554777) (lf 2105546) (lf 9445588753034933305504)))) (node (node (node (lf 565261) (lf 57729259987013) (lf 9445872513900345000124) (lf 137449288450068)) (node (lf 10330573028833030774804) (lf 64327135158293) (lf 3318163) (lf 16779116648)) (node (lf 1062952877965025444) (lf 16980353229) (lf 9297870667660967264284) (lf 1062952877965025444)) (node (lf 8389107757) (lf 132507057856721) (lf 7896125297933001785398) (lf 8389107757))) (node (node (lf 3020038157) (lf 114912724082885) (lf 2105597) (lf 1654804)) (node (lf 51129237069845) (lf 9076798002144061571270) (lf 3424633) (lf 51129237069845)) (node (lf 16174686353) (lf 778329) (lf 7822257242551085383708) (lf 16174686353)) (node (lf 8523341871) (lf 139104933028021) (lf 882794047046451212) (lf 8523341871))) (node (node (lf 96216999387275) (lf 1695823) (lf 3408153) (lf 90170288537626)) (node (lf 270367) (lf 14564270233) (lf 878288799225069596) (lf 270367)) (node (lf 93696104730989123407855638) (lf 1712289) (lf 8043537107742221467678) (lf 93696104730989123407855638)) (node (lf 466993) (lf 136905775308983) (lf 945844442769276954) (lf 466993))) (node (node (lf 3556974613) (lf 14027432137) (lf 3359031) (lf 2048050)) (node (lf 15436529832) (lf 9224371956933029609626) (lf 8043483061248158040088) (lf 15436529832)) (node (lf 16711622809) (lf 136905372803273) (lf 9150422816960100646942) (lf 16711622809)) (node (lf 1728707) (lf 9445854496202495295672) (lf 738667307118788620) (lf 1728707)))) (node (node (node (lf 11275534480) (lf 13490512069) (lf 1720445434923302974) (lf 13556400148)) (node (lf 32437673631771) (lf 134704470319301) (lf 3473761) (lf 32437673631771)) (node (lf 104465417232526) (lf 6376087583) (lf 6862963500321660567580) (lf 104465417232526)) (node (lf 16980091067) (lf 1153054011328954544) (lf 8855419042361449857082) (lf 16980091067))) (node (node (lf 112709673787531) (lf 112713566560397) (lf 3449251) (lf 137454523580436)) (node (lf 121506572230797) (lf 9076798002144061472918) (lf 3219847) (lf 121506572230797)) (node (lf 1482805) (lf 729121) (lf 9150422815860589019164) (lf 1482805)) (node (lf 12819325087) (lf 1117027414004367540) (lf 90170758299668) (lf 12819325087))) (node (node (lf 927837191354310794) (lf 999913480378728646) (lf 3522841) (lf 909835987386417188)) (node (lf 1319071) (lf 138003542139091) (lf 981891933633462330) (lf 1319071)) (node (lf 3825639449) (lf 16242229442) (lf 8043564129339985739806) (lf 3825639449)) (node (lf 1564857) (lf 140204310192311) (lf 1107974029354909722) (lf 1564857))) (node (node (lf 47830836387863) (lf 14027399313) (lf 3473729) (lf 16778821700)) (node (lf 1384613) (lf 6241869853) (lf 6198817663272125448220) (lf 1384613)) (node (lf 3959840795) (lf 1080992019110232232) (lf 8043699237328807100446) (lf 3959840795)) (node (lf 954875284611965122) (lf 1144052860663513274) (lf 129751767482380) (lf 954875284611965122)))) (node (node (node (lf 109962438312080) (lf 8560262142083443769540) (lf 9445881521099733975230) (lf 945863679390810132)) (node (lf 120407060603027) (lf 1098999269854716114) (lf 3285391) (lf 120407060603027)) (node (lf 7583703057) (lf 14967070927) (lf 8043564128240474112028) (lf 7583703057)) (node (lf 16980091053) (lf 16443662547) (lf 88520082333708) (lf 16980091053))) (node (node (lf 774704907479523466) (lf 130306155323589) (lf 3375377) (lf 16509747220)) (node (lf 17044242358287) (lf 5973286937) (lf 3441021) (lf 17044242358287)) (node (lf 93091568025198314593222676) (lf 1827033) (lf 8043708243428550230044) (lf 93091568025198314593222676)) (node (lf 17114325175) (lf 1684412239320891446) (lf 16778534932) (lf 17114325175))) (node (node (lf 9731956877) (lf 5436465169) (lf 3359007) (lf 1098989370759610404)) (node (lf 1351717) (lf 138003676356819) (lf 6862900443329807499280) (lf 1351717)) (node (lf 12416639157) (lf 2023655) (lf 8043600158137004769310) (lf 12416639157)) (node (lf 1548449) (lf 113643749955258445950812216) (lf 127554154201138) (lf 1548449))) (node (node (lf 100615582834835) (lf 185823505596499) (lf 3211591) (lf 14094516306)) (node (lf 1908905) (lf 6241755165) (lf 6862900449926877265948) (lf 1908905)) (node (lf 137451705696443) (lf 139104127393965) (lf 9150566932148176764958) (lf 137451705696443)) (node (lf 1630279) (lf 2072701) (lf 7231862344203410636812) (lf 1630279))))) (node (node (node (node (lf 13020315786) (lf 1035945575462789314) (lf 139105067245805) (lf 16778362892)) (node (lf 10330428900450345598996) (lf 1744981) (lf 3457357) (lf 2048202)) (node (lf 130303739076749) (lf 14832804045) (lf 8043492070646436053020) (lf 130303739076749)) (node (lf 4094074909) (lf 1657395039200477232) (lf 7822257255745224917044) (lf 4094074909))) (node (node (lf 13624270987) (lf 981896882577490058) (lf 1056889) (lf 13288128532)) (node (lf 8043618172539944263818) (lf 65426781003799) (lf 3309943) (lf 8043618172539944263818)) (node (lf 11879686289) (lf 17114587343) (lf 8043600157037493141532) (lf 11879686289)) (node (lf 4228309023) (lf 68727597867061) (lf 725164211797442572) (lf 4228309023))) (node (node (lf 1171471) (lf 8117504253868195217548) (lf 3522833) (lf 13557219350)) (node (lf 52231030431771) (lf 14564368585) (lf 3383707) (lf 52231030431771)) (node (lf 1098981675520925860) (lf 1810593) (lf 9298140883638609985564) (lf 1098981675520925860)) (node (lf 516145) (lf 140204444672215) (lf 88521021210650) (lf 516145))) (node (node (lf 115459056910483) (lf 14027448521) (lf 3195187) (lf 13153894450)) (node (lf 12282355881) (lf 138003407790235) (lf 6715317487938654404632) (lf 12282355881)) (node (lf 12416622745) (lf 136905372803303) (lf 7896044219945569435678) (lf 12416622745)) (node (lf 1614019) (lf 136905641238745) (lf 2105580) (lf 1614019)))) (node (node (node (lf 303125) (lf 12101532535098593321028) (lf 9445872513899808129212) (lf 882795691481792532)) (node (lf 14563877015) (lf 119311307530437) (lf 3375457) (lf 16510713974)) (node (lf 1062952877965025420) (lf 14832738461) (lf 9371657643955939688476) (lf 1062952877965025420)) (node (lf 8389107741) (lf 132507057856689) (lf 8043681238323460374586) (lf 8389107741))) (node (node (lf 24740957921293) (lf 130306155323595) (lf 2105593) (lf 134153975529492)) (node (lf 33537051025421) (lf 8191327264458147414166) (lf 3449251) (lf 33537051025421)) (node (lf 168228903354419) (lf 761945) (lf 7896044218846057807900) (lf 168228903354419)) (node (lf 8523341855) (lf 136905641074869) (lf 17248124940) (lf 8523341855))) (node (node (lf 96217938927759) (lf 114912858300559) (lf 3424537) (lf 135250265948186)) (node (lf 270365) (lf 16711884953) (lf 878304192388087836) (lf 270365)) (node (lf 12819292311) (lf 9445732885817342951584) (lf 6862963501421172195358) (lf 12819292311)) (node (lf 1056825) (lf 140204310421719) (lf 1157540563290570778) (lf 1056825))) (node (node (lf 46732801155093) (lf 16174948557) (lf 3375425) (lf 129755929673796)) (node (lf 1333122668064800809) (lf 6241869909) (lf 6862900447727854010392) (lf 1333122668064800809)) (node (lf 1531963) (lf 136905372803241) (lf 9297996769550045495326) (lf 1531963)) (node (lf 1613893) (lf 140204713140467) (lf 882782497342128140) (lf 1613893)))) (node (node (node (lf 13423018128) (lf 14027399365) (lf 140204578889951) (lf 16777625620)) (node (lf 50029859676187) (lf 134704738771141) (lf 3490145) (lf 50029859676187)) (node (lf 3288719377) (lf 8523604055) (lf 8043555121041219354652) (lf 3288719377)) (node (lf 12685058221) (lf 9445818463007429755056) (lf 9150566947541339553850) (lf 12685058221))) (node (node (lf 112710479126669) (lf 130306960629963) (lf 3482023) (lf 1933332)) (node (lf 846764701413228684) (lf 9076798001593970114710) (lf 3375485) (lf 846764701413228684)) (node (lf 29140480991253) (lf 1056849) (lf 9297996768450533867548) (lf 29140480991253)) (node (lf 17114325179) (lf 1135041812513849524) (lf 107762944606228) (lf 17114325179))) (node (node (lf 82209907429036952849072140) (lf 8191291231262545068174) (lf 3391773) (lf 7748524313849688014884)) (node (lf 1319069) (lf 138003542139083) (lf 5829873768000938803216) (lf 1319069)) (node (lf 3825541145) (lf 16577798375) (lf 6862999530218191224862) (lf 3825541145)) (node (lf 1564849) (lf 9372058511608756486326) (lf 137449759260698) (lf 1564849))) (node (node (lf 47832447000599) (lf 16174948497) (lf 3506497) (lf 13557612614)) (node (lf 15637749925) (lf 8389369941) (lf 6346391615862070296604) (lf 15637749925)) (node (lf 138001394393243) (lf 139104396091597) (lf 8043735266125826129950) (lf 138001394393243)) (node (lf 112163609419970) (lf 1144052860663316666) (lf 9395404812) (lf 112163609419970)))) (node (node (node (lf 9597722763) (lf 120410416455883) (lf 1153061709118423230) (lf 129755525971988)) (node (lf 120409073901723) (lf 1098999269854716100) (lf 3457393) (lf 120409073901723)) (node (lf 11879702701) (lf 17114587355) (lf 6862999529118679597084) (lf 11879702701)) (node (lf 4228341815) (lf 16846348531) (lf 10805583892) (lf 4228341815))) (node (node (lf 918820095555379338) (lf 130306155323533) (lf 3408145) (lf 2048020)) (node (lf 34636696870935) (lf 8120901657) (lf 3473789) (lf 34636696870935)) (node (lf 134702591025317) (lf 1827025) (lf 8043735265026314502172) (lf 134702591025317)) (node (lf 12819226783) (lf 140204444672243) (lf 725164212468531222) (lf 12819226783))) (node (node (lf 7674638256168252850316) (lf 5436448785) (lf 3490079) (lf 115459727441956)) (node (lf 99517413531813) (lf 138003676356811) (lf 8043492064049366286352) (lf 99517413531813)) (node (lf 12416639145) (lf 1892551) (lf 7379535385880762466334) (lf 12416639145)) (node (lf 1515697) (lf 113643749955258445145505848) (lf 16778534962) (lf 1515697))) (node (node (lf 819742003801809042) (lf 8929206034056162730178) (lf 3260743) (lf 1933514)) (node (lf 11879653541) (lf 8389369885) (lf 7379409283991684235292) (lf 11879653541)) (node (lf 4094124085) (lf 138554573168844) (lf 9298140884738121613342) (lf 4094124085)) (node (lf 179225630408775) (lf 1711438235534524508) (lf 1126007668377944076) (lf 179225630408775))))))
set_option maxRecDepth 524288 in
private def p13629 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9cc1ca470f81ea1c36070819701c51c2e193842081f703ec074470985c6186235ec2c30d791c1e06d80d901ea0052382c26902460e52381c35f04091c061c283810dff09bc1ca46fd85821bee191834e8df30b8c11346f7833602e2370c027044d0f2e36583c307960d5220ac2c507d50cd61978333066a0694370416b82d6105237ac2ff0de712e420146f184660892363c2e30746089c00082828b9f0c0c1838282885b10b42e7459b885a166a051c42d01450b5621682d4827f10b409f46bd885a1b1a2f3c42d0d79084e2168212892b10b424a434f885a0d3a0f2c1e5085b10b42f346ef8dda15fa2a8c0970a6d12b618c81af095913ae282807309d5139e27d807509cd153e29d8575012a164227bc4f70aa202642a746ed8b3202542a34491886a1242375c5670ab601dc27746e98046001a373c023046a0892372c3b90825179607a801a8b5f07b41d08354886312e4247442d885a10c41bf85af0bc91b8e011823b0449058e0b183ea821f066c08746e1880a1b7e25c82568267052c09945cf832e047c0f245cd8b9e17340f246dd82520e4a07bc35901ed1b6e151820081ef03dc07546d984e21aaa367c00f0c4106561fd83f3032a1042366c0fd00351b2e0b183e88c3b004c007861c8d8b0a540fc42dd80d2023216ac2d505ba0d3a35fc29503f518661d18284816b004c30c40a38146035c05a834e851b0a3413d4619801e186234bc21b03f11a5632885ab80221842108c2110409081e10a820688bf117c0e8459b83f207dc1608307069d05de105817703f114e6100851988fa09ea0bbc28704f504fe0bb851881e704fc07980e28a3305e40f2446b87de0d5209cc28d027211aa204c39b08120fe2221c49f092503460688442819f033c29c44ab884a12aa246c0cf091912d615d859a89430aec367449b884a1afa24cc4270d2d10be2178518892b059425a4415885e16aa1f0c42707c10f7e21383de8167033c05944138846104a200c42308290f7621383dc81a71094200405b81a6016a046c0d1011902260688088810f0344043408b81a2022a202c42508090ffe21283fe88071094201438788520e1a241c4990905117e24c845e890f1284243433989360ce2249c495067112462498338891f124419c4477891e0ce20e8c47703a111d623a81d0819b079c34a405981a60162064c0cd019110ae21586ca8d4310bc35046ab81b61b32257c0db0d89015e0698056892f10a4355447183ce11c2186c42d061907de0f381f680bf036c02f40b781ae02da112c1eb04490e562188394872710c41c9439188620e420fdc1e703f50a060f6828084ff07b413f41f583ce07d2103c1e9040d08160f48204850707b4141428583da0a12111c1eb044508a60f5822881230364048422783d6089a208c42d08210fb621783ec884310ac21043eb885e0faa1f4c42f07d1107e215841e883b10ac20e440f885a103a206c42d0819111e0f38446813b0c1404e4461895e118223cc1d10672125c23c4615801e1852237c46f03a111ee0e8847b08f11b5e00f805d00811b561d183548da71a4c23342d18552080a13ec2d104f91b461a981f68d9f033c035815701190ea61d483548d9b049c02f46cb863e1082364c32505591b1e1368303069d0e2621483888d8b09d402f46c3885a05a41d683e88177035c05d46c1824e043a35fc18f080515c61cf85708d7b0b0c1918267069d1aee067818b005e02ca221c15b057e0ce4221808882b3056407846b9846a1aa6011803e8b3701ac17c8456888b12642224057823a098c02b4581873215c61ab835486d70dac1aa453985fe1aa429c840485570aac040454981ea038229cc4c108b7126422d450f8ae2152429c809b0a1d15c62c08571012e166a244c1f304950e2e244838a8b03026404a8580890b03d40754025804a121235bc0d105fe01a435444638942118a22bc0d108ad11ce0e8808b08e6113e257844e8d6b11cc0e846b381a2023402d84c7889e12bc220446d898e11b2229c49908a51ac601380068d53063c0594697874e1aa225dc3390887113c2578492886f10dc221445d898e117222bc08d08ae02ca235c27b0d2e04ba223c21b03ed10ee21d8446827b04f4235844c88af115c25d844c893f10dc24f46af81ba051a232c43b08c91ab606f810c890b018400344338866121411546ab823a098c1c546a983121012255c18f05fe0f8420284ab097312ec25c46a781be051a22ac43b08a91a962158327069d14661b783ec831b06340c281810a31063628a818d0a6d08260f482088173035c05c44ad8672104c262848e813b066406b809d0171029e08f810e814b029c00080a48427079c133831d08e2084c1a7821f058e07ea1cbc431072d11c6180830303f5095e23881d08427099c109834e83f3079c0fc42138426095a24bc43b093510d621a84ac887310e424b8338898b131c26246a3843e0ba2235c4bb08d51a8616583ea8b570dcc1f645a98b5616a40f2469f824a065c06f810a8d3b0e7c1aa469b86b20d5225ac197024a0792186c30d082112760d8817a891b109417f81d1016611c425d84568913074424f84a108e9112624e844889031234240447d88fa12d424445e183d608d40fd448b891a122a2d7c2330476178400685ae8d3308cc1bf4697891612342344695803e001a349c4b508f9) (ReplayFast.packedGroup 6 0x1d0413182b6815b04441a681e302e2036408884f3029a165c15f815b0992035c29880db09c603542b480cb023a098c0568057015602bc35940ad81b213cc06d84e301aa15a4044c0c3017e0ada02bc0c704c6047423c81d1015a02c4222845300ae02f404440c7823a031a17cc11d057e056c0c782f9018f031c06280c103a21114229873e85f3063c17f8263023a0afc0ad84790672030c05f843b00ae02a4068414d8992044406c84f301ae14c406d84e301aa15a41a581e1019607741a38545029a055c0a981550b06162c2c487390aaa1654287826306320be420883e902d61bb41dc858f05fe0af425642f981b213cc06b853101aa15a406583a5075e0eb42c986ed05f20aec18744c982220d340f1842902e30e4c2ca414d822215f42a2814d01b213cc06b853101aa15a406581dd068e074412b8453097213242c184a10b2605c420886ed05fe126a264c1110afa15140a680db09c61ce426482630b2915f606a856901ae06bc0d3850f0aaa162a2a2c0d7022214c406a856903ba0d1c0c3818f0b121c5c37644c981b213cc06b853101b6138c06a85690696032c0e8825708a612e4231858f02d605c42c982f9057601ac23c80c10111118e2298445057a16020b8c3a507561bb417f8404829b036c271811b023a160c39c85948223036c06a80cb01ae13c40a680950306137c088832d06660cbc15d82b9057a0afc2bb85790ae615f40b8819f0a1e068421a847b023604742a6859f0af510d61a580d502ae05542a68559075e05aa0d0c34b03c2035426584c308260ee41f483a5075617720cfc34103b20f1c210417181aa035c0cf81a50aba05662aa850e822303540a6809501b6137c0c184f103c2032c06b81dd02e2153408d81570342143c3a3857b0852098c1ef819f0aba15542be836502221acc02d80690882156421a846107c205641d286ae8223055c08d80d501ae07740f1802b005e02a427b808d0222114406e846302b10f7e0ab811b03a2151422283de834313c40ab80db01aa025426f811b0306032c1a681e3084606942a281d10152111402d82630db905c606a814d012a036c26f84f10196035c0ee834702e206840e2815302b605542ae857d0ab21ce42bd82630aaa143c36583b9079a15e418b8413099210e439d8717875a1042365c0d5012a036c26f81830696078436183eb0d961cec2bf8361074a101425f849f092d15561a081d905bb0f2421041a1829a025406a82dd0342067c2aa80e70ab90b760a6809501b6035426f834d03c60b7408e86dd872615ea2eec4050afd0b760a6809501aa0b742ac84f1019605c40c186b5089e11ec26181dd068e177420883b10bd215da16ec0cb029a02540b881830d6a113c16e84f08bd301ac04645dd829a025406a873b093615fa2cfc34d03c60dc41cb458184c2151e04683df8152016a0b8c0d50852109c2bd87390af9053627880db01aa032c06b81dd068e141c26d81a3029a151c2088171075a0eac290853f02fe055403782bb0b3e151428987390a8604741ef454582360f7e394808c82e30d1c0ee80d7029a151c20880d50a0e068c278834d03c615141ef83970a8616042f4818102fe05c428b85210dba144c1b285dc8dbb07740f186ac8bd3035c06d84db023a0afc0ad8427074a0d0406581d908f612cc3a5458181ae05342a3834703ba0ff638b840e87bf035c1a381dd081e10441cd84d107f60f661a081d90b0210820a6c0d501ae141c0d180db09b613c41a68185029a15142f583d906c21b741fe83f7057e056c21283410196076423d84b307bd0f661fe815b057e17ac1fb842501ae036c26d834101960d340f181d9072e150c08e847b09660f641efc74907bd0f6626183fd01a60f642f4874d873e0fe23a5c6d10e930ee42104747869a078c1c946dd8232047428b86dd0a8505361fe814d0e8b0fdc2f5446d875e14fa0a6c34103b210840c2842501aa035c28381a301b6136c27880cb069a078c1dc83c90a4e01cc0a983930a8604740ba846f08da05323a1c0db01aa137408e856a8e83035406b856d012e14d22a8c0d501ae1542274c0d501ae0364274809709dd1cfe02b80a901111cf62a280950af91cee04a82ff0afd13c606a80d701b213c404a84ec8923109c0ad82bf09220f7a39cc34d03c60dbc1cb445f80b210dc23a40c980e6054c22f80c88aa315442b7473783821cd61ae842088130c0c20446f7860a1bda157c31b055d0a660b483af07d90a5e14b8299069d1cce11982268e63065c0a1472f873e0fea37ec22704ca08a230cc39b080e0fe2134c2690729173e13283a30b9e0e8c30c86fd05051cb6378831d044d1cae06d80d504a2014a155c0d501b2018c1554729889e1ad2393c18f08090146135805082cb05940ae80ec8e4b041c0724723802a006c13a86aa8e43057407144c783d207ac1348254856f056c15f808b098e0162159c2b7067a0aca0d5c04903560322368c15b07b9041611a86d08203041408081e48e3f009c12882248e3b1c441ca827700311c6e1ae869c84f70a9413d40f781ea0d6407b80e30a9203b40dc815d085912be257816701c512be00a84af0bc90146090805100bd107618f83f108391c661fb871787f60e6c208471583f6089c0fb82c7063a0c04133834e8d7b0c6c35e430f8862101205dc30f01751c4e18580ba8e23)) (q (ReplayFast.packedGroup 6 0xc6405983ad075e0a842c982ff057601ac20280cf098200bc01884390b0a153c131837b0b2902ce06c84f302b605c40a9813909aa0d2c1e540af81b213cc26a834b074a02bc0a9815b02720f2c0b840af83ba0e9406c84f303c202bc034822a815f036c27180af0b0a046405580d909e601fc06580b306660cbc15f86bb02e2116c2be81d08167036c27180af0b0a00bc08c80d909e602cc19886b28167036c27180d909e602bc2c2802f0156115a057c3a501b6138c1a581e103ba02cc15080af023604742c18595085e05c41d386a70b1102be05982a105fe036c271802b030e16541bd859104be00c405780db09c600ac05982a1030e16541bd85910062036427981e103ba116435b822b828a16220c3c2ff084a02ac06d84e301b213cc06a856900fe0d2c0f080cb01ae0be4131817107da15f41b084970946129424f844508f60e4c0a98583027205ac2aa858f0a1e0af418c8492816702ac06d84e301b213cc015837906fa16542c8803105fa061c22c80b3045601a42c4422b83c207740a2418781b6138c13180af890e08aa055c07f005607240e5818b015e061c055818f0b0a16242cc83790b2a036c271826301b213cc1a5805b0d66111415d82bf0946164c0b8838906c20a62207c40504be10c21c5c11d04c60e2a1ffc0d701b6136c298807f0056046408e851706f20f4a1fec2630886125a1eec25f006210cc247433581aa01fc015861907b201bc04b84e90756159403585bc80df01fc1ec84e9005618641d280d501ae03bc287833507560eb4296806f0a3d0cd606a80d709fa06bc18a80db09b20d2c0f080d90aa20bcc1ff84b7097e131424f841307720fac1b08497066a14ca1ecc02b0c320e9403f834b03c2036c06a80d701b2026404d84d701de143c18981a507b214340c280d3096e12fc262849f08260ee41f58361092e0cd428443d981aa036406b84e507560eb428184f900df01bc2de43d381aa035c2a180950af50ea606a80d70a2602542a64397854e0dca1c9c15700b602bc23d4373869607841f580db01b20cd61b7830f86da0072153c34d03c60f8c1ca417180fe05c42cb42a180fe035406b86ee838f0d2c0f081dd068e01ac0348145053a161a0b8c0d501ae1cf209cc07f01aa035c2c5855b012e148a03fc02b01aa035c052807f0b4e04442e540ad8046089a03fc0d501ae02942e580d501ae029401580ad0c3207ac0b88227000206ac1a5834103c2036c06a80d703ba078c0ec80d907460e7c2e385cd0baa04e403f85bf0562052c153858d0a4a00c4270413983b207740f081e30b9a171c2e980d501b205240a88081054204e42d9417181aa035c052802b046605c20d5c3f907f60d040ec81a78e6a11aa0c4c35d06a905c600685c88223008c11d822681df0d040ec841e8163036c06b8023007902b606a80d7014a175a015c0d501ae02942e880d501ae02b4015809b01320364272834103b202c4077842107a20f4c041850509f601dc2e140ef83ba0d1c38c85ea816307741a380b108221d141a381dd08220d040ec80c788421d3420f40b18162035c056802b0136036c06a809909ae1d1c2848263023a10a406c84e501960e94063850d05e6061420284c108720aec15c82bf0a06141428583af033e13e428781550669031e056802b0136026406b80d5068e0774207839b099a0d52058c0ad0056026c06b80d5013213341a081d906220c4c28280c70a1d00ae06d80d5069a078c05884dd0056098c1c9856a80570d340f18393015a13a40158741057e032c06a80d7016213f417a80ef0222143c1898188822302b4274802b0e820afc0ad80ef01aa035c05884fd05ea036c26e80cb069a078c0888339072605c20c4c33902b6036c26e81718e86053622a843b0a8d044605680d501620c442b380d509a60d040ec80c788420f441e78354805703bc06a80b1015a035c0a6802b018e0c441898567033e143a077c0d50162134c06b81dd069a0d1c0f18429084610942b5850f0ade0e5c1ec84108057035405880d709fa02b4274834b03c20aec15c82bd0aca159c2af819f0a1e04443a1802b01de0fac1f68299079a0eac2ab855b0aa20624034815503521232077c1110e8603540a680db09ba0d841b9854b02ae016c220846101dd00ae06a80db09ba035c27e834d068e00ac01884890ac104461a681e30221053606a80db09ba0d340f1826304c215ac2af811186da0e5a063c0ad01aa035c05884fd05ea032c21c83390982115405680d501ae02c427e82f509d207741a380c7074a104424d8550818f035406b84fd03ba0d1c393856f08220eac1d685650aae05542f440b183ba0d1c05883fd0e8a02c606b80ad012e0d340f180b1072614ca058c0ad012e035c0a6851b01b6136418a84e9068207741a381d9084204441dc8741057e02c4179853708220e9406386d107a20f4c254852f0a46117403c81aa829b02b404b834103b210841dc81110e8202c439b80c6816302b427482bf02b6036c06b809709b2098c08e842901620c5406581dd068e078c248847908720d94258851107ba0e942088551031a0624356851e8223035c04b84e901aa03642aa819f0a46020c03985c0818f035c26781dd068e0bcc17785370a5a0ea420840b181b6035c056809709b213a406a81c7035e030c05f81a70a1e148c3a385550a66) (q (ReplayFast.packedGroup 6 0x7841f483ed06ae0d541e183c1073e1bac04185c48093098c130856b06da157a022c03100fe0d2c0f080db01ae012403783ed008a012c27484d900e6015c13182610a660db4294405781b6035c26c85110236015c02c407381b6035c26c85110236055c06a84fd03c20d2c1f683610196077405e80c300e614cc21484970716128c252845308ca021c07880dd0276051c28f407381b60364187405781b6035c26c8511023607841a583ed06c2036422284a307120c3c299404b83c20d2c018806f07da0d8403f80db01aa035c06c809b09ea012c18785088097035406c80d700fe00c404d84e501b6135c08d815704c6125c25184a5088a119402d800b01e1011603f8031009207841a5806f07da0d84022816b00ae036c06b84e909b214cc025852880af07841a5803100de0fb41b0807f01b6035406b80d90136135c272850909fe012e08e8263092e0af425184450906016c006820e8093035406b87410136142a022c0310696078406b80450a6a01bc2174045806201fc1a581e101aa035c04d850b07b210ba018c07f0696078406d80d7006214c426d80450236047428983d3009205c4217836f054e0faa024c031008a035c06d84db0236144c08b851d039a035428380d909da0afc024808b00e60252024c031008a0ffc15080d701b6136c08c8517005601fc298811d07a60dec29d82fb03961bcc2264047817a031425d808a808b035406b80310a0e036427680db09b614c4268807f008e015c05e80490a3a02cc02581c902fe14840558171057e022c01580d700621344023805701aa141c06d84db009214740598531009605fc29080ab02e201fc0c0851706f20f4c28780c5008a068c2258451098a127c057838906ca0ea2025c0d501ae01fc01884d1008e015c28380db09b6012428e80b30a1e108c06280bd0a62068c06c84ed06960784065807502e2012c23786b5098a113c209808b07720aec1f483ab0a7d02ce1a081d90e6e11ac20f40af81ae104c1dd809581ce149a03ac2bf02b611ca035c44f0115015e023804501ae00c429880d50a0e068c06d84db00560d2c0f080cb00b2111402b806b02e20fa402586c30c3214842d1817f03a101ae06b80db0062136c02280d50a0e036427681e103b20adc038807302a2149a02bc0d701b600c426d804500b210f426284450a62035428381a301b213b403f83b900ae05c415b807300ea0304293854108260f542874057808e035c018853101aa141c0d184d10196012c03581d102fe148405583bf00ad01ae06b803109a201fc06a84230b46143c1f78057878a0d52025c0d901ae00c4276815302aa149c29085550155011e02280d7006214c403f80d50a0e068c06d84db00ae0cac035850f008e016421e804b098a1b92025c0d7006214c41508185084a035428381a301b213b41a581e1019610fc22284b903a2034c0ad83a507d205c2023c06b07ee035406b807f00ae00c415082f70a7e0bec2a7850701b6136c015834b06820d341a38047017a012c2e2853d04b609641558233053501ae06b803109a20d040ec806b0a7a1c2c20f839f035501ae06b80310542015c06a832b0a62061421280450a0e068c06c84ed01b6136c065804b0192149c2aa817102b6117a02bc2a101ae00c42988185084a011406a850703460364276807f069607840658403096e130426184c508f6054c0ad81550a4e05c429085550a1e0c64209843907720aec23683e8808b035c018853101aa141c0d180d909da036c26d807f0056032c0f183370662097c131825d0a9e0f4c29e837b06ee0a840c68403098611ec0ab815b0a2605c41b78268806301fc02b80af006205cc035403181b6035403f8057012a137c01580d7085210941e9857f06ee0de42ba804500621672057c0db01aa01fc02b809509be00ac1a080d703b2046408e84f707a60de406380db01aa01fc02b809509be04741e9802b01ae046427b837907ee05d42ef406b81aa01fc02b8095030613c406580d700d60cb419782b905760afc15e85790aee05c42b9819f086a143c23d81a080d7035403f8057012a13c406b806b02a6056c0aa855d02e215642aa850f01560a8439d849b098212dc26280af062e15e41e683730d960f4a057c0db01aa01fc02b809509be032c21c826308260f4c1dc837281570d2c0ee83470d860eb4397840c80d7036c06a807f00ae025426f818309e2032c23a825703a2127c231806b07be01fc02b809501aa15342b9834d03c60e1c1e983710729022623583f880d7036c06a807f00ae025426f81830056035c12f82630a9e0f4c1bb86f50541015e06c84f3016605c415f842700d602ac06d84e301aa15a403f80cb015e165408e82630112015a057c0d50ad2135403f834101ae0d340f181d9015e06bc2878395083e15c421040af81b213cc0598171057e01ac05780ab01b6138c01580cb069a078c067818786c20e52067c42709560f842cc84b306f211ec08c8584816701ac05780ab01b6138c06c807f06960784065857d016616841f6836107161654217830e816701fc2be806b015e02ac06d84e301b213cc06a85690056032c06b861901de143c21183970b2a047402b847b065e0aec2618593080a0eac2cc406b815e02ac06d84e301b213cc06a856900fe00ac06580d7039e054c0ad8155027205c42c485550a1e) (ReplayFast.packedGroup 6 0x1082015c07f005a05cc06a80d700fe00cc2878045006200b404c80d9013613940ad82bf01b6135c266842700560d2c1a080cb069a0764023804909ee060401782f305e20bbc28685010a060ddc284838b06c20d8c27f841f084207cc235835b043900be26180d50196035c19c8403005e1432024c0d701b6035426b80cb00920ce412f82630a020dec284404981aa035c0254047808a01fc018802d0132035406c80d7013613940ad80db09ae109c01580cb009213dc023804b85e60bc4286837d0a01011e03f80d701aa00c4016809b013200cc28784cd06820764023850d034e107a024c181023211ea023c04500fe00c4016809901aa036406b809b09ca056c15f80db09ae109c01580cb030a100c23d84c1023a046421c850909ee097c1bd85008067011403f8031005a026406a80d901ae026c272815b057e036c26b84270056032c18981a500661434179818508061304261843908f6097c13181190a0214241bd84f6806700b40d280310626011403f809901aa036406b809b09ca056c06d84d7084e00ac065803305e214041bb837d0a1213dc08e818108f6132c2004033805601fc018802d0132026c01781a50626011406a80d901ae13940ad82bf084e078406581d908ee0ce4262845508260ee41dd84fb011601c40a8402f81ae036c06a84d704be098c28083770a1100b601880d501ae01fc015802d0c3200bc04b80ef0a1e0c4c06d84dd05ea011427482bf084e032c1ee803100fe00bc04b80d501ae00ac016861901de143c18982f5074a0114274815b057e109c1a681e30ac200cc1bb8551030e12aa019c0d501b61374065856b0e8601ba017c0d501ae01fc015802d0c3203bc287803109fa0c5406d84d9074a0114274815b057e109c065802f006614cc02381cb023214541bd83790a56103c2a8404781ae032c27480db09b2035427e8315006614cc0d7804b008d00ce08e8263008d00be06b807f005600b430c803109d20bcc17785510a5a0ec428f806d0b7900b6022807f006213a40ad82bf084e00ac06d80cb01ae00bc18a809709b200cc299811d04c600b428a804705e60bc42a8837d0a5500b603f8031009200bc04b80d705e214ac177852d01b61364019853304c6047402284e902b60afc02b80bd0116114421b802d00b5015e06d80d709b2098c08e834b068e016422284a3092e0d8c14f81f30a51012606d80d7006201fc017809709b200cc2998263023a0c5402284e902b60afc21380cb008d00ce06b803100fe00bc04b8315008a13a415f84270056032c03980570a22012419c84390876130403a8515006601ac295407580e6035c0f081dd06f2154424c86a70a3d00ce06d80d709b20464019805a80d701cc06b837b06ee06342018550809300c403f802f012e035c02b851101b61364130852906e2012202bc02b00fe00c402284e902b60afc213809701ae036c26c80cb09d20c54039805704be14ac1bb855106f6063408d804b080602fc03584bc80e7035c17982f10aa20ddc29540578236011e023833908760162025c0db01ae1364065833104be14ac1bd8377031a154423d84c3080500be022807f006213a40ad802b0696036c06a80d7068e137427e804b010e097c13185610ad60dec1bb84f707ee062c01785b1096a090414f856480970354025854b01b61374022803100fe00ac1a081d900ae097c13185610ad6108420f83770e99015e27480d501b6137408d80d709fa0bd4269815b057e0d040ee834703b2053426184a50936154420683ef00ae15ac024835506ae108202bc365092d012e06a84d301b6137403f802b01ae0d340f1804b0e86046427b837b0ac2097c04380750729012e01880d501ae13f417a80db09ba011403f84e902b60afc213802b0196012c287831300ae157c039808704be098c12e85610ad6158c1bd83770e0a13dc2a885530316100c0d686de810f01fc01880d501ae143c18984fd05ea011427482bf084e0d2c1a081e1019607741a381d901b210e4260849b0aa2103439783fb0746071c068807102a20ac4375407381aa036c26e80cb06c20dc4043405784c2015a025c03101aa035c27e82f509a6036c26e804500fe13a40ad82bf084e032c025807306c201d4043c3fd0ad501d61a081d906d2108434e841e80e7035406b84fd01b613741a681e300e60e542b54073819601be1318057829a0ce2025c0d509a600c41a081d90622159c210841f079e0f440444049869a078c1ca4045806201fc1a581e101b6035406580d701b2011404b82f501321374277856d0096015c0b583ed085e157c1b080490ad61d0c15e8429092e128c231843902a60c4c0ac813880af012c018807f008a025c06a80990ada0d340f180570e8601a61b7839480af0e94022807f0062026404b80d50ada0cd42a8818f05ea00ac20284bf093e12dc26280d70c3203bc28783130096036c26e834b03c2015c0e2841307720fac1b0836f00920e242b54057874a011403f80310132025c06a856d066a15440c782f50056101426180d70c3203bc28784230096032c23d8057035204e202bc42301aa032c23d81ad01ce154a025c03100fe011404b80d5013215b406c84ef05ea00ac2a5804b074a186419a8551031e101425e844f094215941d7855700d216f2025c07f0062011404c80d901aa025c2b684d30696)))) (q (q (ReplayFast.packedGroup 6 0xe6c20383b3070209bc03480e082af0e540eb817a809301240ab40f9880e0e6c07c82e1063e0fd40c8849c81f30cf40658619082e01ac0b1838f01f20dd20d3c2e3044506961198185058e07ea03dc02300f6001a03ac40703ee027403a837e830f105c0c383ea825704ac1ca416d859e05b41f541a3845a02320a3c39b028d032e1cd80ca82e30a540b8410d807a009c086824f0de106860138086833b0a4c0464041807e1bdc02040fd86a20ed2076c24f04490366183808c81370d440764033829600ca01ac0fd006901ae0c8809a809b0c8c06c403586b203ac0f3821b0d2e111c035801904e2001c0268035033904ce16886d30265067e00d801504ea08720afc12b02be01f2034c12b00d10676090805e833704ac1b8871083270db4350418f87ce02320c6c01f0dae066c01f411d832206cc03e40ed81d603b407180e1037204720c5c6f10e6602c40c2418984ce02320c3c1df072905f616b822682ef064c0bd81d702150536151846708d21a4c2458176801b0e7414a800d050104ee0c8807c801b003409d411d801a0472091c00d024504fe006814c8133003404c409b801a026a055c00d0155021e0068086812b003404a410d801a0a5a080c00d020101be006806e81b7003421640d9801a166a06bc00d05a90356006813e819300342f340b1801a084a04bc00d09290236006834e80fb00340f2407582521c42035c08d0d9a01f404b403d804e01aa015c4eb0a49008638482e3000208a200bc3a304fd0036383800d01ae036c00b86b9030d005e38380170016062a00bc1e103ba078c0ec81890b51003600b800d031e05f41a68347004202c41254021802e003411d810c802f07741a3834d001a091c0c780d5004207640bd834b01b6036400b800100ea05f401e82450056063410e81e101921c941aa814506b6055a0c7c5b7001e1c1c2ec400d81b6035c00685e3031e1aa42d6418f831e00362f1800d01b6035c35480110b490436086800d031f00242db410d821a16b20bbc1770db500f6001803c831b036c06c801706d600520c5c00f0b49062600485b481ab036c06b803d01aa00fa0c3c5b9001e176a0c2c23303ed01d60158341068e0e8c1748074819303240c2402b86820d1c176802a830b176400785b68193004c064417d81aa0436008800d0b4900ae01581dd03b205f206ac70703ba078c086823b030901d61a5834101aa07741a681d9005601d40bd41858026176a0c1c02700a9025e1648096830307ec10e417f824e042a0a8c15106ba03aa096c277025903fe07f80e0821f0494087409b82ba026a0b9c4070c320fd418f830105d102e618580b8825b04b402f4171873a0a0a019c12f08ce1a4c01941238372048c0f2416b87360edc1d982cb02d20faa0b2c38306fe0674184840c81330d441138283050a0c1c160809882c31a7c1ba413b827607e20a9c27306fd053637e86a5045104f60c88142827707ec35e828281ef08d40fb40dd83d61b52039c1df00e5033e00680ce80ff00a403f40c580520312068c19302f5032e20383f2811b0d6404640c9802216d2059c1eb0d6101660138058813b101c1c2407b80020272021c0110085016e2038380808718b405980cb008618dc03d805a816702cc06480cb054618cc31d828b041a14e2065c14d0b7603da064c043000a1c6c31e40b382a6189a051c0050e35023607e80ec80f71b8c11d840706fe0e1409482688087010c03d8011027501ee05180110026184c06482a5000a02cc23484a702c2083406e80cb01a211fc320828908920564321814b077a04cc03d812f07b605fc09e808c82c3012c31a40c982a60582051c0110c2d010e049827903de004c0088613019218c431c8111020e1b8c02180a282c3004431440b38902122c05981f104f5056e1cc83e3076505661cc8188813b044411d8107013a1c920abc351080e18641fa870103ae10aa0aac1c30841054e0088141029b004c308413b8276182208dc407023618620a3c407076d05061af81388277018430641398e0e1c3c24280f50a9203b4071811f037205940f2411d82ca10b208dc3f3023306dc210411782820392084c169082902ae11f80aa81e30b9c088407f85ce089a02dc00d0bed016602d871f04a21c0c03f805881a7004406940ef825a04ac00c40e7801e186a06ec20d0165031e00980c681a717f4067c00b019d0346059847d04f5033e004860e81970a94145851901650326064800d0012188a064c5ff002217ea063c00d002217b2062c2e70451010e0008239008602b2061c21903e903060078624817f004c30d40af815e005205ec30d07f102ce1528200815f024416680188157090c1a7403d81ae036c01e40a3863a0baa021c3050085027604e8042813706c40f2409984521bf437d409782c2024204ac10902060792045c301060e089a044c203049a09f4114408785c61be42e7822880ff1af411440758042028a039c0f5095d01be38a8224808b0994022406d82be1c82035c2330e59016e013872a80b30d7c1044057864e131a025c70701ed01260db841c808f0a8c28c404584ce07da019c2a9040100c60b38144805f041c070402d845a07dc133822480570d0406a80d703b201fc019850f018e035406b807f0066143c018802d0136026401583110a0a00bc266846b01dd00be1a081d907a2) (q (ReplayFast.packedGroup 6 0xcfc069404d81ee08cc01a801901ca030c0fb81fb009a0d4406c822303361c140754047854608cc0234079804e01e411441058002025c0c540f784661afa023c18503f6082c143804704010396119801901ae07ea04fc02700f2027c11240c7801218b2022c141008a031a067c00b0c0d01ae072801300d5031e06780c6808309ac02040cf802616aa063c6cf0ca1006e00d80c7019e17ba072c6530022184a06fc0e3021e0392069c28f01a5035e14780d681b308cc0b240c98e22037a05cc233070900fe0fd80b9007d017e007862e803b0fcc00e83f880b70e6c02f817700b502fe005860080430e6c2038020817b003c31640b1801e02fa04cc3a305c6000437c8229013208c413f80c903f102b605880f6815702f40ca4089891612041518088814308d405682df004605f40504099874608b4183823305c6026400080d881330b8c0b8870901320c940ca4081846a02ac04040a1814203da04ac00b0129035605081f680f701ec08282350dce02c4056407b804604142f086e7005a01ea05ec42103a606dc05e40cb81960ad406a41038c9a003c30540f9826e04ba050c219014103661d1824b04920a54147813f0329032e13280d881230d24048403781960c9c01b40ed84e6061203cc24f00f1037e0c2839081b7008c0c540d785260134046822701a2000414240c3851e030a06ac0d7002d0266160819c80cb019404c40d381a60a4c0d3818903ed034e11881a281a30c6c19182228157009c07640a1842e023204cc02905ca0262026c2db0099027e11b822f0119027602e818c812f009c11981a50e6607ec238810d0539025600785f0810f00a40328086807300e436c408b83d61ba2041c6fd044e08dc04640818002178407b86e700f7022c163807984a6023203bc16f026501ae0078622809b0b4c046404586be081c10a8045009a0812022c0450421017e0b9800280af06cc068405583d601ea024c00506a900ee1948154806f0e6c08d401b801e034a00cc217047a07da001c39b080e051c00d83b302d200640948037000605641ca834907d500860e081b307e90076192811880330e6c00c80030d350066203837f028e006c0cb839b076605a400c83eb02da05ac1a4802100ae012401d823b00aa1a7c00e4055824e017c03e802703860152024c407003205ac0a3839b076605a41f5837f00920fe410f803b828e006c0cb839b080e0ecc0b481f9007601e2024c0210736101c1d9814702d200641f5833d023100861cd84070766051c0b4801907d60d241a1816b06fe006c06580810092008410f81630d8a091a010c39b080e0ecc00d801902d605b403b839b028e101c1d9816900360dfc00c810907d60fd4065816b010201240b68003032e01f403581b5010607e403c80210442019c00340818196101c1cd83f5028e006c1d9816905ce03540fc810300f101de09281270039014e03380b280330564001c01b0736101c1d981eb03d2079c0f68003006e014c00c807680f30d0c1a4824680ef0fe41fa831f05d20d14181837f00d304a41ca405380f209b40a94019806e0e6c2038147076605a400d800300921a7c00c837f02521c7200cc16900921a7c0f681e703d6065c02980cb036e04040bf801880a70c0c174833f048d01260cb803b820e050a01bc14700360e6c20383b302d2012c3984003828e006c0cb839b080e0ecc0b4803706fe01240298003032e025c06f803a80af070406d40038736101c1d9814702d2006c0cb803706fe01240298731000a000c080802f017606dc0e180a08077001400181d7036e070c085803b0141014e0f381eb080e0e6c1fa80cb02f20c0c04a82468093101c1cd83b3028e05a400d8197006e01241fa817900a501261bf826d047e0d241a981690092014e0808730809305a420c816107d500de203839b0252035403e83f907ea106c20c82d9006e0d241c683ea806f063c1ca401b8736101c1d9809d070209bc02481eb03da006c01b8329038601a41fc8409011a0f942154037880e0e6c1fa80cb06060c8404f82e880370e6c20383b3013a0e04137804903d207b401b800506a6051c0b480530036015c1fc83f5063e06f416e4057832206c4091815f02a1014e13784070736021404082cf00a60fd4065819100d60c0c1c7808d05c2055a029c169037a0f240c980f9084100de162803701960f1c364403786060c6c046401b828e0e6c20383b302d202741c08049006e01dc00d403783d207ac1378407073602ac01b83f500a60c7412a4053800601540298121023900de13781eb03ce0c0c12381ed000a000c02b831f07e2014c1748037014102ae00180cb0c32015c0c881b700aa014c090807c80ef07b40f482b3058a0abc1e380ca80370274203838104de0e6c1d980770036056c1f3811b0606023200dc0ab0736101c1d9809d070209bc02481e903ce01e400d40ab813a101c1c0826f025501e6165821c8037006400d812d059e02aa03bc04906a60274203838104de0e6c1d9814702d201dc19e818707ae0faa03bc40707020e6c1d9814702d20dbc1c780e100ee0c7c09e83f480ef032c30c841b027500ae01584e700f201dc27241a98106019a024c39b00920d520c3c33d030d0126203838107360ecc1b3806907f20fd41e2804882c70c0c18e86a280d3051c1cd8407076606440b48143013a) (ReplayFast.packedGroup 5 0x193c0548604808303d4071870f00aa00d40598013028900be036814f020100a633f8041001a03d4017802880830d7409c835d0b5e001201fc027013e0b4c041403781e6040408b8036807b19cc00886368077037c0cc8713017607ea01bc07d020203fa01ac67500861a2a014c0c70c01007631f80090c0d006e1fd803b01490066070870d0d82005200bc33d00f1004e0398000801f0074000400d801a0002002c0050001002e34c80ed00d1000600b805b017a003c00980170002002c31081fd006a1a4400c80368017003c00986210746003c07286368003003c00980010c46000400580db0d21002e067800183d61c6c007800b0026000400d85ef01e2187a00dc07f001e002c01482350be9000600b80010026006c00781fd0c3e008c088823b0dc60b7c020825a8003003c0058017007a041400085f4807b003c005808b016a17e402385f2806f030c07b8185034a08cc03481810612103406c81db019100a6014818a803f07ac17380c50e3600da00bc017008a003c313400180021b9c11a80ad044d0076006801d014602c200ec00d06ba00141d080490131005e0228658801b0074006801701790076006801f002f001400b82e300ea007200bc005002e01aa00ec1110035005e119803d03f60a4c06a400d801a19fc1d28016801b003400b805f0cb9005e0028045004e02cc031869107460b8c37c82290dfa094c0658343015500360228691002e003400e8615008a1a4400b801d018201143488017003a004c0028691002e011400e80630cde1a043158645052a07e409b820b0065003601f8691002e004c073800d000900fe3488017003f011400ec05b0ca9005e002839d008a0b8c04381a1004e037437c82290dfa018c12980cb06860a4400b801d058a102c07e814303aa10840bd8718800b011400280d30cfa1a2404b861c800b001404a80b90cd2010c0828666800b020433b8081012a027405c8005008619c2002c0d7000a1c6c00f86850296053407c862c803f035c002871b00c2024c0ba86850c8e0a8c3168137026211a4245828d0d0600d400f803e80c3040c0308646817319fc040c095013a020402181050d9d02060218673010202d60058602812b02c432c80b5019a0252058c0b300b602c406680be80f30b7c03c4069817201a434c40d78d161a1c04c80430cea025c34840d380b6195a04ec05b0cb10266059868680eb0684040809880bb07b403186b080b71a54069865a807f016c001401f83ce0094120801f00ba027401f405b80ea016c0f980ef0dfd034e33080d301861992069c66103ce197c02386630e361992026c04d018708cc1d186c701ae))) (q (ReplayFast.packedGroup 4 0x2e09a81eb000e05240ae812f08d2022434486f900c600e405740098046180c0048636800b000c01480590cf207ac00781390e360d4401480030d1e19ac02c8679001e07ac31b80110ce6028401d800505ce0314012801b049a01dc3244005800600a4002800b0c92016433c800f004e0284037802d0462005c04680f5011e0062005c07100a5001603a803c800700a40018005001603741ae800c801700a40018005009a01aa001c02900aa03d4025870f0a92038c001804d0466025c00581fb0e460ec4018400381ea038c09a85490096011402a8013006e03cc00f801d002a044c07481490376060c1268253007e0a44001866d0cf619d409784670d2607fc106868c803b03d401b854900aa00bc07480210039007e07a80f3006e04e41ae83510a92012c0228055003e00bc0748113037e0084391803502da023c04282ad0676034414d837d0765007e00a80b3006a007c0334015815e1c8c04886aa802703d42a480e302720d44387804500aa00ac019804b01ea0514009816702ba03ec05985e5002a067c028804f058603140d44033810e0b8c0a2801302ba03ec02b86e106fa0fe2015c0f501c604d409c835d0e1e012c02280550cda19ec0208065016e0514009816702ba03ec02e85e5002a067c325820b009e0b0c01580330c7a) (q (ReplayFast.packedGroup 1 0x1a440028001000600a40f580f5013619ac004800706aa1c6c38785490282038c3478679001603a4053811f00f6045433981c10366010c1fd82e30d11) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13629 : (runProg 5 (evenMask 217) (s13629,get4 s13629 0) p13629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h68 h74 h83 h85 h89 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s13629 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3180 u54 54) u61 61),(R (R (R Z7012 u37 37) u55 55) u119 119)⟩,⟨(R Z560 u67 67),Z2133,Z3649,(R (R Z7810 u37 37) u54 54)⟩,⟨Z1134,(R u112 Z2375 112),Z5064,Z1134⟩,⟨(R u32 Z1521 32),(R (R Z2782 u114 114) u117 117),Z5306,(R u32 Z1521 32)⟩⟩,⟨⟨(R u65 Z225 65),Z1906,(R Z3262 u119 119),(R (R (R Z7253 u55 55) u74 74) u119 119)⟩,⟨Z665,Z2189,Z3830,Z665⟩,⟨(R u96 Z1235 96),(R u112 Z2431 112),Z5122,(R u96 Z1235 96)⟩,⟨(R u32 Z1574 32),(R u113 Z2933 113),Z5943,(R u32 Z1574 32)⟩⟩,⟨⟨(R Z296 u66 66),Z1969,Z3394,(R (R Z7291 u61 61) u74 74)⟩,⟨Z737,(R u112 Z2269 112),Z3878,Z737⟩,⟨Z1351,(R u112 Z2476 112),Z5178,Z1351⟩,⟨(R u96 Z1607 96),Z3028,(R Z6274 u54 54),(R u96 Z1607 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u48 Z2048 48),Z3510,(R (R (R Z7557 u54 54) u55 55) u119 119)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2337,Z4843,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1445 96),Z2628,Z5259,(R u96 Z1445 96)⟩,⟨(R u96 Z1653 96),Z3078,(R (R Z6556 u55 55) u119 119),(R u96 Z1653 96)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z1817 u67 67),Z3190,(R (R Z7187 u61 61) u74 74)⟩,⟨Z588,Z2138,Z3699,(R (R (R Z7823 u54 54) u55 55) u119 119)⟩,⟨Z1141,(R u112 Z2386 112),Z5069,Z1141⟩,⟨(R u32 Z1532 32),(R Z2865 u55 55),Z5603,(R u32 Z1532 32)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1923 u117 117),(R u48 (R u32 Z3284 32) 48),(R (R Z7264 u61 61) u74 74)⟩,⟨Z676,Z2209,Z3858,Z676⟩,⟨(R u96 Z1242 96),(R u112 Z2437 112),Z5138,(R u96 Z1242 96)⟩,⟨(R u32 Z1579 32),Z2978,Z6046,(R u32 Z1579 32)⟩⟩,⟨⟨Z308,Z1974,Z3427,(R (R (R Z7388 u54 54) u55 55) u119 119)⟩,⟨Z749,(R u112 Z2281 112),Z3885,Z749⟩,⟨Z1360,(R u112 Z2481 112),Z5186,Z1360⟩,⟨(R u32 Z1632 32),Z3032,Z6310,(R u32 Z1632 32)⟩⟩,⟨⟨Z471,(R u112 Z2064 112),Z3560,(R (R (R (R Z7708 u37 37) u55 55) u89 89) u119 119)⟩,⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z2343,Z4910,(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u96 Z1452 96),Z2661,Z5263,(R u96 Z1452 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3101,(R Z6682 u54 54),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z1845,Z3210,(R (R (R Z7211 u55 55) u74 74) u119 119)⟩,⟨(R Z614 u74 74),Z2165,Z3759,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u119 119)⟩,⟨Z1147,(R u48 Z2402 48),Z5077,Z1147⟩,⟨(R u96 Z1546 96),(R Z2888 u119 119),Z5720,(R u96 Z1546 96)⟩⟩,⟨⟨Z262,Z1955,(R u112 (R u96 Z3310 96) 112),(R (R (R Z7271 u37 37) u61 61) u74 74)⟩,⟨Z680,Z2238,Z3863,Z680⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2462 48),Z5143,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1599 96),Z2991,(R Z6098 u61 61),(R u96 Z1599 96)⟩⟩,⟨⟨Z336,Z2016,Z3436,(R (R Z7527 u55 55) u119 119)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2295,Z4172,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1409 u89 89),(R u113 Z2512 113),Z5217,(R Z1409 u89 89)⟩,⟨(R u32 Z1642 32),Z3042,(R Z6330 u54 54),(R u32 Z1642 32)⟩⟩,⟨⟨Z512,(R u112 Z2071 112),Z3615,(R (R (R Z7744 u37 37) u55 55) u119 119)⟩,⟨(R Z1015 u4 4),(R u48 Z2350 48),Z4932,(R Z1015 u4 4)⟩,⟨Z1472,Z2673,Z5267,Z1472⟩,⟨(R u2 Z1727 2),Z3147,(R Z6908 u74 74),(R u2 Z1727 2)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 Z1859 68),Z3250,(R Z7248 u74 74)⟩,⟨Z628,Z2179,Z3763,Z628⟩,⟨(R u32 Z1215 32),(R u48 Z2411 48),Z5100,(R u32 Z1215 32)⟩,⟨(R u96 Z1557 96),(R u113 Z2921 113),Z5745,(R u96 Z1557 96)⟩⟩,⟨⟨Z289,Z1959,Z3337,(R (R (R Z7286 u54 54) u61 61) u74 74)⟩,⟨(R Z720 u74 74),(R u48 Z2249 48),Z3874,(R Z720 u74 74)⟩,⟨Z1317,(R u48 Z2471 48),Z5147,Z1317⟩,⟨(R u96 Z1603 96),Z2999,(R (R Z6202 u37 37) u74 74),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z378 u4 4),(R Z2027 u119 119),Z3455,(R (R Z7535 u55 55) u119 119)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2331,Z4757,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1431 32),(R u113 (R u83 Z2605 83) 113),Z5242,(R u32 Z1431 32)⟩,⟨(R u96 Z1646 96),Z3054,Z6362,(R u96 Z1646 96)⟩⟩,⟨⟨Z531,Z2083,Z3619,(R (R (R Z7787 u54 54) u55 55) u119 119)⟩,⟨(R u83 Z1022 83),(R u48 Z2361 48),Z5060,(R u83 Z1022 83)⟩,⟨Z1508,Z2775,Z5298,Z1508⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z3156 u117 117),(R Z6915 u74 74),(R (R Z1762 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3182 u54 54) u61 61),(R (R (R Z7027 u54 54) u55 55) u119 119)⟩,⟨(R Z563 u67 67),Z2134,Z3658,(R (R (R Z7812 u37 37) u55 55) u119 119)⟩,⟨Z1137,(R u112 Z2376 112),Z5066,Z1137⟩,⟨(R u32 Z1522 32),(R (R Z2783 u114 114) u117 117),Z5368,(R u32 Z1522 32)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1918 u117 117),(R u48 (R u32 Z3274 32) 48),(R (R Z7256 u61 61) u74 74)⟩,⟨Z666,Z2203,Z3831,Z666⟩,⟨(R u96 Z1236 96),(R u112 Z2432 112),Z5127,(R u96 Z1236 96)⟩,⟨(R u32 Z1575 32),(R u113 Z2936 113),(R Z5951 u61 61),(R u32 Z1575 32)⟩⟩,⟨⟨(R Z298 u66 66),Z1970,Z3395,(R (R Z7292 u61 61) u74 74)⟩,⟨Z738,(R u112 Z2273 112),Z3879,Z738⟩,⟨(R (R Z1354 u74 74) u89 89),(R u112 Z2477 112),Z5183,(R (R Z1354 u74 74) u89 89)⟩,⟨(R u96 Z1608 96),Z3029,(R (R Z6278 u55 55) u119 119),(R u96 Z1608 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u48 Z2050 48),Z3512,(R (R Z7562 u55 55) u119 119)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2338,Z4854,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1446 96),Z2645,Z5260,(R u96 Z1446 96)⟩,⟨(R u96 Z1655 96),Z3080,(R (R (R Z6614 u37 37) u55 55) u119 119),(R u96 Z1655 96)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z1818,Z3191,(R (R (R Z7198 u55 55) u74 74) u119 119)⟩,⟨(R Z590 u4 4),Z2144,Z3704,(R (R (R Z7829 u55 55) u61 61) u119 119)⟩,⟨(R Z1142 u85 85),(R u112 Z2387 112),Z5070,(R Z1142 u85 85)⟩,⟨(R u32 Z1533 32),(R Z2866 u54 54),Z5658,(R u32 Z1533 32)⟩⟩,⟨⟨Z247,(R (R Z1948 u37 37) u54 54),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7267 u37 37) u54 54) u74 74)⟩,⟨Z677,Z2230,Z3859,Z677⟩,⟨(R u96 Z1245 96),(R u48 Z2456 48),Z5139,(R u96 Z1245 96)⟩,⟨(R u32 Z1580 32),Z2984,Z6048,(R u32 Z1580 32)⟩⟩,⟨⟨Z309,Z1976,Z3432,(R (R (R Z7394 u55 55) u61 61) u119 119)⟩,⟨Z777,(R u112 Z2285 112),Z3886,Z777⟩,⟨Z1376,(R u112 Z2483 112),Z5197,Z1376⟩,⟨(R u32 Z1633 32),Z3034,(R Z6318 u37 37),(R u32 Z1633 32)⟩⟩,⟨⟨Z472,(R u112 Z2065 112),Z3564,(R (R (R (R Z7723 u54 54) u55 55) u89 89) u119 119)⟩,⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z2344,Z4915,(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨(R u96 Z1457 96),Z2664,Z5264,(R u96 Z1457 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3103,(R (R Z6686 u54 54) u61 61),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z1846,(R Z3234 u61 61),(R (R Z7214 u61 61) u74 74)⟩,⟨Z618,Z2167,Z3760,Z618⟩,⟨(R u83 Z1191 83),(R u48 Z2404 48),Z5083,(R u83 Z1191 83)⟩,⟨(R u96 Z1547 96),(R Z2890 u119 119),Z5733,(R u96 Z1547 96)⟩⟩,⟨⟨Z263,Z1956,Z3331,(R (R (R Z7279 u55 55) u74 74) u119 119)⟩,⟨Z697,Z2239,Z3864,Z697⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 Z2466 48),Z5144,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1600 96),(R Z2993 u114 114),(R Z6174 u74 74),(R u96 Z1600 96)⟩⟩,⟨⟨(R Z348 u67 67),Z2018,Z3437,(R Z7530 u61 61)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2326,Z4212,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1419 32),(R u113 Z2513 113),Z5224,(R u32 Z1419 32)⟩,⟨(R u96 Z1643 96),Z3043,Z6338,(R u96 Z1643 96)⟩⟩,⟨⟨Z518,(R u112 Z2073 112),Z3616,(R (R (R Z7759 u54 54) u55 55) u119 119)⟩,⟨(R u83 Z1017 83),(R u48 Z2351 48),Z5007,(R u83 Z1017 83)⟩,⟨(R u21 Z1480 21),Z2674,Z5272,(R u21 Z1480 21)⟩,⟨Z1749,(R Z3152 u117 117),(R Z6910 u74 74),Z1749⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 Z1860 68),Z3253,(R (R Z7249 u37 37) u74 74)⟩,⟨Z634,(R Z2184 u74 74),Z3764,Z634⟩,⟨(R u32 Z1218 32),(R u112 Z2428 112),Z5104,(R u32 Z1218 32)⟩,⟨(R u96 Z1559 96),(R u113 Z2924 113),Z5746,(R u96 Z1559 96)⟩⟩,⟨⟨Z293,Z1960,Z3339,(R (R (R Z7287 u55 55) u74 74) u119 119)⟩,⟨(R Z723 u74 74),(R u48 Z2255 48),Z3875,(R Z723 u74 74)⟩,⟨Z1324,(R u112 Z2472 112),Z5160,Z1324⟩,⟨(R u96 Z1604 96),Z3006,(R (R (R Z6218 u55 55) u74 74) u119 119),(R u96 Z1604 96)⟩⟩,⟨⟨(R Z379 u4 4),(R Z2028 u119 119),Z3456,(R (R (R Z7542 u37 37) u55 55) u119 119)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2332,Z4763,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1432 32),(R u113 Z2615 113),Z5247,(R u32 Z1432 32)⟩,⟨(R u96 Z1649 96),Z3061,(R Z6370 u37 37),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3620,(R (R (R Z7793 u55 55) u61 61) u119 119)⟩,⟨(R u83 (R u68 Z1023 68) 83),(R u48 Z2362 48),Z5061,(R u83 (R u68 Z1023 68) 83)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2776,Z5303,(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z3157 u117 117),(R (R Z6916 u61 61) u74 74),(R (R Z1763 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1814 u67 67),(R Z3184 u54 54),(R (R Z7032 u55 55) u119 119)⟩,⟨(R Z564 u67 67),Z2135,Z3672,(R (R (R Z7813 u37 37) u55 55) u119 119)⟩,⟨Z1139,(R u112 Z2378 112),Z5067,Z1139⟩,⟨(R u32 Z1523 32),(R (R Z2785 u114 114) u117 117),Z5459,(R u32 Z1523 32)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1920 u117 117),(R u48 (R u32 Z3280 32) 48),(R (R Z7257 u37 37) u74 74)⟩,⟨Z667,Z2204,Z3832,Z667⟩,⟨(R u96 Z1238 96),(R u112 Z2433 112),Z5132,(R u96 Z1238 96)⟩,⟨(R u32 Z1576 32),Z2946,(R Z6034 u74 74),(R u32 Z1576 32)⟩⟩,⟨⟨(R Z299 u66 66),Z1971,Z3397,(R (R Z7372 u37 37) u54 54)⟩,⟨Z739,(R u112 Z2274 112),Z3880,Z739⟩,⟨(R (R Z1356 u74 74) u89 89),(R u112 Z2478 112),Z5184,(R (R Z1356 u74 74) u89 89)⟩,⟨(R u32 Z1628 32),Z3030,(R Z6290 u61 61),(R u32 Z1628 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u112 Z2058 112),Z3515,(R (R (R Z7563 u55 55) u61 61) u119 119)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2339,Z4904,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1450 96),Z2646,Z5261,(R u96 Z1450 96)⟩,⟨(R u96 Z1658 96),Z3081,(R (R (R Z6616 u37 37) u55 55) u119 119),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z1821,Z3207,(R (R Z7201 u61 61) u74 74)⟩,⟨(R Z591 u4 4),Z2146,Z3756,(R (R (R Z7839 u55 55) u61 61) u119 119)⟩,⟨(R Z1143 u85 85),(R u112 Z2388 112),Z5071,(R Z1143 u85 85)⟩,⟨(R u32 Z1534 32),Z2878,Z5674,(R u32 Z1534 32)⟩⟩,⟨⟨(R u2 Z259 2),Z1951,(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7268 u37 37) u55 55) u74 74) u119 119)⟩,⟨Z678,Z2236,Z3860,Z678⟩,⟨(R u96 Z1247 96),(R u48 Z2457 48),Z5141,(R u96 Z1247 96)⟩,⟨(R u32 Z1581 32),Z2985,Z6062,(R u32 Z1581 32)⟩⟩,⟨⟨Z329,Z1977,Z3433,(R (R Z7407 u55 55) u119 119)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2286 112),Z4124,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1383,(R u112 Z2485 112),Z5203,Z1383⟩,⟨(R u32 Z1636 32),Z3035,Z6322,(R u32 Z1636 32)⟩⟩,⟨⟨(R u2 Z473 2),(R u112 Z2067 112),Z3572,(R (R (R (R Z7729 u55 55) u61 61) u89 89) u119 119)⟩,⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z2345,Z4916,(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R u96 Z1458 96),Z2671,Z5265,(R u96 Z1458 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3104,(R Z6903 u74 74),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 Z1848 68),(R (R Z3235 u55 55) u61 61),(R (R (R Z7240 u37 37) u74 74) u89 89)⟩,⟨Z621,Z2170,Z3761,Z621⟩,⟨(R (R Z1198 u85 85) u119 119),(R u48 Z2405 48),Z5091,(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1549 96),(R Z2891 u119 119),Z5743,(R u96 Z1549 96)⟩⟩,⟨⟨Z277,Z1957,Z3333,(R (R Z7282 u61 61) u74 74)⟩,⟨Z706,Z2240,Z3868,Z706⟩,⟨Z1307,(R u48 Z2467 48),Z5145,Z1307⟩,⟨(R u96 Z1601 96),(R Z2996 u114 114),(R Z6178 u74 74),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z352 u67 67),(R Z2024 u119 119),Z3439,(R Z7531 u37 37)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2327,Z4536,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1425 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z5230,(R u32 Z1425 32)⟩,⟨(R u96 Z1644 96),Z3044,Z6342,(R u96 Z1644 96)⟩⟩,⟨⟨Z519,(R u112 Z2074 112),Z3617,(R (R (R Z7765 u55 55) u61 61) u119 119)⟩,⟨(R u83 (R u68 Z1018 68) 83),(R u48 Z2352 48),Z5057,(R u83 (R u68 Z1018 68) 83)⟩,⟨(R u21 Z1483 21),(R Z2677 u114 114),Z5280,(R u21 Z1483 21)⟩,⟨(R Z1759 u114 114),(R Z3153 u117 117),(R (R Z6912 u54 54) u74 74),(R Z1759 u114 114)⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z1865,Z3260,(R Z7250 u74 74)⟩,⟨Z651,(R Z2185 u74 74),Z3823,Z651⟩,⟨(R u32 Z1221 32),(R u112 Z2429 112),Z5110,(R u32 Z1221 32)⟩,⟨(R u96 Z1560 96),(R u113 Z2927 113),Z5879,(R u96 Z1560 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1962,Z3392,(R (R (R Z7288 u55 55) u74 74) u119 119)⟩,⟨Z735,(R u48 Z2260 48),Z3876,Z735⟩,⟨Z1333,(R u112 Z2473 112),Z5167,Z1333⟩,⟨(R u96 Z1605 96),(R (R Z3023 u51 51) u57 57),(R (R Z6230 u61 61) u74 74),(R u96 Z1605 96)⟩⟩,⟨⟨(R u68 Z380 68),(R u48 Z2039 48),Z3460,(R Z7543 u37 37)⟩,⟨Z883,Z2333,Z4773,Z883⟩,⟨(R u96 Z1440 96),(R u113 (R u83 Z2616 83) 113),Z5253,(R u96 Z1440 96)⟩,⟨(R u96 Z1650 96),Z3075,(R Z6510 u89 89),(R u96 Z1650 96)⟩⟩,⟨⟨Z541,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3644,(R (R (R Z7799 u37 37) u55 55) u119 119)⟩,⟨(R u83 (R u68 Z1025 68) 83),(R u48 Z2363 48),Z5062,(R u83 (R u68 Z1025 68) 83)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2780,Z5304,(R (R Z1514 u85 85) u89 89)⟩,⟨Z1765,Z3158,Z6949,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z1815 u67 67),Z3189,(R (R (R Z7033 u55 55) u61 61) u119 119)⟩,⟨(R Z586 u4 4),Z2136,Z3675,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119)⟩,⟨Z1140,(R u112 Z2385 112),Z5068,Z1140⟩,⟨(R u32 Z1531 32),(R (R Z2864 u54 54) u55 55),Z5601,(R u32 Z1531 32)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1922 u117 117),(R u48 (R u32 Z3283 32) 48),(R (R (R Z7261 u55 55) u74 74) u119 119)⟩,⟨Z668,Z2205,Z3856,Z668⟩,⟨(R u96 Z1241 96),(R u112 Z2435 112),Z5133,(R u96 Z1241 96)⟩,⟨(R u32 Z1578 32),Z2959,Z6042,(R u32 Z1578 32)⟩⟩,⟨⟨Z300,Z1972,Z3399,(R (R (R Z7373 u37 37) u55 55) u119 119)⟩,⟨Z740,(R u112 Z2279 112),Z3881,Z740⟩,⟨(R Z1359 u74 74),(R u112 Z2480 112),Z5185,(R Z1359 u74 74)⟩,⟨(R u32 Z1629 32),Z3031,(R Z6306 u89 89),(R u32 Z1629 32)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R u112 Z2061 112),Z3555,(R (R (R Z7693 u55 55) u89 89) u119 119)⟩,⟨(R u83 Z967 83),Z2341,Z4909,(R u83 Z967 83)⟩,⟨(R u96 Z1451 96),Z2659,Z5262,(R u96 Z1451 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3092,(R (R (R Z6676 u54 54) u55 55) u119 119),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z1844 u4 4),Z3208,(R Z7205 u74 74)⟩,⟨(R u68 Z600 68),Z2164,Z3758,(R (R (R Z7844 u54 54) u55 55) u119 119)⟩,⟨(R Z1145 u85 85),(R u112 Z2389 112),Z5072,(R Z1145 u85 85)⟩,⟨(R u32 Z1535 32),Z2879,Z5712,(R u32 Z1535 32)⟩⟩,⟨⟨Z261,Z1953,(R u112 (R u96 Z3309 96) 112),(R (R Z7269 u37 37) u74 74)⟩,⟨Z679,Z2237,Z3861,Z679⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2461 48),Z5142,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u32 Z1582 32),Z2988,(R (R Z6088 u55 55) u119 119),(R u32 Z1582 32)⟩⟩,⟨⟨Z334,Z2007,Z3434,(R (R Z7484 u55 55) u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2287 112),Z4148,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u83 Z1403 83),(R u112 Z2487 112),Z5211,(R u83 Z1403 83)⟩,⟨(R u32 Z1638 32),Z3037,Z6324,(R u32 Z1638 32)⟩⟩,⟨⟨Z475,(R u112 Z2070 112),Z3614,(R (R Z7743 u37 37) u54 54)⟩,⟨(R (R Z1014 u4 4) u19 19),(R u48 Z2349 48),Z4926,(R (R Z1014 u4 4) u19 19)⟩,⟨Z1466,Z2672,Z5266,Z1466⟩,⟨Z1712,Z3132,(R Z6907 u74 74),Z1712⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 Z1857 68),Z3249,(R (R (R Z7247 u61 61) u74 74) u89 89)⟩,⟨Z622,Z2176,Z3762,Z622⟩,⟨(R u32 Z1209 32),(R u48 Z2407 48),Z5097,(R u32 Z1209 32)⟩,⟨(R u96 Z1556 96),Z2892,Z5744,(R u96 Z1556 96)⟩⟩,⟨⟨Z288,Z1958,Z3335,(R (R (R (R Z7283 u54 54) u55 55) u74 74) u119 119)⟩,⟨(R Z718 u74 74),Z2241,Z3873,(R Z718 u74 74)⟩,⟨Z1315,(R u48 Z2468 48),Z5146,Z1315⟩,⟨(R u96 Z1602 96),(R Z2997 u114 114),(R Z6194 u74 74),(R u96 Z1602 96)⟩⟩,⟨⟨Z377,Z2025,Z3452,Z7532⟩,⟨(R u112 (R u96 Z819 96) 112),Z2329,Z4751,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1430 32),(R u113 Z2603 113),Z5236,(R u32 Z1430 32)⟩,⟨(R u96 Z1645 96),Z3051,(R Z6346 u61 61),(R u96 Z1645 96)⟩⟩,⟨⟨Z522,(R u112 Z2076 112),Z3618,(R (R (R Z7772 u37 37) u55 55) u119 119)⟩,⟨(R u83 Z1019 83),(R u48 Z2360 48),Z5058,(R u83 Z1019 83)⟩,⟨Z1502,Z2774,Z5293,Z1502⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z3155 u117 117),(R (R (R Z6913 u55 55) u74 74) u119 119),(R (R Z1761 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1899,(R Z3261 u119 119),(R (R Z7252 u54 54) u74 74)⟩,⟨Z660,(R Z2188 u74 74),Z3829,Z660⟩,⟨(R u96 Z1229 96),(R u112 Z2430 112),Z5116,(R u96 Z1229 96)⟩,⟨(R u32 Z1573 32),(R u113 Z2930 113),(R Z5887 u74 74),(R u32 Z1573 32)⟩⟩,⟨⟨(R Z295 u66 66),Z1966,Z3393,(R (R (R (R Z7289 u55 55) u61 61) u74 74) u119 119)⟩,⟨Z736,(R u48 Z2261 48),Z3877,Z736⟩,⟨Z1348,(R u112 Z2474 112),Z5173,Z1348⟩,⟨(R u96 Z1606 96),Z3026,Z6234,(R u96 Z1606 96)⟩⟩,⟨⟨Z403,(R u48 Z2045 48),Z3465,(R (R Z7548 u55 55) u119 119)⟩,⟨Z920,Z2335,Z4779,Z920⟩,⟨(R u96 Z1444 96),(R u113 (R u83 Z2617 83) 113),Z5258,(R u96 Z1444 96)⟩,⟨(R u96 Z1652 96),Z3077,(R (R Z6530 u61 61) u89 89),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z559 u67 67),Z2130,Z3647,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u119 119)⟩,⟨(R u68 Z1027 68),(R u48 Z2364 48),Z5063,(R u68 Z1027 68)⟩,⟨(R u32 Z1520 32),(R (R Z2781 u114 114) u117 117),Z5305,(R u32 Z1520 32)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3179 u54 54) u61 61),(R Z7000 u61 61),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13629 ok13629)
