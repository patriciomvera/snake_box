import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s33819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 127556637229126) (lf 90117)) (node (lf 11879686285) (lf 8043537104443686584344) (lf 11879686285) (lf 11879686285)) (node (lf 14631420108) (lf 9372081008709192351820) (lf 14631420108) (lf 14631420108)) (node (lf 1974385) (lf 9002956940865608237068) (lf 1974385) (lf 1974385))) (node (node (lf 918828891648401540) (lf 702640709056036880) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685058227) (lf 9371729702649489375262) (lf 12685058227) (lf 12685058227)) (node (lf 51132995625029) (lf 1157522970298957838) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 8560235084195285319694) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117659959279768) (lf 1080956277062393896) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845856947) (lf 9150512894450206359592) (lf 16845856947) (lf 16845856947)) (node (lf 14832853203) (lf 1157559255793827878) (lf 14832853203) (lf 14832853203)) (node (lf 1153061709118619838) (lf 91270471270436) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 29140078370853) (lf 6198790635077291409424) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 8855364996966898057270) (lf 581699) (lf 581699)) (node (lf 1777873) (lf 1157560360539963508) (lf 1777873) (lf 1777873)) (node (lf 3260711) (lf 8560235097389424853030) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 14093762642) (lf 11074117765)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 6125012664882062114830) (lf 16846315731) (lf 16846315731))) (node (node (lf 113809185431687) (lf 963849490866397200) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544570728486) (lf 9371783745845017919518) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832804037) (lf 1125988427059118094) (lf 14832804037) (lf 14832804037)) (node (lf 136905641107641) (lf 6567779565245240213530) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738740763) (lf 963865983540813870) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 9150666019036560490540) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 891820489163980868) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 882795694300626980) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682362613892) (lf 7895918111459421437968) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 9298276005921082507318) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 7231817308207136849932) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 107764085456946) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4899282949) (lf 3482023) (lf 16778215534) (lf 4899282949)) (node (lf 16174686383) (lf 8043591149838238384156) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 2105377) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 9224110705267177717774) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072140) (lf 774704900767768604) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 9371927861033094037534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 141297579835418) (lf 122609976631495) (lf 122609976631495)) (node (lf 67627146502203) (lf 7231925402294775332890) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10537361549) (lf 1144014369366499382) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 9150485876150976970798) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 13288874054) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))) (node (node (lf 819750800968704134) (lf 8855220860888101011472) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486189767) (lf 9150566947541339553850) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098120) (lf 9224110704167666089996) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440961) (lf 9076843017243103920178) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 102266796671155) (lf 9150566931048665137180) (lf 102266796671155) (lf 102266796671155)) (node (lf 1728595) (lf 17248124940) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 9002812826777043746830) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295670917) (lf 927828389891956766) (lf 14295670917) (lf 14295670917)) (node (lf 12416622761) (lf 9150404808059149271080) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 90170758905892) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 9002902905366661087258) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14966579343) (lf 1144027563506122787) (lf 14966579343) (lf 14966579343)) (node (lf 1564857) (lf 9371765743541136310324) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 1157562557281550418) (lf 14966972575) (lf 14966972575)) (node (lf 3277083) (lf 97867675353126) (lf 3277083) (lf 3277083))) (node (node (lf 828759099802173604) (lf 7896134284241535614992) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047028805) (lf 9150548940839411433544) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 7748515293456293724172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 9076743947946906239044) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 13288456262) (lf 548875)) (node (lf 103915460010125) (lf 8043618169236979400728) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9371909873022863589454) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991730552880) (lf 1044912086746726412) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1171471) (lf 774698303698001936) (lf 1171471) (lf 1171471)) (node (lf 16443154611) (lf 7379517371482252951582) (lf 16443154611) (lf 16443154611)) (node (lf 119311307530437) (lf 945844441963970574) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 9076743918260092289038) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261056277933719577) (lf 918828887084204067) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094124085) (lf 9150548923247225389096) (lf 4094124085) (lf 4094124085)) (node (lf 16846151899) (lf 1157562554328760358) (lf 16846151899) (lf 16846151899)) (node (lf 2105473) (lf 9224119724561060380708) (lf 2105473) (lf 2105473))) (node (node (lf 10773132748219717271556) (lf 5829873768000938803216) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953868503918762827842) (lf 9150539923744552026166) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1712289) (lf 6051171644292049518604) (lf 1712289) (lf 1712289)) (node (lf 3457321) (lf 127554489745446) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1098993765584846930) (lf 13221798021)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 14027448519) (lf 9372026971011221946454) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 113811198828687) (lf 1080943082922860560) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639143) (lf 9150485867354883948574) (lf 12416639143) (lf 12416639143)) (node (lf 48934106587207) (lf 1157516374034399258) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302006923448) (lf 8560027925209495666714) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008792731) (lf 1116988373153112110) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 1044942876494856260) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391))) (node (node (lf 10846928735012546469922) (lf 9297870661063897497616) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 954875284611965060) (lf 8855337977568157040698) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 84671790792716) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 9224254840246463135794) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899282969) (lf 3277173) (lf 4899282969) (lf 4899282969)) (node (lf 11879653521) (lf 9371765730346996776988) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 738678858970333196) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 7748380186566983991310) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850316) (lf 927827290380328988) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 7600842277067709333544) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 1125988427864424474) (lf 16577650899) (lf 16577650899)) (node (lf 140204578660539) (lf 97866870046746) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832345229) (lf 1080973869248479299) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1157559257941311558) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 11006754852) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 7379508356586416799760) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 9372062984415078187066) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 8560036924712169029644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 137450899849266) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3277179) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053390700723) (lf 9372062967922403770396) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157712302146) (lf 1157559254048997388) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204444672215) (lf 7748515294555805351950) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116560313385092) (lf 981871586225709086) (lf 116560313385092) (lf 116560313385092)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1157562554194542628) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606779068) (lf 9002956948562189631514) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270367) (lf 1080983764853276707) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9298239976024551850036) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 1157560359734657128) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 7748515307749944885286) (lf 3490077) (lf 3490077))) (node (node (lf 1044936280432255142) (lf 9298275985030361579536) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595147973) (lf 9150566955237920948296) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255299691) (lf 9002893890470824935436) (lf 8255299691) (lf 8255299691)) (node (lf 3457357) (lf 9076843027138708570180) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1107994367904038982) (lf 1089541)) (node (lf 34637770711055) (lf 9371864807339775852568) (lf 34637770711055) (lf 34637770711055)) (node (lf 1495245659191222284) (lf 9298276019115222040654) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1153054011328954544) (lf 134149814779916) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 25840603766799) (lf 837748699420712976) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 7379535385880762466334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 10805690382) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 9530359822) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139161) (lf 1116987273641295907) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 9150666016837537234984) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855771) (lf 1157540564901183538) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 8560090981101837107236) (lf 1056881) (lf 1056881))) (node (node (lf 125905692598437) (lf 8043483056850111528976) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918561476612) (lf 9298122883533751631926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 194620672196642) (lf 7748272099076415275020) (lf 194620672196642) (lf 194620672196642)) (node (lf 3457325) (lf 11140972582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3260783) (lf 135255500439656) (lf 1368199)) (node (lf 3288702993) (lf 7379454319987958022172) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 9298239996915272777818) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 7231862345302922264590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354318991) (lf 1143993478645309456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292339) (lf 8855364983772758523934) (lf 12819292339) (lf 12819292339)) (node (lf 103367511432038939215151174) (lf 1157533966220705818) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979483) (lf 9076536759274302636058) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102265185861787) (lf 1144013269854871604) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 9150404811357684154414) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 141300398407748) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348203042) (lf 8043537100045640073232) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1630279) (lf 8043708259921224646714) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7231862344203410636812) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 891810590136778802) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989886728962052) (lf 3277175) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 32439284441139) (lf 9150422815860589019164) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 882794047046451212) (lf 16174948559) (lf 16174948559)) (node (lf 9298262528114529304756) (lf 9076545759876487626766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147990681) (lf 1144000075715338268) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 9150368779262130241576) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 1157522971775352868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 8560172040397571784730) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431771) (lf 954876376337989699) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1157552661676752978) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 1107975676206366756) (lf 3408145) (lf 3408145))) (node (node (lf 7046766629) (lf 7379535378184181071888) (lf 7046766629) (lf 7046766629)) (node (lf 963883583378350214) (lf 9371864833728054919240) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136904835899561) (lf 7305712370893166362636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 108864805060676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299827) (lf 9150341752166807830558) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 1157562552583929868) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805995245751) (lf 9002893891570336563214) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429708441) (lf 1144001175226703902) (lf 14429708441) (lf 14429708441)) (node (lf 11584834534455804051482) (lf 7600959370658021179432) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 891803996489564198) (lf 16711885013) (lf 16711885013)) (node (lf 69827243663455) (lf 134150754304026) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319071) (lf 1144034160575987779) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 8043618185729653817398) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 16510099574) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 9076680881059448520742) (lf 3178789) (lf 3178789))) (node (node (lf 1425580) (lf 6198808653873847435288) (lf 1425580) (lf 1425580)) (node (lf 128107668906181) (lf 9372026963314640552008) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574799) (lf 8560181039900245147660) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162451) (lf 137452107808836) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 2483134469) (lf 3162467) (lf 1044950569653698642) (lf 2483134469)) (node (lf 11879702695) (lf 6420178592157042720796) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 9372026969911710318676) (lf 14832738501) (lf 14832738501)) (node (lf 16443662515) (lf 1125976880844750860) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961448981879765196810) (lf 927820693310300176) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 8043618172535514284062) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 1157559254183215118) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 1098956382189502478) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50029859676187) (lf 918829986596020270) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9372080988917983051816) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 141299190448178) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 7305793448880598712356) (lf 2105585) (lf 2105585))) (node (node (lf 125906229502117) (lf 6641539514444890226704) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 9371927874227233570870) (lf 125908377215173) (lf 125908377215173)) (node (lf 16242229476) (lf 9076437672385918910476) (lf 16242229476) (lf 16242229476)) (node (lf 3440943) (lf 1125991174495911974) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2751602693) (lf 3375473) (lf 9076897090125446414440) (lf 2751602693)) (node (lf 7583703057) (lf 8043555121041219354652) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 9298276037806919712880) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 90169483231246) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854093) (lf 927825091357073432) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388723) (lf 8043744273325080887326) (lf 16577388723) (lf 16577388723)) (node (lf 14564384979) (lf 1157552657918656538) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 8560036932408750424090) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119859250970779) (lf 1080963973643788342) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 945864784204152902) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 945846089083928612) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 9371720687753653223440) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468216364308684866) (lf 9150548933142830039098) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66528037642313) (lf 90169349013516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 945853785665323058) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1378133375436873762) (lf 9371846795140289593372) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 1044923633632083980) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 7748434229762512535566) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670937) (lf 783713201077731358) (lf 14295670937) (lf 14295670937)) (node (lf 12416639157) (lf 7379517376979811090472) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1157540563961659428) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084797) (lf 9076680874462378754074) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12819095707) (lf 1080977167783411747) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 9298239972726016966702) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 141301337931858) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 7231925408891845099558) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402149) (lf 7822320286348798918672) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 801717706868277260) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 8560235113882099269700) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 8043564129339985739806) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055538430163) (lf 747686058359308302) (lf 133055538430163) (lf 133055538430163)) (node (lf 135805189939383) (lf 8560181040999756775438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429905055) (lf 927833887450095656) (lf 14429905055) (lf 14429905055)) (node (lf 12819325107) (lf 9371846801737359360040) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 1157552658723962918) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 7231871364596804927524) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 303139) (lf 1144046255204073539) (lf 303139) (lf 303139)) (node (lf 2105521) (lf 9371846809433940754486) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 141303619682414) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 108862791794726) (lf 3326245) (lf 3326245))) (node (node (lf 11068316686594672459788) (lf 6198817661073102192664) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044953874296258756) (lf 9150666036628746534988) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438324271) (lf 9076689873965052117004) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293523) (lf 9224480030123436720196) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 1044943972583931974) (lf 286725)) (node (lf 12684992677) (lf 9371702677753190219800) (lf 12684992677) (lf 12684992677)) (node (lf 1687756) (lf 8855401038958056620110) (lf 1687756) (lf 1687756)) (node (lf 62129856913489) (lf 9076743917160580661260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453732493) (lf 711647908310794256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460787) (lf 6862999530218191224862) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158341) (lf 882794047180668942) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372063017957162926262) (lf 115458251046926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117659959230598) (lf 1116985074618228776) (lf 117659959230598) (lf 117659959230598)) (node (lf 16845856923) (lf 9298086847040151207976) (lf 16845856923) (lf 16845856923)) (node (lf 16846135515) (lf 1107976778603741222) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 747687705479266340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 6715299469142098378768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 9150512902146787754038) (lf 680003) (lf 680003)) (node (lf 2105561) (lf 1157562559563251828) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 115459861659686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 134154512400466) (lf 13221601413)) (node (lf 855780697969049742) (lf 7895918118056491204636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 9298140915524447191126) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315699) (lf 7231817309306648477710) (lf 16846315699) (lf 16846315699))) (node (node (lf 113811198713999) (lf 981863889644052496) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107957927) (lf 7600959365160463040542) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416773) (lf 1157562552718147598) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812360920) (lf 7231862351899992031258) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738707979) (lf 981880382318559267) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 9372026947921477763116) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 1157533969039278148) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 9076680879959936892964) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682631049348) (lf 8043492064049366286352) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 9372062982216054931510) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 7305604284502109274124) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 882803390882021426) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2751668241) (lf 3506545) (lf 135256305746036) (lf 2751668241)) (node (lf 11879686313) (lf 6863008536317934354460) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 17247879201) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461493) (lf 6567788565847425204238) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 97316511015053) (lf 810733698323603484) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515577) (lf 9372026940224896368670) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 1157559254988521498) (lf 14967038163) (lf 14967038163)) (node (lf 13946297033705294348346) (lf 7305712378589747757082) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12684861595) (lf 981886979388424227) (lf 12684861595) (lf 12684861595)) (node (lf 8523341871) (lf 7896134300734210031662) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 17248600134) (lf 6376087583) (lf 6376087583)) (node (lf 3326217) (lf 1044925280886259748) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583082487942) (lf 9150368766067990708240) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113812943986823) (lf 9298140900131284402234) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361844068098088) (lf 6567788564747913576460) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473729) (lf 11946278962) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 9298140883638609985564) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 50033618231379) (lf 88520082178060) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 9076599803072016171022) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 98966516727940) (lf 954849988058832926) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416622745) (lf 9371765736944066543656) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 141298250924068) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 9076689881661633511450) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14966841503) (lf 1144027563506122819) (lf 14966841503) (lf 14966841503)) (node (lf 1564849) (lf 8043618184630142189620) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 17248878696) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 801732000519438374) (lf 3293467) (lf 3293467))) (node (node (lf 8560118009301034123428) (lf 9150512881256066826256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 9298122893429356281928) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 8560172032700990390284) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424585) (lf 9224317900536851087428) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1161964990027087876) (lf 3375457) (lf 134153707094086) (lf 1161964990027087876)) (node (lf 846773498580074636) (lf 7527172385566955733016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458639373) (lf 9150666037728258162766) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161131920359472) (lf 9003056020057410568204) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17043571204107) (lf 783705503086960656) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416622757) (lf 8043600158137004769310) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 1157540562485264398) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393785) (lf 9224317870850037137422) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1515673) (lf 927836086473162787) (lf 1515673) (lf 1515673)) (node (lf 4094124077) (lf 9371909852132142661672) (lf 4094124077) (lf 4094124077)) (node (lf 14967070875) (lf 1157532868319674418) (lf 14967070875) (lf 14967070875)) (node (lf 1056895) (lf 7231925407792333471780) (lf 1056895) (lf 1056895))) (node (node (lf 10773132750418740527108) (lf 6198808649475800924176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 9371900852629469298742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445732885817342951584) (lf 6124958620587021942796) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375405) (lf 1044926380397887526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3342697) (lf 9076897078030818508882) (lf 1171591)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 9298276023513268551766) (lf 14027448463) (lf 14027448463)) (node (lf 68727597867093) (lf 9002704740385986658318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206245908614) (lf 1116971880478433296) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 8043699237328807100446) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 1157522971104264218) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854496202495295672) (lf 90170288537626) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407194837147) (lf 1144009971319816227) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 7600869301964008489006) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1157552660737228868) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 10846928735012546469922) (lf 9371657637358869921808) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1026932878649892996) (lf 9150485882748046737466) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257863) (lf 693631315811188748) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 7748524321546269409330) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188972293469110276) (lf 3309941) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 16174686377) (lf 7822257242551085383708) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1157515273583230988) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513076) (lf 8560036925811680657422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 936845490254913678) (lf 981870486713819164) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639543) (lf 7895990182247599030312) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1157562553523453978) (lf 135804653068487) (lf 135804653068487)) (node (lf 138005018534075) (lf 9002812833374113513498) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8117414157133615939724) (lf 1117002666804314179) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1157560357452955718) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 134151425392676) (lf 3211535) (lf 3211535))) (node (node (lf 2751782949) (lf 7379517363785671557136) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151111) (lf 9372080998813587701818) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 91268860657676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 1098976173398802482) (lf 3178821) (lf 3178821)))) (node (node (node (lf 81000833945388945089052676) (lf 3309947) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 6862945487022662680606) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519874) (lf 1107974028415385612) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672183) (lf 8560172033800502018062) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 116560313417860) (lf 1080950779503992862) (lf 116560313417860) (lf 116560313417860)) (node (lf 16711622809) (lf 8855274917277769089064) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 801732003941990438) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204125884) (lf 9076743924857162055706) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270365) (lf 1117012562409111587) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 9372026952319524274228) (lf 1548465) (lf 1548465)) (node (lf 729121) (lf 1157562558757945448) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 8560172046994641551398) (lf 3359007) (lf 3359007))) (node (node (lf 1044936280432255140) (lf 9372062961325334003728) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107132035271) (lf 9371927884122838220872) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574827) (lf 9076680866765797359628) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490125) (lf 13154238532) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 106501) (lf 3490145) (lf 9076897071433748742214) (lf 106501)) (node (lf 61026049777679) (lf 9372026936926361485336) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493409292) (lf 9372062995410194464846) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577896691) (lf 135249326424076) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 837748700024881168) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 7527109338470707314718) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 17248141326) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 1135001672419213347) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9298239969427482083368) (lf 4094074909) (lf 4094074909)) (node (lf 16846119067) (lf 1157552659529269298) (lf 16846119067) (lf 16846119067)) (node (lf 2105599) (lf 97867541135396) (lf 2105599) (lf 2105599))) (node (node (lf 99517145063557) (lf 9371648630159615164432) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 9371909859828724056118) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 8559928838321111941132) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 134151559610406) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3285391) (lf 137454523727976) (lf 1630343)) (node (lf 7583703085) (lf 8043537106642709839900) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 9372026973210245202010) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 7305649321597894688782) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354310790) (lf 1143993478645571600) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322675) (lf 9150512888952648220702) (lf 135802505322675) (lf 135802505322675)) (node (lf 12617996333166656897094) (lf 945844442769276954) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827377979451) (lf 9224110711864247484442) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119857371906203) (lf 927841584031490102) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 9371765740242601426990) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1157560357318737988) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 9224263839749136498724) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 9150512904345811009594) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 9002902918560800620594) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 11289668611578937106466) (lf 9297996768450533867548) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448465) (lf 891801246301208588) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040562678857908) (lf 9224119712466432475150) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474329) (lf 756691603313459230) (lf 14295474329) (lf 14295474329)) (node (lf 3825541145) (lf 9297942731852075089960) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 882795697723179044) (lf 1777753) (lf 1777753)) (node (lf 1135045111048782010) (lf 107762474844186) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10551960982613844549658) (lf 963883575726948387) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 14094180434) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9076897052742051069988) (lf 3490065) (lf 3490065))) (node (node (lf 89464347826477860678582308) (lf 8043618164838932889616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035941177416278150) (lf 8855365006862502707272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108474212521) (lf 7748434228663000907788) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 891820485741428804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 725164211931660302) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323415) (lf 9076680867865308987406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282175623) (lf 1144001175226966046) (lf 12282175623) (lf 12282175623)) (node (lf 12685107379) (lf 7896107275837910876200) (lf 12685107379) (lf 12685107379)) (node (lf 14564368537) (lf 1157533967026012198) (lf 14564368537) (lf 14564368537)) (node (lf 69827243663423) (lf 135250265948186) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319069) (lf 1117024657037197379) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 9297996782744185028662) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 17248993398) (lf 1827025) (lf 1827025)) (node (lf 3195173) (lf 9224254833649393369126) (lf 3195173) (lf 3195173))) (node (node (lf 1523884) (lf 6862891440528599253016) (lf 1523884) (lf 1523884)) (node (lf 8560262142083443769540) (lf 9372062992111659581512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 108861046964236) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195219) (lf 1098986069003452484) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630618117) (lf 3195235) (lf 9003056058540317540434) (lf 4630618117)) (node (lf 11879702671) (lf 6641539521041959993372) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 9372062998708729348180) (lf 13758931085) (lf 13758931085)) (node (lf 16846348531) (lf 9076897039547911536652) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961593097067841052682) (lf 927820693310562320) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65425170161703) (lf 8855274911780210950174) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368581) (lf 1107963581577830414) (lf 14564368581) (lf 14564368581)) (node (lf 136905775554745) (lf 9076897040647423164430) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 32437539397643) (lf 927837185984806947) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107741) (lf 9371765739143089799212) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1157559256599134258) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 7748515306650433257508) (lf 3162371) (lf 3162371))) (node (node (lf 810742502202318980) (lf 6715326490739862650896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111478853765) (lf 9150666024534118629430) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 6051225687487578062860) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 7305793456577180106802) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899086341) (lf 3408241) (lf 9224480049914646020200) (lf 4899086341)) (node (lf 11879702701) (lf 9371720694350722990108) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 9372063014101892137072) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 738668411596603406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3288473615) (lf 981868287690563608) (lf 3288473615) (lf 3288473615)) (node (lf 12819292327) (lf 8855419026968287068190) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415303) (lf 10805788698) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630683) (lf 91269800181786) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1286173) (lf 1116992771199623222) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9371783754641110941742) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1157540566243360838) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 9002956954059747770404) (lf 3547567) (lf 3547567))) (node (node (lf 127004935774343) (lf 7379481334988652527632) (lf 127004935774343) (lf 127004935774343)) (node (lf 1468220762355195970) (lf 9298122885732774887482) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66528037642281) (lf 738667312084975628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 127555295051826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 1157552656979132428) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 8560090969007209201678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990661) (lf 837756396606275614) (lf 12147990661) (lf 12147990661)) (node (lf 12416639145) (lf 7600878305864728363048) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1157552658589745188) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 9224254827052323602458) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14966579355) (lf 1080977167783411779) (lf 14966579355) (lf 14966579355)) (node (lf 516153) (lf 9298276001523035996206) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 1157559258746617938) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 7305712385186817523750) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160359) (lf 7896107262643771342864) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 7896161336625625464904) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 9002812825677532119052) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227975) (lf 115461874925636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622771) (lf 8855220868584682405918) (lf 12416622771) (lf 12416622771)) (node (lf 133055538446547) (lf 747675612126429198) (lf 133055538446547) (lf 133055538446547)) (node (lf 9372063017957968363734) (lf 108861181181966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429905031) (lf 954855485616971816) (lf 14429905031) (lf 14429905031)) (node (lf 12819325083) (lf 9371864816135868874792) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 11141390374) (lf 1794139) (lf 1794139)) (node (lf 140204578889951) (lf 7305658340891777351716) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 319523) (lf 1144052852273938499) (lf 319523) (lf 319523)) (node (lf 2105505) (lf 9371864823832450269238) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 135250735710318) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 9002902911963730853926) (lf 3162407) (lf 3162407))) (node (node (lf 1351112876781576228) (lf 6862900447727854010392) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1044953874766045382) (lf 9372026965513663807564) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69826438094895) (lf 8560235083095773691916) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342675) (lf 8560235114981610897478) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 9003056051943247773766) (lf 548869)) (node (lf 11611185293) (lf 7600842268271616311320) (lf 11611185293) (lf 11611185293)) (node (lf 1786060) (lf 9150548944137946316878) (lf 1786060) (lf 1786060)) (node (lf 62129856913457) (lf 9224317869750525509644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707908) (lf 711647910458277904) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170917) (lf 8043591150937750011934) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 891801246435426318) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372058511608756486326) (lf 945833994456023054) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117659959279750) (lf 1144006672785104936) (lf 117659959279750) (lf 117659959279750)) (node (lf 9224227824150620029082) (lf 9371873823335123632168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 1157560355305472038) (lf 14832853147) (lf 14832853147)) (node (lf 1153061709118423230) (lf 9002758795676143108132) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10773132750418941878306) (lf 6862873421732043227152) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 1126035157578367094) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 945847188595556390) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1351813) (lf 3178857) (lf 135254024044626) (lf 1351813)) (node (lf 1450033) (lf 8043492070646436053020) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 9371927891819419615318) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 7305604285601620901902) (lf 16309182643) (lf 16309182643))) (node (node (lf 113810124955783) (lf 981863889644314640) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639155) (lf 7896107270340352737310) (lf 12416639155) (lf 12416639155)) (node (lf 9003002018649834406084) (lf 738678859909857306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360888) (lf 7305649328194964455450) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404369013426366930954) (lf 1080959575597105187) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 9298276000423524368428) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 945863684692525124) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 9224254832549881741348) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 8855148803294062952464) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 9372080996614564446262) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 7748326142271943819276) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 9002893911361545863218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4899151889) (lf 3539313) (lf 137455463252086) (lf 4899151889)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 725157614727577612) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 7231871352502177021966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 792721505079378060) (lf 918820090991108124) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825655861) (lf 9372062969021915398174) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1107974029354909722) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946306040904549089338) (lf 7748434236359582302234) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 121508719730843) (lf 981886979388497978) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 108862456578118) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 9076843009546522525732) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981128999046) (lf 9297942718657935556624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023060679) (lf 9371927876426256826426) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551554600) (lf 7231871351402665394188) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 134152364916786) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053122248883) (lf 9371927859933582409756) (lf 133053122248883) (lf 133053122248883)) (node (lf 12470404365078758056002) (lf 141296640311308) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684415537855774774) (lf 9224173755661961019406) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 116558702772356) (lf 963857187447791646) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622837) (lf 7379535391378320605224) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1107975679092113444) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 8560235090792355086362) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 981902372551442467) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 9371864822732938641460) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 141302814326888) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 9076599816266155704358) (lf 3391773) (lf 3391773))) (node (node (lf 1044931881915957412) (lf 9371873810140984098832) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455614661) (lf 9371909869724328706120) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579047833768) (lf 107761535320076) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457353) (lf 127556503011396) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 135253218738246) (lf 1106053)) (node (lf 1433647) (lf 8043681219631762702360) (lf 1433647) (lf 1433647)) (node (lf 1495245659191222340) (lf 9298239990318203011150) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 140753663492304) (lf 9076842996352382992396) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 25839664226315) (lf 783705504496336912) (lf 25839664226315) (lf 25839664226315)) (node (lf 12685058213) (lf 9150404802561591132190) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1044923633766301710) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295513) (lf 127552879132686) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1777817) (lf 927836086473351212) (lf 1777817) (lf 1777817)) (node (lf 4094124061) (lf 8855419032465845207080) (lf 4094124061) (lf 4094124061)) (node (lf 16846119123) (lf 891810593559330866) (lf 16846119123) (lf 16846119123)) (node (lf 1056893) (lf 7305712384087305895972) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 6862891436130552741904) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 8855401025763917086774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 876611) (lf 6567680478356856487948) (lf 876611) (lf 876611)) (node (lf 3391789) (lf 9076843010646034153510) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 15570157672) (lf 11208351879)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 14966972615) (lf 9372062999808240975958) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 6125057700878335901710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927828394321764486) (lf 1134986279256350736) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16577405111) (lf 9371864810638310735902) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907539) (lf 882794047985975322) (lf 65427317907539) (lf 65427317907539)) (node (lf 2056315) (lf 738675008666370074) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 1144009971319988270) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 7600878309163263246382) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 13154656324) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 891802893555384356) (lf 3318163) (lf 3318163))) (node (node (lf 1324083581899038754) (lf 6862945479326081286160) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1026937276696404100) (lf 8043699252721969889338) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 9076491715581447454732) (lf 15638257831) (lf 15638257831)) (node (lf 3506485) (lf 8560181060790966075442) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188989885655154692) (lf 3211639) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 16174686353) (lf 8043618171436002656284) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 747686058225090572) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618382004) (lf 91268994875406) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 936845490254913676) (lf 1116978477548199964) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3825639465) (lf 8043564134837543878696) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 747687708901818404) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663513306) (lf 9076599809669085937690) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1302559) (lf 981896874993221667) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9371900848231422787630) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1157562556476244038) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 135250937036836) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007486173319) (lf 8855355999663247949896) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835915945) (lf 9076545758776975998988) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195205) (lf 1107983372787761202) (lf 3195205) (lf 3195205)))) (node (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 7379454321087469649950) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 1157560353560641548) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 107761669537806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671562887) (lf 1080950779504255006) (lf 10671562887) (lf 10671562887)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157522971909570598) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 127553684439066) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 1135026961187029027) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9372062981116543303732) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 2105454) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 107763280150566) (lf 3408159) (lf 3408159))) (node (node (lf 12550791341) (lf 9372080975723843518480) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906183) (lf 9150666034429723279432) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856929871) (lf 9224254819355742208012) (lf 62129856929871) (lf 62129856929871)) (node (lf 3440975) (lf 134153572876356) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 303109) (lf 3514795) (lf 9224471024023693590598) (lf 303109)) (node (lf 11142112670088899641358) (lf 9372062965723380514840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432133) (lf 9372081009808703979598) (lf 14027432133) (lf 14027432133)) (node (lf 16846332147) (lf 137448349712396) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863553039) (lf 900799095143424016) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 7822257243650597011486) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916741) (lf 88520216395790) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 17044376608779) (lf 819750794189783086) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107765) (lf 9372026945722454507560) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 11946696754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 801730901007810596) (lf 2105597) (lf 2105597))) (node (node (lf 125906229469349) (lf 6198817656675055681552) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 9150566945342316298294) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 78074720927756) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 135251071254566) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3309935) (lf 1099005860212752488) (lf 13356032135)) (node (lf 3288670225) (lf 9371702679952213475356) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 9372063002007264231514) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 7748371179367729233934) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1187857) (lf 756688304778575896) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 9371873817837565493278) (lf 12282388647) (lf 12282388647)) (node (lf 119311441748167) (lf 1157540563290570778) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002907) (lf 7231871359099246788634) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983952629915) (lf 963870381587324982) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341807) (lf 7600896323561772761134) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1126007669787672644) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 8560235096289913225252) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 9371702673355143708688) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664488512367419458) (lf 8043735281518988918842) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1108013067185733798) (lf 7748371178268217606156) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3506487) (lf 8560235103986494619698) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1812045835) (lf 3342711) (lf 1812045835) (lf 1812045835)) (node (lf 1378131176279400482) (lf 9371783744745506291740) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 945844441829752844) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 7231925395697705566222) (lf 2023543) (lf 2023543))) (node (node (lf 12147957893) (lf 774706000279396382) (lf 12147957893) (lf 12147957893)) (node (lf 8120639529) (lf 9371729708147047514152) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 891802896977936420) (lf 5973401685) (lf 5973401685)) (node (lf 1144052310303523002) (lf 882790196742488090) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10551960982613844549646) (lf 963883575726948419) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 17248698450) (lf 17114587355) (lf 17114587355)) (node (lf 3375385) (lf 9224471005331995918372) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824421) (lf 7527172381168909221904) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789254) (lf 9150512912042392404040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803273) (lf 8560090967907697573900) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 9076689904751377694788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363464596172608782372) (lf 7600842271570151194654) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119861130461395) (lf 1157509776159227918) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204310323383) (lf 9224254820455253835790) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429659271) (lf 783718698635870248) (lf 14429659271) (lf 14429659271)) (node (lf 12685107355) (lf 8855337967672552390696) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 945847192018108454) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 137449289236506) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319065) (lf 1135039055815114819) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 8855337975369133785142) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 16778535034) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 7748524314949199642662) (lf 3260709) (lf 3260709))) (node (node (lf 1523886) (lf 7379400274593406222360) (lf 1523886) (lf 1523886)) (node (lf 972891882211819716) (lf 9372081006510169096264) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856700463) (lf 891789699415851020) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227987) (lf 1107993268392411204) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 4630814725) (lf 3228003) (lf 9076843034835289964626) (lf 4630814725)) (node (lf 12819226791) (lf 6862900449926877265948) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 9372081013107238862932) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 9224470992137856385036) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105863934074890) (lf 954842291477438480) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11437260579666835947558) (lf 9150422816960100646942) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16443449557) (lf 1107974028549603342) (lf 16443449557) (lf 16443449557)) (node (lf 136905641238745) (lf 9224470993237368012814) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029725442059) (lf 927837185984978990) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107381) (lf 8043618180232095678508) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1157560356110778418) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8560172045895129923620) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631073957) (lf 6862900443329807499280) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571875973) (lf 9298239977124063477814) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 6125012663782550487052) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 7748515314347014651954) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751668229) (lf 3441009) (lf 16375513198) (lf 2751668229)) (node (lf 11879702697) (lf 6862972507520915324956) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 9372081028500401651824) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 9002749776382260445198) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5435957263) (lf 1143997876692082712) (lf 5435957263) (lf 5435957263)) (node (lf 16577454263) (lf 9150566932148176764958) (lf 16577454263) (lf 16577454263)) (node (lf 14564384967) (lf 17248239642) (lf 14564384967) (lf 14564384967)) (node (lf 69827243630651) (lf 747682207921127450) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10478164998020239958042) (lf 1135007169977540662) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309023) (lf 7600959373956556062766) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1044943976006484038) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 9076743930354720194596) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 7600842263873569800208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757849154) (lf 9371909862027747311674) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129453998121) (lf 9002749775282748817420) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 1044932977467654194) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740152582155) (lf 3449251) (lf 24740152582155) (lf 24740152582155)) (node (lf 133603213615283) (lf 9371864809538799108124) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 9395511308) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 97866064740366) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474309) (lf 900806791725080606) (lf 14295474309) (lf 14295474309)) (node (lf 12416639129) (lf 7896026211044618059816) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 11007172644) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 8560181047596826542106) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 1117005965339246659) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 9372062977818008420398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1157560358258262098) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 7748434242956652068902) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 9150485859658302554128) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528773) (lf 8043744296414825070664) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 9076599801972504543244) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 945863681269973060) (lf 3260743) (lf 3260743)))) (node (node (node (lf 774704907479523460) (lf 3539327) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702591025331) (lf 9150368773764572102686) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1157516373229092878) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 9076689875064563744782) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100066162573446) (lf 963862685005930536) (lf 100066162573446) (lf 100066162573446)) (node (lf 16845889723) (lf 7896134297435675148328) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905947) (lf 17248337958) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 7748380198661611896868) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 417827) (lf 5756068777307456864272) (lf 417827) (lf 417827)) (node (lf 9445588753034933305504) (lf 7822347328837284118582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 141303753916526) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 9076689888258703278118) (lf 3211559) (lf 3211559))) (node (node (lf 1351112876781576204) (lf 7379409281792660979736) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1044953874766045380) (lf 9298276018015710412876) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13503521126143666798638) (lf 115458116829196) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3391829) (lf 115462009143366) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286731) (lf 3539287) (lf 9076843028238220197958) (lf 286731)) (node (lf 12684992653) (lf 9371765728147973521432) (lf 12684992653) (lf 12684992653)) (node (lf 1786062) (lf 9298122896727891165262) (lf 1786062) (lf 1786062)) (node (lf 13577380161132323012656) (lf 127552744914956) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980976582788) (lf 756683906732064784) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573477) (lf 6863008537417445982238) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230532) (lf 1157533965415399438) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 9002956941965119864846) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 810742494416699427) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 1125991177113255974) (lf 14967070931) (lf 14967070931)) (node (lf 1153061708849987774) (lf 9076545771971115532324) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10773096719422698307588) (lf 8043465042451602014224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 9371873831031705026614) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1157562559697469558) (lf 2105553) (lf 2105553)) (node (lf 3424553) (lf 9002956955159259398182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1613957) (lf 3211625) (lf 137453047332946) (lf 1613957)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095878) (lf 9150666042126304673878) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9224480056519836713138) (lf 7748326143371455447054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113811198697607) (lf 1080943082922598416) (lf 113811198697607) (lf 113811198697607)) (node (lf 135802102669491) (lf 8043681222930297585694) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 7748371185964799000602) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426501148682) (lf 1080959575597277230) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 9372062976718496792620) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1157540566109143108) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 7748524313849688014884) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 9150296708473952649232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964864197) (lf 8043681238323460374586) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1099005867796758692) (lf 8559982881516640485388) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326259) (lf 9076680887656518287410) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4899282961) (lf 3178869) (lf 1108019656671527022) (lf 4899282961)) (node (lf 16174686381) (lf 9150404801462079504412) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 725164211797442572) (lf 7583965257) (lf 7583965257)) (node (lf 134705544077493) (lf 7305658328797149446158) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936836693155233932) (lf 927827290380066844) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655849) (lf 7379481348182792060968) (lf 3825655849) (lf 3825655849)) (node (lf 14430134471) (lf 1157560354500165658) (lf 14430134471) (lf 14430134471)) (node (lf 139105067032763) (lf 8560090975604278968346) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861581) (lf 927851479636181059) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 141300532625478) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 9224416962136467374116) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981531652230) (lf 9371729694952907980816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007083520135) (lf 9150666026733141884986) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361843598065704) (lf 7748380185467472363532) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 135251876560946) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217707533) (lf 3244411) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390684339) (lf 9372026939125384740892) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522263958689046594) (lf 1098955282677243916) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775538391) (lf 7305793436785970806798) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 116560313417880) (lf 981871586225446942) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416524441) (lf 7600896320263237877800) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1125990077601628196) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 115459056353306) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1144031961552699459) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9150666023434607001652) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 1157559260223012968) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925))) (node (node (lf 1044936279962468516) (lf 9372026932528314974224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125765) (lf 8855419050058031251528) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052578913616040) (lf 882782500161093644) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 1044942873072304196) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1097860) (lf 3440993) (lf 137452242026566) (lf 1097860)) (node (lf 26941189316623) (lf 9371846792941266337816) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493409292) (lf 9372026966613175435342) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140753663295664) (lf 9396142092) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43431850270731) (lf 810727101253836816) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443154597) (lf 9371765731446508404766) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 1157552657113350158) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077785) (lf 9076842997451894620174) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139161) (lf 981879282806915107) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 9150566937645734903848) (lf 8389107771) (lf 8389107771)) (node (lf 14698569883) (lf 1157533967831318578) (lf 14698569883) (lf 14698569883)) (node (lf 1056889) (lf 7748434241857140441124) (lf 1056889) (lf 1056889))) (node (node (lf 95119098552453) (lf 7379400270195359711248) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868501719538221060) (lf 9150548930943806783542) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 876579) (lf 7231763265011608305676) (lf 876579) (lf 876579)) (node (lf 3440941) (lf 9224416963235979001894) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 134155988795496) (lf 13355835527)) (node (lf 3288703017) (lf 6862945485923151052828) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 9150666044325327929434) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 6567779558648170446862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837190414786694) (lf 1134986279256612880) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015642841255) (lf 7896134291938117009438) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003847) (lf 891801247240732698) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979499) (lf 9002749782979330211866) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073901723) (lf 981883680853491747) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 7896026214343152943150) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 17248583748) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 9002902910864219226148) (lf 3326211) (lf 3326211))) (node (node (lf 1324087979945549858) (lf 7379454313390888255504) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1026937276964839556) (lf 7896134307331279798330) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 108863597101106) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188989886728896516) (lf 3252619) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 801729253753634828) (lf 14027448521) (lf 14027448521)) (node (lf 9150688575524852891828) (lf 747675610851360782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10537345157) (lf 1134992876326117404) (lf 10537345157) (lf 10537345157)) (node (lf 3825639449) (lf 8855220874082240544808) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 801730904430362660) (lf 16577650887) (lf 16577650887)) (node (lf 1144052860663513274) (lf 7305793443383040573466) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870927) (lf 1117004865827602467) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 8043744282121173909550) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1044950573076250706) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 137449960325156) (lf 3293455) (lf 3293455))) (node (node (lf 7046766631) (lf 9371765723749927010320) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575865450695) (lf 9150503904843137646664) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608430249) (lf 7231925394598193938444) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227973) (lf 7748524331441874059332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538661834789) (lf 8043537107742221467678) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 1125988426924900364) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310421719) (lf 882783599672721422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224793) (lf 1116979577060089886) (lf 12282224793) (lf 12282224793)) (node (lf 67623924949019) (lf 7527172394363048755240) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 882796797234806822) (lf 14564368585) (lf 14564368585)) (node (lf 69827243729007) (lf 10335666202) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 1144034160575987747) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9372080995515052818484) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 17248977012) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 9002893904764476096550) (lf 3490079) (lf 3490079))) (node (node (lf 12483674284) (lf 5829873772398985314328) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035269) (lf 9298239987019668127816) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856929839) (lf 7748524300655548481548) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457359) (lf 135253084520516) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 565253) (lf 3539297) (lf 127557442535506) (lf 565253)) (node (lf 11142328850567662002214) (lf 6198817663272125448220) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027432077) (lf 9298239993616737894484) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 1098955282677874700) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863667727) (lf 918813493921341456) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161715) (lf 7896044219945569435678) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443416787) (lf 141296774529038) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32437673631771) (lf 900815587818102830) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9372062974519473537064) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 17248436274) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 9224173767756588924964) (lf 2105593) (lf 2105593))) (node (node (lf 125905424130181) (lf 6420178585559972954128) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713432342661) (lf 9298140897932261146678) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 639588120282644492) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 137450094542886) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1677860869) (lf 3342703) (lf 1108013059601711208) (lf 1677860869)) (node (lf 7583703081) (lf 7379472334386467536924) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 9372081016405773746266) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 8560027918612425900046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973581) (lf 783709902542848024) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 8043735266125826129950) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1044923634571608090) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002875) (lf 7305658335394219212826) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 119859250954395) (lf 981884780365135907) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341791) (lf 8043618181331607306286) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1157562556342026308) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 115459727441956) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 7379472327789397770256) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664488512367419458) (lf 8043744288718243676218) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 115460666966066) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375302656034) (lf 7527172387765978988572) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 1157540562351046668) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 7305712371992677990414) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295441541) (lf 783713199668355102) (lf 14295441541) (lf 14295441541)) (node (lf 8120639513) (lf 7379508369780556333096) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 945846092506480676) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 9002893898167406329882) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 981897974504865827) (lf 10671579279) (lf 10671579279)) (node (lf 17114325167) (lf 9150666020136072118318) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 115459526344786) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 9224480012531250675748) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335525) (lf 7600959357463881646096) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575865442438) (lf 9298086864632337252424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803241) (lf 97865930522636) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 9224263857341322543172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 7895990176750040891422) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133055269994707) (lf 738678859104550926) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204310192311) (lf 7748524301755060109326) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429905049) (lf 900812289283219496) (lf 14429905049) (lf 14429905049)) (node (lf 16845873339) (lf 9150485872852442087464) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157540564095877158) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 6567788577942053109796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319057) (lf 1144046255204073507) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9150485880549023481910) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 17249026170) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 9371900864724097204300) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438324303) (lf 9002902897670079692812) (lf 69826438324303) (lf 69826438324303)) (node (lf 3277139) (lf 9224471022924181962820) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1155205) (lf 3260771) (lf 9224416987425234813010) (lf 1155205)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 8855419057754612645974) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577880243) (lf 6051225688587089690638) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 963849490866135056) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855654) (lf 9297996769550045495326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1157560353694859278) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 6125057707475405668378) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738724379) (lf 954858784151855150) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9371864818334892130348) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 1157562555134066738) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102788) (lf 7379409277394614468624) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377247941) (lf 9372026953419035902006) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 6567734521552385032204) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 8560172053591711318066) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4899151877) (lf 3457393) (lf 16509747310) (lf 4899151877)) (node (lf 11879702673) (lf 7379481341585722294300) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 9372081032898448162936) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 9076536752677232869390) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5436219409) (lf 756690503801831452) (lf 5436219409) (lf 5436219409)) (node (lf 16577388711) (lf 9298140884738121613342) (lf 16577388711) (lf 16577388711)) (node (lf 16577667287) (lf 88521021702170) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 9002758790178584969242) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478164998020239958028) (lf 1144014369366392867) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 1157552660871446598) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 9224317882944665042980) (lf 3211529) (lf 3211529))) (node (node (lf 127005338427527) (lf 7895990169053459496976) (lf 127005338427527) (lf 127005338427527)) (node (lf 118211393167559) (lf 8855419042361449857082) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 9076536751577721241612) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 9003056040948131495986) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42332338626571) (lf 3506553) (lf 42332338626571) (lf 42332338626571)) (node (lf 133603213631667) (lf 8855419025868775440412) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948497) (lf 10805673996) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 801718806379905038) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14295670941) (lf 927828389891694622) (lf 14295670941) (lf 14295670941)) (node (lf 16711622839) (lf 8855256902879259574312) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 17248321572) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 108861986488346) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12819095695) (lf 1135020364117164099) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 9372080992216517935150) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1126015366369067090) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 8560090982201348735014) (lf 3244315) (lf 3244315))) (node (node (lf 128105521160357) (lf 9371864802941729341456) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 8855401035659521736776) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 7305793435686459179020) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 9002956971651933814852) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918820095555379332) (lf 684626310546522128) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915996995749) (lf 9297942726354516951070) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369477) (lf 801729253887852558) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372063017957968232630) (lf 9224263827654508593166) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 117658348617862) (lf 981877083783626787) (lf 117658348617862) (lf 117658348617862)) (node (lf 12550824091) (lf 8855364989270316662824) (lf 12550824091) (lf 12550824091)) (node (lf 67626072694811) (lf 141298385141798) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061709118619870) (lf 8560036937906308562980) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7896134305132256542774) (lf 565315) (lf 565315)) (node (lf 1810593) (lf 141304022384750) (lf 1810593) (lf 1810593)) (node (lf 3227943) (lf 9224263840848648126502) (lf 3227943) (lf 3227943))) (node (node (lf 11879686309) (lf 8043492068447412797464) (lf 11879686309) (lf 11879686309)) (node (lf 14698537165) (lf 9372062994310682837068) (lf 14698537165) (lf 14698537165)) (node (lf 13503584176538449985582) (lf 945832894944395276) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3490133) (lf 945864780781600838) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p33819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2961b781a50afa0dec20284070836052c23180a51979118e38b8713172a195c5cc40a58e321c5c1bc836708c6029432b8b9b148e17cc08c8b31151a02a411140a58e2615d41bd836714922e2c08c83a1151e0594052800e971306941b38375058205ec68c8d591af235f414c82590f421e94390872d109a1fe45c48d67094e12bc6a3803319b20f5a6b3cd59070635f438c87170e2a160c2ba866308ce1a243158d65172217741f484d099b315d41bd8367094e12bc6a3842f006642b25c4cd59070635e438b87130b0615f42528d310f47120c2338b890cae2e2a3bcc7310ef1094e66c82530f4616643118d1699b3094c38a87130b2a1b3c1808d1697fb188c5d0c3010d9d1e8e38a87130b2e1b3c18087a29703008c20d83ae96cf0e0c23449e9a0de1fc23d1c2531a2d163600590630315094e28684fb02f61c5c38a87130b1a164c2cb86cf05da27a45b387291ab61924325825305260a646ae85af0b5219fc69d8d51094e0e045c087a30f061cb43ef83bb07b6128c6934b818426322c015893581c2003a3d1c17b126a06b2129c5930b2e1c5438b864b04d6192412781a502f61c642c1857506ea0d9c129879f0f421c7439087cb0efa1f644268bfd058235743d18ba1094e13446a886650cc60f241e28b81035616ec2df8b74970317ec2f98b8097fb164c2cb87150e2e192c0bd85a91aa206bc49ac1cd051e33623d1cc11191611f40d2837506ce0b0449a8ba10b6a00bc217840307a210241ec83930712349a394c5970b26093c0bd87170e2a0e0c5fe846b08d2129c23e8649181a09643d087a30e421ca43be881f1822326483085a91ace421e0e781aea0c30e0c0d2817b0e321c4c1ba8367058236042578d49085e425432b8b9f170e17b42c84c1182f642a2606c7170e260a4c14c867f1b012ff61c185970b2605ec38b87150e261fcc3fc87210e5a1f643d2825904ae0a4c14c826b0c9636042d785a90cfe35246b384a721612d9e38b87151ab235e41c186490c9611f41358b6693d327a46b64b6f895e42ba5b6c3830c5a18ac5b3c257215611a25acc8090ff12c9e1c28483094a306a4f4c24f06de0d9c6aa83830c52164c27d81a50e321c5c38a871306f20dd44f487a30f4a1ca4396881f0ff211a4241906116b22d9c61d8c3f0bda17bc3188c1316ba2db41ff81ed0446028c1488bff210e2c9c4f58b6980ce31825b3cb5908fa18a438c87150e260dd41b7862f0c562dbc61e82910bda009460a83ff17f92d6623e86290e321c541ba836f0bd617dc5b3862f0c562da4606829107fe2d625fec3af1a5d2d9e23e86290e321c5c38a837506de30e4605863107fe2d9c1488b599a5e2c9601483ae93d30d9c17684fb034a05ec38c87170e2a1c4c1bc825721062d6485c90bb187230fc2f985f116b630440f6822301460ffc59289e917fa019c630908719bd42ee1c1862f216d307660e8590a1730e0c31890b78b2211a460ec81f182f20cc3fb4b5984d61c5c3898b59182e17bc60e90b716b9307613586290e2a1c4c2c1857d0c5e18b460e90bb16bd305e38c87170e2a1c4c61d862d18792d6613586290e321c542c1857d0bd617e485c862f0c5a305c5ac90bb894a07b401381a319bd42e613587190e2e2d5c85bc1ed19be42d601281a2a1670e04858c3df07752e862c9817b0e321c5c38985830aea16ac2688d3b126a06bc0d881c90bce0f641dc85f50bf62e7a2c6c50d0b1a185430d86cb17423552853c22303e9425638c87170e262e8c5cd85f117052e866b7893b034a093c1b38375058205ec27d8ba10e521e040fa820d03612e861c187170e2a1e8c3fb8255174211a249ec5910efa219440d493b853235ca49cc027001d163628684fb0e2e1c5438986cf05da16642c68293053219f46b9458d849e069438c87170e2a1c4c1ba83670b1a42c416090a706fe0e0c49c893b127a25046938d590be6168484a862d1ab542c60bd87170e2619ec26784a7215e34ec1c09080a15f0e0c235825921571fe440487a48b1b05ec38b87130b1a09643d2872d0ff2355423590ab094e19ea855c1a5049e0d9c1ba82c102f609643d2872d0ff21e84390877d0b1a15d41bd846b094e42ac6be84af1a8e00cc1eb842f215b059408250ab894e05ec6b984af1a8600cc1eb842f192642a610981b0926b1c5c38983831276250449a86571ab9429e0bd9080a14b07340d750a382f60a64840c59121020962850c023001d427e38b8713099219ea5d0c62f0c622e8284ec77d0e421e8412c509b804a03aa84cc5930e321c5c2c385830b560fd42f35097804a003a84ac17b04a6424e0d89091a0a61e82847c29904b1423640f8590a1171e7c844c8630ee1421e1bc83670042081404081f10446027c0075085a10642042c8508384e6095a3a2c8630e89420640f907f90661e8a83ec37906de0094105507b8b5235f283cc65d16b941de32e90758cb6304a839c7170e2a0a1c3255071805e003a837c8630f9541b606b800ea0d71c5c3898915125a196449450698056003a833c2890c95419600590638ee2218c38d506182f6164282fc591077a417640d905b90ca1f62392c72520b320742c84b2b8e2e1c545958b470c5a2d2282bc4c708f54156427881ca0a721943be505187b634c2827c17b036141362d8867ca09705f4129504982fa0952232c38308c9) (ReplayFast.packedGroup 6 0x1240658ae3005a44ca524c7190e2e06640c685e6907720ec6b749cf8e2624fc50381a916f201148a989ce927f20ec5c387130e2e2e8c38a8ba51ade18b45c5483b970e1c4c38c8b9f0e2e2e8c0d48b790b72111c38a8ba50e1218a449f859b0bba165c3258b93163608cc18c860b10761ccc43686e10a4e037c5244b93927e166c38b87150e3206a42ee85970c9616b42f3837522652e2e06c8b60970f1c543898ba50e2e2e8c5c5862b035224fc2098d6e927f1c4c38c8b9f03522de438b8ba30b72358a209c7190e2e1c542cd86490b2e177212ac3871a5d06a6389893f0e2e2e8c38c8715174a161c2c181a908262e2c3158d6f16f60ff41fa8d2f0b56166c2ef80170ca619240e4826b0c32345c12a879f051e1c7466f877103112dee2d08b33804e0eba209c7130e322e7c0d48b7b08861c545d285230e2e2e8c38485870b062e4c1c2916107f616dc8b28b33139e08e4305883b0e661f9c20980651492037c2518b610c5a35ba599c7130e322e7c2c3837b06f2032c04f80a116662e1c2fa8d6ca2cb2e4c1cd800ea2c32e4c1cd872097271c4c0d48b7b0b0e160c1bd837907ea00cc5c980cd18c2273c032800f01ba29225c9c01f0b06161c39083f48353161c2c1857d03520e4c893841f1283007c390c033001d06a638a8713174a1c5c5d18b8b0c561c645cf81a915c616ec2048d631ade166c39041a98e2e1c542c3858306f20dd48b08d6f035216dc1fe81eb07260e541478652835345846b784090b0e15f46b185d30e420e4c0d4841e8e430f64389893f12821c5c38a85830aea194c324826b0c26185c30c8d731aaa345c12a879f0e3a1f2c3908d2f07d2350c26884af17251c8600b838c8353072420483d90e2625042c1847d0726449c697801707161f2c3e6871d0e421dec39f81a922c7007c00741a987b21c4c49f802f006a0f0c0278c9319fa2e1c04a81a8a2c31c4c38b8ba30e2a2e942c385830afa0dec1bc83750c5618b45c58b610726449c06f841f003e003c0178035019644cc03e515f8062003a8aec38f22b741bc3eb51598636149c34b86e110b2455e437886ca2a7161c1bd837922a5455684c85dea2a701dc0665151890a445c42c514f8eee1f4e40487d2a29b0a3c325514b8a4e04fa8a4c5910f96451e4318818a28b0dbc1b380a5060914463108510a287165413451418b4641ce30c9072a27f11ac00587f710661c9a89ec04f0ef61cf6431873ca27724f40d845118e2a1c4c3668511014942e63c290b9077544e626383d6a26f00cc1eb51358e26157c2c55133848606340f0512788aa449a88ed11d027d1fae0f481e704861faa898c575086944be1b3857502c944b62ce83ae90ef15b437b8877101544ae2d281a0a253167c0d0512787260fd2892c44f0aa644942c583ff09de0eba308c7190c214496294852b075d448e3df835c95472a8c04a809314e52a8e5518091167944860f081eb0b5a071a88fc18d03d519fe33f85970d05205e39d881690b71cd442d511d8ada1d94437880ca23721bc3c6511982e614e403d814aa22f21bc3fe48138e72204c2b647eb8b46068a3c9c793102a1faa88ac791108221c243bc87910ed444e43787a8a22307a401a83faa21f13d435450eb806a43aa3afc84f0ebd44362bc83fca21716741d65109843a07d2883c62304d144160c6820aa207176c3554c4b989631241be5101868e07d2674cce719d20df287fc13f04ee1d9c87ec85d0f5543ee30d8598a1f318542cc50f7831a0c9414850f58b5a1662879c32504860df2878c4ef08aa0e4c1fe50ef8a6e1baa876c28b03ae0682875c5b3038d43a61ca8598a1cf0a1413350e5850a038a871c6230b31094e129877ca1c30c6c86d50df8efe1d36427874ca1bb0c040fa46f98e161be286dc70d0a4e0d7409f87bf21b321bc3b250d78e2218241ae883f10821f0a86ac49508f1434e437883aa1a31fd44278866a19f0fa41e750cd840a01f2865c5a30b31432630f8598896315b4258880b100721e440150c7851e068a84fc93d035930de3908bcb90361642576c4ff17312bae1bc836f0052008c10546c18b0e0dec1bc807701911ad638a87130d6a1adc35e86c1186d2b9638c871715da2b942dc8aea8d77187484f46b58e2a1c4c35d8bc50d6a2f2a35dc6bb0d5e2f0a862d0630771430e40487de8e471c8c00550c185260412398c78508d61cc43fd50bfa1121dea66cc7190e2e3362396c00b0e571cb439550bd8e621e1285dc785077a42e639887e0a15b1f641de50a987062e523a5c8650e954276263909580660412849c17b213a06c2847c17b0532424c2315087870205ec38c87170bba177c1ec81c9077206b4831c7df10121e0a830c7a10e421df48434d678e321c5c2de85bf17352e661c18b9899b316f42df8c26973b0f7c1dc4b99895e2e561de846b0f471f64129c8650fe5029638a871304a61b4436685950b2e185430d86210c4602943d18d1697130e44547c7cb0e3a1c6e38d800a8f4715f42c184a506ce06941ba82c105da35546b787a31ae5291e10281a28f470e0c38b871308c60a643d2872d0ff21e8c69740a59aaa0bb405287f90e5a1e946b98d1708c705ec84740a5814a24ec68b40a587060bb45c48367034a0dd4160817b1ae602942338d6f1a2e1c6438a82590f421c8442686650cc618ac84085eb1739)) (q (ReplayFast.packedGroup 6 0xde41ba911e90171dac4054a598eb22174407476b90f21daa51ac02722592136432884c942b0bbc84049cf82f205f466844138e2e1c4c20944698e4e002a209c4cf0cf5095658f825508d234bc50185830b0e0fd423487170e2a0de41ba841303d60a3c2d1864d0c96125c30989ce94070f8450149cf8aea160c268871317ca1ea66a18d55095e35ca234c5830b0e0fd438c87170e2a166c2f385dd16ca165c8a642558f52166c2d587190e2e177c2ee83d9139e34bc2cd82550e2e1c54234871d8c9624d4324446983920954234826b051e05f41bc836f19be005c0c487710e3a1e7c12b82ed001e07cc507c01f041511a630b837f0e2e1c54326847d1aaa005c1c787cb0e3a1fc423484fb0809273e68b87170e2a297241ecd171ae60dd41b389ce8f5309543d4883d13d70354007483d8e2e1c54836864c8827161c2c183fd0e321c5c38984131ac630ec5f887eb8b7e2c523f2c5a303411ea61bc83750f52425c0f547a98b0e160c1fe8b7b0827161c2c183fd0e2e1c4c6b18d2f07c21e345f942558e26161c2c1837906ea2c7c20983fd04aa00d40f48d631a5e33f40e783e115f1095658f841304aa191c1bc83750f5200c40f447a98b0e160c1fe871316f61f945078d630f1b16ec57c46478e2e1c5406980d10c99104e58f82550b0e160c3c6803307e9095612a8b1f001a1c6438b87150b0e160c1bc837508260a3c2d1864b034200cc018859703d20fd42ee4413801a01cc209807f05a9104e38a87130e2e30fc38c8c3d0b0e160c1bd8379107a032c58c802f013e02842dd83f516be30542f385f51ac90b5638a87130b0e0dec1bc836f019a082c4f68b691651095658f800d0c5201cc38b87130b0e160c1bd837906ea0b5407280eb00620a3c0f08033005603d407983f5019606a4209864717e6095460d42d5963e003416a80e30062003438c87170e2a161c2c1837b06f200cc01580f501e60fd406581a90fd6166c3d447eb8b06161c1fa86290e2e1c4c1ba87eb0c8e2fcc58b804713d5191e2c1858707ea1c6438982cb0c8e283c58a804713cd191e38c87130e122fc457c8a5917ca16ec26c915885ab2c7c314828f0c8e036401882d4941f16e46958a0387ba34fa3f2c7170b06161c1fa87130fc90b5638c87170b0e160c1bc837503c20b548aa83fc85ab0dd41bc81e10e2e1c4c16a87e597e628540248b1685ab0dd41bc81e116f61c6438b85e70e261c245018af914b2283c16a85bb0fc9280e1ba837903c21c4c38484e10b72336c67c81cb146a280c16b915896f71c643898a13162a01245f8478d8b361c6438b87150826177406f878c96cb1c6438b85870b060de41ba81e107ea16b42ee4b1f89462dea57dc30503e92ab63ae8108907b161c1bd837906ea20f40f04a49857e19fa043c391229e0622039c073010e003a039c03100e6337c389837906ea292252ec61920cd277e04380730e260de450389df001e318466f8375016e324c0168a4983c233f40e58afa8f57087c0e14087803e0dd41bc80730e26021c57d81e1001a161c2be837b06de082c0668b1f13be318403180b714ba324c0a5821f03de04a4055408780e61c4c2c3837b06f20dbc00f820b019a2c7c4ef8cdf18c206040318b6501b62972039c7130e2e2ffc38c8bfb010e00840398afb0b761eac0cf859f1ac528461da893ba0ba16423d5c205010d1ea62ee878d8b2e192a13bd0d30f1901ce04380210e261c5c5ff8715180201cc316862b16ca2fdc0c680df010901ce043802100b205fc38b871317fe1c54600827713be01cc52e80850a4e0c6c0c68b6505a21d460b590fe80e7021c01080731ade168c863427784ee0a3c6b742778e321c4c5fd844b047205bc043805902fe1c5c5ff871518021c245b2831505a224ec50882770f521eac39987350ea21efc3b380c106ba29248a58a5c9493022438b87150e260dec0a080d3225e1934556814f198524ee38b871317fe1394168871518020c540b7817f04ee1ea439987570211021e38b871317fe1c645fd893b0b762bec0438a49031e064438b871317fe1c645fd85b917a216dc2c3858307fa0ebc2518d6e9637161c2c1837906ea4442524c0871ade20fe2d1828f2169021e389871717fe1c645fd893b0b762bec50389df0e2a3004316862b16ca2fdc0c68193163e021c41f4a078b0e0dec1bc80cc92771c5c3898bff0e2a30045038b65163624ec5248a5d1ade037c3158bf69277358c0ec8713140e2d942cf87170e32177c2d4837506ce0a1416081a91a2e24ec67e4b878e2a1c4c14c8d8716f31b3c5b0c30301492c6e3898a07051e2d92524c713140e2d942c3837b06f206340c98b1f019a021c4ef41d98b3e1c6438b85ad03b2177a503cd630b3e1c5c3898bff0e2a300438c837506ce09ac3168d6f2282192c68b85970c26177c6b981d9139f33f4160893f853206a240cc8190b2120fe06f8a5c8e6f1cdc41f483d805a032a3f2c4e522b1021e09d81f700c6021c63045e78bce164c2f2465390821f92326c6530b2a193241dc379088f0dd40f441a98e261c645cf81a916f2111c38b8ba30b7220ec58d87090466182c41e87350eb224fc50382d702da1384084483b8e2624fc5038b870e322e7c38b8ba303522de42dc8715174a161c1bd837906ea0dbc41d862d16c2273c6b18a490416038406f800f00fe) (ReplayFast.packedGroup 6 0x1fa2a6c54d22c51fae007854d80661fac38987150b0e0de41bd80cb13da280c38c87170aea0d9c2f384350a9a1c543898c15017e2d7c2fa8a3a8fd71c4c38a858706f20dec06589ed017e1c5c61f8a0317ea16e40068c8f13261fac05b85a50756106c62d4a0394061c4c38a8a2d13da0de41b38c15142600c41118a3b8e2a1c4c60a8b5f012a325a3a9c8150ea528b61bd858706f2032a509c7150e2602fc1bc83670bea2d7c01882229407161c2ba83c30869030611c844b0181279e38b87130b5219ea4efc6130b3626e62d4859893271c5438985870b060de41ba81eb07f62c640238bf490b3458c12a893910b121b626380fe90b3161c2be841e8d2f05b416b84e502122e8c34b4769902a1da23ffc5870b061ff61eb83d10b560ff23b2c5a10b31191e3238a6514aa048451646478c8e2a8408c8bc48ea310bc20347338726107a323c11f022e2b02078c0f1132601a44dc40f180ca019c51d40dd99f235a414c8d12817f1d9405f80dd0ffe31a206ec751017e15f438a87170b0e0374607864c81bb1c4c38c80f114ce037439087190e2602fc2be80f114ce037c60c8aad01ba1c5c61d864714260b5c27287510eca1c242c38583083e0e142d08487075a1ff41fd87330b6e216434b40dd8e2e1c5406d80dd0c991ffe38987190b0e0de41bd80bf019a279c3b2857d06de03c4533814b0b0602dc64c87ff142601145f89069001a009c1fa842f080e04ac05647ff8e261c6407887ff14cd1d4638987190b0e0de41bd80bf019a279c0788a670ea22c540218a130fff033c5d2800e8ecb1c4c38c80f114ce1c5461e8717187618ac31687fe8ea31c4c38c858706f20dec05f80cd13ce1d9412a8715187a1c5c61d875116d618b463480b7193202fc1b7837904161efe01290688ecb01cc05f87190e262da4591475186f20dbc882440f84b60c12078c0f10e661d943df87130e3202fc1b78379081e082c591858706f6018c3a847b78b4a0eb226ec2b90cfd103e07887330eca1c543898719187a149c0b580bf0e2e30ec2c3837b06f203344f384dd18321edc3168b6b1406018c591818d081e03645bd440f8e261c64078873309ba103c60c47b78e321c4c078873309ba306443687650e2a30f418d85270e121b7435687130e32161c1bc837b017e03344f38715187a0c6c293816b0afa15d4501813d00ca044c4ef841f0946125428a8d5b09fe30ca26ec7130e32161c1bc837b017e03344f387fd0eca1c5461e852702d61c5c61d857d0c561374501848700ca0e143db47bf8e261c6438a8c3d0636149c3b6440f8e261c642c3837906f602fc06689e701e21ccc3f38715187a149c3df8385072601cc0328445081d1efe38987190b0e0de41bd80bf019a279c07887330eca1c5461e831b0a4e15f43b680650f6f107c4ef476d82d604fa078c7130e3205ac38b8c3b0eae03c450984e505ae0422078c0bf0e261c642c3837b06f203c43a8c0cd13cd03c638987170e3230ec0788c2909b220343b68715187a149c0b587090ea20d6c16581a901de2b0c2a4856d017a05523a8c8590e261c643a88b6b0e2e30ec0788c2909b21c243db80d50d26196c0d480f381e6003a078c7130e321d445b588590f7e1c5461e831b02d602fc38b8c3b0e12161c1bd837901e203dc56181a905960cf41ae87b701b2033460c89e709ba08d41188697162a2c8c2db8a5c8ea31db43ab87130e3205ac05f87171876161c1bd837917ee284c3a8856509b230a407880f7158606a419e8155011203244f387130e321c5c61d875109b230a42b2875717ee284c16887bf0eda1c5461e831b02d61c2407880f7158606a419e835d017605523a8c7130e2e1c6461d82d10e2a30f4316870910b21a5c5fd8750981f128c20f4bfb8b6e1c4c38b8719187609ac09d80bf0b0e0dec1bc8375019a279c03289df17f61e340f481eb17ff00c484b4bfb8b0e160c1fe8027072603aa3a8c5b70e261c5c38c8c3b05a21c5461e862d0636149c1bc83750ea205fc0f581d116292fde168816b09ca04225e8c7170e2616c415b861f0cf91e2642087889637007c102819e955b1c543898719187a149c28f8a6701be30623acc85d0eb11f063e0835c817f007c05f800e901f0de41b3854d836a088a05fc7130e2e1c6461d80bf14260b5c2728715187a1c242a685270a3e148c5338c1900e6037c03a8b6b13ce18b439c86970b6e01140218bf116362c5239cc16d10be1ce455647ff9832037c5b547358e721ffa2a6c7130e2e1c6461d80bf14260b5c272816d00b21c5461e87090b0e15d41bd802b006604243ab87590e661cd43b2880f1406299c0a0912f15862f442b6854d086a303a5e8c7130e32161c1bc837b0196279c2c18449088a2fc4039841b07e902fe02c87150e261c6461e871718761c242c3837b06f2458c07680f301ea00ac5d28ac3035230a40658a6702d20b2c19e84d90a92279c293831b21c202fc88e47b78e2a1c4c38c8c3d0e2e30ec315862d183203645b5473b90c20a8439d87b6974b1c543898719187a1c5c61d80d30c8e306431587130e2e1c6461d80f301ea06a433f8c290cb636025d1c85f0ebb20543ae4b9f87b634cc2578d269727149c2b64b8b805a003a594c2bf0cf9280e18d813e8fd7280c69183df1a551e3638c87130f1a16e43f5478d8e321c4c3c68bf094bb))) (q (q (ReplayFast.packedGroup 6 0x2c345f485bd161d219e82987cc903b161c2ba837906ce328c63e8c87175616a41118c97086a323c0fa840709f630bc1768c970bd216a4647838102f61c6438b87130cfe0a4c2c8881b103a219442787d90efa219c0d881af0d8a2e8c2f983b91a1f16fc6054c2f894e07d417685e9070205ec38c871709f6164440d881d10ca213c3ec877d10ce0ef41dd86c5174617c45ab85bf0359300638a871318022eda5d5cbab1945036606c81009757327c643838118fa05ec2c3857506f20d9c1118c97086a07d42f486ef05da101c27d87258d8a1c9443343b5a0ba43841da8d42942b0bb484043b580561c5c3898381076a055c0078d77142a19fc07f8293019e281c0988a6705da08345d58cff19da17a45e2c17d21012eae1c0817b03621e143dd882321263464572c5e90b212856015800f02ae129c50380ad084233f46b685e9185d281e00f8a06876b0e045d585a90e321c5c389857d0aea0dbc1b383050a2a2854149867f094e2b946878cf919fe33b467b8ca909fe0bbc2358bbf17822f143f985b90be221943ec83b49a1f1ad45f38c2f82f60e0482f4ae5894e0dbc1b383050aea15f428a802b1ac235fc6658d6b1a1220ec5fb800f002230bc0e78ae4985f1e340bd8d0f161a048c64c8be78842101a586c7190e2e2f9c61785bf1619343e0bd85eb0be22ddc0918c98942b0dbc1b3830503ea08342ba857d0a2a0e046bb86b5223a33b450a8ca8975716a438b871321fe44146a68d0f1a7e0dbc1b38305175632c287fc7170e2643fc882d06d1b012b3e38c8717159d43fe2d487170e260dbc1b3830503ea0834264867f052600ac007801121fe458c882911f19f233b45d58ca8a23f17a488ec38102f644ea888c2ef197144161c08d09199631c40bd805503621cae005872b0f0543fe1b78367060a35fc6b28d1919822eae177871710762fdc5728b170b7a16ec5d54a1582fa2852870d09920b9434e0158cda97230d9c1ba82c10e2a35fc67f8d7d1a3235640bd8299095e06a45c886b321a31ac485750998b6a0de41ba802b001e4264863d09703c142660139098927f0d9c1ba82c11a8e35346a58cf3127e343a85cc59100161cac410508f9afe33fc6be8d1919820a641779092a0bb1c5c38985870aea0de41b78367194631f46438c8102f60e046918223192e10d40fa85e905da0c1482e8c8b20f22ddc2538b5396a619fa5bbc38102f62dda83cc4fb080d417682e906d8cf2349a833c5f318152cc638c871316622d0a82ec7170e263606264867e9a47348c6514d67841a424a5f9c7170e2602fc61685b917c92fbe5bf865918092f7e38c8717184e19645c64bc78f1a2b2c2f98b078e322c1a5d4c2b502092dbe6898d3f1ad203745b78d50962f1e3438c8717162e1acc5728bc70b7e2ea258bc7190e2e1c545f74b138e321c540d385f316261ac45864b07960e33645ef478d8e2e1c4c05f878d162e16f45f94b418d8a43442354b098e2e351c6b28d7d1ab22b642578b0b0cb22c2466c8be0967f003c2cb826506f20dd40e0819322412b2e38c871715952b4e2dd85bd16812b3638a871315aa2b4c3588acc959f2d5c56785bf167d356e3588b949a4f165c287847a9a470d9c1ba82c1192e31f464f8c81127f1bbc49f4cdb82ae0412585c7170e2602fc61685bb161533460ab802b001e04c406780fe96a70a4c8404acb96a62b2c2dd8b509987165c1344c9987020ef400586bd8fb2219438f46b78d6e1af416a4c1d895e2dde60e846a96eb0dec2c383790056003c056801f01992b6638c871715b2359c5ba85bb16ed31a64048c3f8ff211aa61ec3811b0e347c6b08299095e1cc40d84c3b9b0e423c68f4c2399f20374570d0931a252b6638c871715be2b842dc8ad895ff2bfc59e4b8f801e165c13280d581aa03f256ecb8d15ba16ec5c74aff984617cc57f8c0b0b7e2f4a580caff160216e45784b178e2e1c4c3c68b1698671bbc2ff4c29819e03f2597c7170e262cba59ec7190e2e2d1c5a285b91679308e38b87130f1a304a598cc090be6300a597cb311846196432b8b2e98471c4c38b8b310352196c5aa4c1b8056055c059482d90ca20b260cc37506ce0b0406e81a8982b16e45844c0f85323442600cc230d66309206dc59701b52fee411859081b7099c0158157001e036c0984bef98722c4c2df8bee97ef161c2c183fa96e71c540d48b710d622dca35cc6bf0d720b525fac15702712fc62c9802307552e96389892d0b2127062f889c1012629ea5d1c5fb0bea02fa558c17b213d29d638c8713156a2ac42f98a7497270f645bdc59120ba0ee25b5cb3d17b217cc5e949d79546275a31bc6370c8216625b4c24501912d7e2aa870696632cc483c8b5287f3117c12680ca87ef0fdc2c083f896470cbc3744b1988aa14ac2c54b158e221822561c71505ca18ec3534ac186361b7a556c4e90ab2113c2c54aa186e20d842d9822294cf00ac055480b8ada202c0aa4a5989b60422292c025225104fe0b780650a4a04fa52ac16b0e1a2e4a509c617092e11e22a6c2d709ca15b452c810885ab15340158a1314aa0b540074a13803e284a532c61b0d9d29560138a139426003a51dd0b9035d284e015854c9407087c0fa49ed9932323c3448c9e93cf18942cc47eb8c3a279a2a6c7eb0a9a009c16ac0250b0e1c54389857d083e0b5460049938836) (ReplayFast.packedGroup 6 0x26fc5708587086a100c38c81f10d822bfc5d189c1138e024c5404aff8aea035404487290e26165c38a87db0d9e0c0c2d8858309a20dec89789bf00622b842d68c7115fe06e40824aff8aea161c06a8089086a16b438c871717ee2bfa557cb0118ea2cf24dfc5750b0e03540448435080616c42d689bf037a06dc59f89e1161635b421285f117be352a4f0cd3f084a35924dfc0d5011207c44df86c11342254e557809113c11f6e2ba858701aa022439484350b6216b44a981f5036e2ebc6388b0715c22fdc58b878d0be21f6a5d7c72912a607d40db81bd0b0615d42d884d10b0e035404484350b5a2ebc5fb881d1612109469f4baf8e321c5c38a8713175e300c6048c05180e2bf42dd86b31ad52bb65f78c0892a71ca42d887a912a52b865768d7c92a72b841b78367060a160c2ba87290b6213442c380d5011210d44a981bd037e101c097810496ff161c2c1839707e52cfe38b8713181230145bf86591ae5254e570836f06ce0c1417685830aea1ca42d884d10b0e0354044843503e2254c20184070d8204bc4df89a1812a025c4d049538e2e1c543898c0912a630146038b311afa34646ac8d7f0cb24342570c7290b2e2cfc5d085750b0e035404484350afa3052394c7130e2e1ca466184a70cfe0a4c06a808906ce0de411181f505da30bc2d48bf71076343c5678ae119f1343e39485a9185e20ec5fb87130e2e330c253867f05260354044836706f2088c0fa82ed190e05ec1098d191aca418412c4cc381aa02241b38379044607d461785970e2a1c4c66186cd060613ec8a28cf319ee31948544cc381aa02241b383790e52088c0fa85750b0e10d461785a90e2a1c4c1b7830517ee20ec6618acf1a7e35946b58d51070210945a58d5b16912b3e38b8ace99870354044836706f2088c0fa81f10b52321c1098c311aca19e440e4c8781120d9c1bc82230aea161c21a87190e2e33fc67c8c6517c61e345808c758be6343a618c5750b0e035404484350b52084c6b28ad9034e2c0404a80970806101c360812f13292c0638c871716011ca606a808906ce0de411185750b0e10d461783750582160c26887170e2a1c4c0fa82ed186224fc5d98b9115e62c1c212817b04262cbc5a58b47169234746ae86b116da1ca2618c0d501120d9c1bc822303ea30bc1818c31228a31925d9c08906ce0de411185750b0e10d42c184d1127e2e442128b3095bb1c6438b8adc95cf144c36647db962e1c5c38a87db0d662b9c2dd8bb2960f35345838d8695e72bcc6824b87970e347a638cd3f1ad212bc6a84c31985e165c38a87130d9a0c0c27d914519e630c46824c6599e6109467f4ad38aea161c06a808914ef10d420349bf81120dec2c38379168629dc04980cb137d2b462be8ba118492b3e5678ad315a216e45634c5b85fe09a2579ccf3095e33da40ec717103a2bca618cb9919ed30be2ba80d50112161c2be837906ce2e8421a8223184b07d460ac2ff17af14542034ba18b2e1c543898ba0960f12bc6b04aed9a8e12bc6ac481d8e2e2c1c66c8c1481df34fc6b58cb915da354206ac5970e2a1c4c40e86cd0a1a207438985970e2a1b3c18080ef19020c0c06a85b1193e05f42d98c8706f644bc36684fb05da160c2ba84d1191612bc85782930e3b00c408240ef8e26165c38a881d0d9a143406a802d001e0094612837501aa207438985970e2a1b3c180821f005a003c2c18bd701de0c0c2c9871706f615f41b7871d004e007c14884a50296039a612c0d5005a003c10f81f10b5a0de41ba8b73038130060be825897eb0e041dc481d903a0dbc1b380d51926087c0fa830517c300b4007815717af281c0554b73831e07aa40ec81d19252bce5838be10b762bca3b8c591228e1dc2043c179010d2cfe0fa81bd04d1207606a821f005a0ad459f40d58b2e1c54389881d01aa16bc2cb8b731a4600bc0078bd7098e11dc5f5842f07a12fae1e0839b87361ffa5ebc02f001e15f42ba842f080e14540ab8a0701592dce5b980d501b6324c2cb802f085e2e5e0078403098e11dc1d087fe81b715f42ba837906ce145417f81f501b6088a5b9c0d50b2e415c06a85af16e616ac38b8713080e0f042178ca3192e323c64f8c8b18ea1bbc27f80bf186a16e45f54b7386f20d9c17f81f517ea088a581cb730d721c540d48b730d662e5a566c7190e2a02fc61886b3177d03562cb87150e26035440ec6cf06060ed60528cfc81ab0ed440e909901aa0bfc15c8cc28fb72c0c2de8bd689bb2fa43ed40d5876a207406a90990992300206acd430aea15f428a90990b521c5c389883b159a342466580d5094e137206ac17b1afe16a46b58bf70b2e309433c82650056003c0088407080a108464c805518e201e406a81f0984b1e3438b87130cfe2c1c1498b138be617c45f24acd8b522fdc41d85971802129c33c82650056003c56680d58056003c20380a901a92b3600881f1080e101403c84210e2e30bc5898b0d159a2b4c5674b1399f232e46128c5a961b1e3456c85f316262c3467b84ff195130be67f8cc118ca30960bd80551931307e037820a98031c5c38984dc97cb0e0485d904e969f1c643898bc71972354427f8b4f184a17cc60f4be38e321c4c5b54bdd8e2a1c4c5f28bdd0d622f8a5dec381218a413a5ddc7150e26300435c8bbd0d622eea5f4c84f105d2eae013841e961f)) (q (ReplayFast.packedGroup 6 0xe6c36c912f08061c640f88acf0d82025404b89a5133e16f44ca4a8d8b6616b45fb40dd81aa02241b3837904460372538d111184527761c087170e2641dc1de49b38d12198a1e2caa9012627721cdc71916020e6c2df85bb17a50e6e38c8717181616f45ea429594e2207206ec0db01aa022438c87170e260dec0f88295073616ac2d78d051ad235f41098acf07821ffc20186d90d8244bc4e080dc87370a5406a80890b0e15d41e2839b1a0a16a421a8c650ffe33e21cdc1f501b6035404485870aea0e6c4d94a75894e0a4c33f439b81b6144406a817b052a1c6438b839b0b52179c83d8d4b1b0e0f641c084250bd22dea1e2c29501aa161c2c183c51a0a16a41fd8c86878b0a540fa81f101b60354109907b073645142da906d0b6a45145fb8c3087370e6c15c85b48737036c38b87131b0216d214ac3c5052a2a3432a837506ce0b0406d84c7006607d406a80890b2e0dec17f912f14ea0e6a546c0db098e2cba53ac0db0b2e0f241e680d708ed0a561e2865501aa022438985870aea0dd41b38295086a33fc6328b4b05361bbc1608ba11a110a560fa80db01aa02242c38575052a26ce8a284350db3143c203429581b603541e281f103ea022438c87170b0e15d41b782ff161e16dc2f3843507b20a5412d8ad30806446436c87df81ee11b407346d981b6165c2c1912708ed0a562ba858701aa022421a80db0a22165c2c987170e2a1c4c5978295053610942038d4d08da1bbc32482d516ba2d343158d4885371a2c5964295965e129c83585750b0e0354044843501b614440bd85970b261c5c38a87131886351c6bf83bb0fbe20243c181b1035a101c14d829508da19246bc868b08461b6432c82d50c562d3236cc7190e2e1c545ab8b5b046e1b62345c7170e262d2c32c8b46878b07d406a87190e2e0f142d585e707b21a2c4d98cf319fe31946768381077205f43ec8865103627341818ae51a1127361b7836715fe0c124d9c6550e2e1c642f383d90b560bb406d80d50a22084c8a2893f1a320e044d984a7151a0eea4d9cd2701b51a2e1e285ab0aea161c06a8089086a07d4389837b06f22e8417f912f0d1633fc6328d0914ea1bbc04880cb13c91a2e1bd80d5011207d417f912f01b62e8438b8719078a179c2d585750b0e10d42db81f10b2e164c38a836f0426310c6a38d7f1366100c20386c1223211b43248d790d16096c07b80e68d17083c10882130e321c5c38a89cd0d162abc04a8097084626a44d286d98db2435a557c7150e262abc5c2862b16f92abe0d38659160926ce06a808901b615d42c384350b2e160c23b912708051f6e2c3857d078f081420f43c58caa07d406a808906f60dd41b38b0f13660b0459f8cff19f22e8c3ed8add155e0c0c1e383c5225e04123edccff07822b2c3ed4b3f8caa0d9c1ba82c101b603542cb8213098e359468c847705322b641e38beb001d26ce587865501aa2e844d98cff19f2342456e86ef07821e324d9c37b01aa02240fa82ff225e036c58781f10b2e084c6b289b300662e5a1cdc00f07a20e6c23b49b381aa022438b83c1079a1f6c3c6800f0cae2b240e789b2961f19542da4aff81b6165c56ac7150e262b4628686cc951b1f6443287a108c52146419885090d320cc43440d7801e035c07f4a718cba2b624e6c9b3034e2a3404889cc936729c404889b295930dec2c3837900de03223ffc7190e2e2b245a385bb16891ca638b87131696195c5a340dd817e2d742dd8ad481b71ca42d983790b560dd40f4872901b60f1c56880dd094e003c01387fe95bb1c5c3898ba3042633e46828d090dde02fc60985bb16092b4606a80890e5216cc1b38379044607c42d5837507820f3406d81e3031e003a06dc0d501121ca42d9836706f2088c06e84a70b5e16ac1ba80db159605ec1098acf1ad22cbc14982c103622e843c28d6b0f7617a4377882317492b2e1ba836719f234143c6865d0dde2b6468490dd0581036e06a80890e5216cc1b38379044607d406e85af0b561c5c1ba8d7d1ab235943c686570cba2b641608ba105fe036c6bf8cc109fe2c3a4dfc5130149037639485b306f216ac1ba81e9137e108406a80890e5216cc1b38379044607d417685af0b562b2c1e28ad117462b3c67c8d51080e05ec27d80db1a26037485740db8e5216cc5d080da95a31ca41e285af0b6616ac1ba83671afa33fc6b28ad10582346414c8ad895a31ca42d9857501aa02241b3837904462b42565c9bf01aa022439485b306ce0de411187190e262b2c5d18b510be22d52565c9bf01aa022439485b306ce0de411185af0b560dd46be8cff1aca2b2c04b8aff0582346414c8adc95ff1ca46ac80d5011216cc1b38379044607d41bd857d0aea2e8417f8d7f0a2a44bc66084ff157126fe39485b306f216ac1ba81e901aa022439485b306ce0de411181f50b5e16ac38987db137e0f1457f8aaf19f235a41098b4b0dde2d846b54aaf97c61c6438b8aaf0f192bfe2d985ab19fe35940e78b00937f1c6438b8afd1806301459885bb1ac91f6e06a80890b660d9c1bc82230b5e16ac389837507820f2440e8cf91aca35a41098b2f16aa0b043778ba11ad51ca62c185750e5216c426880d50112165c38a871306f61f6c3678303225e00c44df81bd020926fe39485b10b0615d426887130b2e1c543ed86cf06060dec06a8089225e) (q (ReplayFast.packedGroup 6 0x2c0c3458cc71aba347417784ff17822efc2dd8ab0935703542cc87170e2615f42ba81b90c32271c28a89c31355271e4d385830aea13440d2837906ce27160fa8cd10445270e0d2836706f2269c0dc81f5044608342ba857d0a2a160c26884070842029c05489c3160e43045f249c3834a269c0dc81f506ce0de411185750afa145420380a9014e1084106858309a2064c35a8bbb18e22fdc082883b05262ac458b85bd1779269e2c1857509a206941bc837506ce269c16091450ffe270686982228fff06948a283030b0615d4268893f17220d9c1ba82c105da05ec4e0840709f62dbc3ff842521a6348a3ffc1a5127e160c2ba84d1172227041ba83791836348c10981e90ffd27060d2836706ea0b042c1857509a2161c8699130934f03542cc87170e2615f42ba81b905fe186428a89a71357351c6a58d3f1a9a32c469d8d490dde1a2427f8c34934f15d42be81b905fe145406a859904be160c2688587134e101c0f88435014e02a408249a98bd235b24d3c5750afa06e417f851501aa166412f8193034a07b44d388650fb2101c21083b9077a20ec1ec8ae118e22c1c5868ace934f15d42be81b90a2a160c26881a5103620ec4d38d7f1ad62c1c5fb8bc6934f064c0d2817b134e2b9457049a79076160c2ba84d10b0e0fec5a78b08830b05f40c249a5872e0fd24cdc0d50d75254e30e82ff12a5266617f89978c3e254e15c82688d070a4c253868290471c5c38987d90efa0ef453a904e8fbf34140be8cf307021c5438985830aea134467b8af3077a1f6443287a10fe611ac23384fb0fbe095c17686b90da234223efc47d0e2e1c54135864d1a021a243188c2a8f0b03541cc90868e9f0e045ce46c18e2a1c4c18189bf0da11a2e2578c0e8cb703542f2460997822db45e145e58b320e662cf859d0731138606a86bb19da05f467b8ca919f21c5c38a85870b0615f42ba836f06ce0c14684851505de13fc2028acd17822f0c2dc8b6d174e34041f980dd0726184c324418584e60612223d1450e2e1c4c14c865d0cb632ac5348bc9022e2b12211cd6b14e2344a1e2c8090e9d0e6606a87190e2e161c2c1837906ea07841cac3f50bc90b461bc837503c2083a14dc5870b060e641f942958c3e084615c867c841f035438c87170b0e160c2f285df0b3a0fd20dec2950f1906e638a871317f9064e1c083831a7503762c38583072a0fca06ac0d506ea16cc06e8379041d035606a80dd036e06ec2d6837906ea07c406dcb73001d035606a80890aea161c21a80db0db20d9c0c980d501120de411189cd03e9064e06e859706f20dd40de85ad037606e40078265032607aa0dec0dd06f20dd40de820f8b5607a20dec5750b0e0354044843506ce0de4111837b06de2e840f881f505fe44bc10781bd08061b0488c829b042216a483d84251a950a6e06a808906ce0de41118c6502f603740e481ad0f0a1eec41187190e2a1c4c32a85b50b6e173c14d8093138e22344e289c11afe1abc2c8429b8e2e0a6c38c87150e261c244cb8a8114f629fc5398a19089608e42a589c109c22954304873710210a6e53e8093138506f610780d501120d9c1bc82230aea161c21a80dd03921c64389891d16962d1448d81bd042216a483d8d050bd6427a108c379088e03720dec20f17420354044836706f2088c32a81bd0b6e16d2107c37b01aa02241b38379044607d417f912f03e215d42c3843501ba164c38c87170e2a1c4c1ba836f0536319404a80971746100c108820f1886351c3609119084626a44c489a51356269c18d82d120f6078c839818d1af218b44cc42d18caa19642da899b0b6e096c86b82d113310a6e06a837901ba0dd414d83c50b5207a21e2cd05042635f214dc37b01aa02241b38379044607d417f912f03e215d42c3843501b61c5c389836f078a100c36091190536096c34589dd0cae1f7c4a949dd956a02444f2468b956602444f143c581aa02241b38379044607c406d80dd0b2e0dd423d829b01f6003c0c781e085370354044836706f2088c0f880dd0b2e0dd48998264837f1c5c38981bf20ea06a20dfc6570cba2e0a0dec5750b0e035404484350e2e2d1c384829b0d161ca40de8b4304b603dc5958697140906f638a871316962d2459a87290d6634245f28d4c81bb036c06a80890b0e15d406e85ad0b6610d44ee83c51a7e27846898a8d037a06fc36c800f002205f406a808906f644bc65c805719322aa62538104951b03742d685b30aea161c06a8089086a27741e285b11ad227845468d650e2607c40fa8be3139a0c0c6b586ef160a00c40078ac9008e27921e2c0dd0b6615d42c380d5011210d42d883c51a9635f42128a8d07350f1606e8aa9037e06f44ee85b30aea161c06a8089086a036c38b837b06de0d9c557878d07362b6432c840315fe1b64182912f03e6003c3608aeb078a2b2c6a386ef1a992b2e2129050955f2a3406e4aa981ba2a3455449dd81ba16cc2ba858701aa022421a85b10b5a2a344ee8d691a9635f4212839a93bb2e8406e85b30aea161c06a8089086a16b45578d3f1aca27846b585e90dde2b2c10681bd0bfe06a441a90c313b92b2e06a808906f607d417f912f00620ad45c74aaf81ba036c54685b30aea161c06a8089086a165c1bd86d9225e2aa40de81bf04ca27ac07e4aa986f6035404480db01ba16cc2ba8587086a) (ReplayFast.packedGroup 6 0x207c06e85990c2a34043448591184e17ac61640dd81ba16442fb8bf28fff1adc68440db8aea161c21a84210fbe087c06a81f1005a070c1bc837501b51ade10f81f506de0d9c35b83048fbf1b040778cf90fbe33b2360c1b101de03540dc8d09134e03bc0d881b91a1235fc2c385750d8210d43c6cca3084a1e321cdc1bf0e321c5c1cd87ff03662cc459e865720cd1e362c1857509a21c6438b8d871ad62c1c0df8c051662300c2dd81b315f9144606a837906ea087c01681f1038606440f541bf837e1c5c3898aec8363161c2ba837906de0d9c35681b10f1a26ac394830503ea07cc10f8435080e100c4e187db006214424e1c0d50b0e160c1bc836f08362bac10585a50b320fec23787b693571e340d880d5134f0de41ba86250b3200c415a800f038a24fe0cb81ea907700c45d447ff8e2e1c4c05f8c130b722f623c6c0ef19f91ca62c385750db21adc21a46c181aa1ad615a81bc80df0dec2c38379043e00b405781ef001e01bc06641b19ada06c41c085870aea1ad43608c7100621ca40fa81f3043e10d4201800f00222dfc03c87ff0dde12bc3c68c8b036610940df4729836235b435a86c1006231c42c1857509a21ab41c0858706de0d9c18286b7086a003c2038403002228b45bf812f020a007c39487ff9a3a327c636817d084a014c35ec00b0d7a1d3a394c7130dde12bc3c68c8b036610944ee87288d8306c46b686b50b0615d426883810b0e1b045dd81f509f6087c21a87ff103b1c4c604842519251b062c1857509a21ab41c0858706de0d9c17683050d6e10d420384fb0d821ffe3778d5d193e1f2e2128b948d8317a41c08713181210945a08c8a8d6f087c5f046b581de3414345c6ef10790a6e10f8c1a8363160c2ba84d11ada06c414d8031056a040c4f582648a23082c211c079001d0a6e6b681b10d5a035414d81f300620ad40e28a5d04c10a6e06a85870afa15d417f825f0a2a101c21a81bd843e00b40e341b18b0615d426880ef06f20dd467c8d0515e61bbc0d88b0b0d12078c8a08d0083631ab438b87150e2615f42ba8c2b185a1acc3588bb918420bfc28a40ef8e2a1c4c211859501de06c45bc8d4c836306c407789c71aed06c61c080ef084616540d2817b06ea0d9c35a82c10d1614446c38d7f170e06a40de84a70362219440d85910bee17e45f241bd81de108c2888d6b0b2a06941bc837508f611dc287829b228a06f40f9819103c51a2e34580a58d820292345c6b50b0615d426881a506ce0dd416080ef0d6e434c3ff868a8efb0c0c0fa46b7960e2ecc69146b581de06e46bb43a58b22208484088090d7230fa077cd430846165406a87170e2603bc33e867b0526129c6b6838102f60e920d8c38102f606c2077c0ef034a1adc0fa820d0efa1ad44e18d651ad21bbc60c46b58d5a17a435a850f211d1df64d5868a8d6f03bc8a287ff0a1e1f2a077c4230b2a035438b8713042203ba0d8c7d90efa0ef45d181b0874b17a41d2893f07790e962f4838102f624ea077c381084605ec07782ed0d6e450c0fa85910526083440d9053209d03be07787cb09f60e040bd83a51aca35a4392c5e90dde1c921d2c3a5094e0e040bd89a90b22206c1dcc8650fb242c21d2c1a5084620ec07785950e3211dc14d878d103a269c37783a5076617c40e78af4874b11f41c085870aea0e6c21a802b001e00441d283b91a65269e3c687171afa195c4d383b3039e2bda4d3c47d0702161c2ba839b086a00ac0078011074a34c41dcc3db22ba0ee23e5c381084616540d285870aea101c202847908f6108421a840901ba11f41cf84a710760ef401587d7001e218c00887cb072234ac6998d310dde1e32077c1a50b0615d41bc836709a203bc17f89c481df160c2ba84d107021ab421181a50b0e15f428a8407080a108421a840901ba03bc4d38ae1005620ec007878d00220e8c3778b9f1a661d3c8ad838c934f0e041de8bdd0fc242f44d340ef81de35a24d3c1a502f60de41ba8cd9103a06b40f1820d032207c249fcba322751ffe8a289ab0ffd208e14982648d7700ac341c011001d108e211868301aa166430d8d768d07350c21180d50b32186c0d286bb032615f42ba837906ce1a0c0fa82231046101c28a815716e9208e0fa820d02f610844f046838846035449f86bb032605ec38b871305da45146b685e913c6101c27d812f16ea208c2128c8b190242043418b76904705ec38b87130b22206c43287d910460ef410984a7134d278e21180d5127e1aec8a28193084205ec2c38575086a00ac0ab800f140e02ac10689e1904626a461b49cd81fa19c407f49c7814a0c0c4e0c7150e2629924d3cb53190124fe211829581aa1c5c38982948847269c21181a501aa161c2ba837506ce166431282c10db2143c21a802b02ae003c6148132884727048a281a5014a24fc1b383750582269c06a87190e2e166430b81f5041a108c84789c30bd2347c6c38d8305321a240d485eb1735270e1c081cf156127064d380d513cd26ae0d2836706ea0b042c1857509a20de44e049a78b0615d426881a506f20dd41b389a713560b0434589c103e91a2e0d2836706ea0b042c1857509a2064c0bd857d06de029428a893f03ea083421181f30d16347c6658d8718762c1c61e84050532047c88c8a448d1715d42be80a50a2a06941b3837505821c6438b86b51776))))) (q (q (q (ReplayFast.packedGroup 6 0x84866471d8e2a43ba383c02521d903360bb80cc818f05dc06340c582ee0312065c177019503260bb80c8829705cc0a5460f8e32183a306c7190c191bae38a86ea8d571c5c35547058e261c1a354c7170d511a9e38b86a68d4b1c5c35246a38e2e1a8a0b2c17102c91c0e38987048e031c4c38146ff8e261c02374c7130dfd1b9e38a86e88dcb1c5437346c18e2a1b921fcc17707f11ade19591188cb721743c3460986ba15b440b87c68bcb050409b44e18f7a0d721dcc35d0f921f1a1cac15701590dee01783d6832705ec85240db8b224154417406f80de036c0c984c90fd5064e0c980db041f188456a419380de064c06d85750b0e083c21a840306f207641b7837b06ce1b6418281f30416106c03c81f5072a203c007439580de035438c87170b0e160c1ca43998bd230ca1bdc06f01aa036c31285990b3a15f42c38575041e10d4201841f03260b4600f915e841f0ee40c9c0db0b0e15d41bc836f06ce064c107843504461b6457d420f8326036c037836f06ce0dec36c830503e600ac107800f031e0b421bdc36706ea064c16080db00de03541bc836f06f6143c18281f503e6029c054800f020a007c23885990b3e082a1bdc06f01aa1c6438b839884b308340fa41a9870206a20dfc8790f29064e06d806f01aa18942f240db80de035438b871301b6064c30d867d057e196a0c9cd4301b606e403781bf03b2273c0c985870aea09642708435080e13ec1bd8425019e322c60e8c9e86f7036c2ba858709c210d420384fb00de06fc12c81b903b2273c2c184d106f618246aa87a90526035438c87170e2a1c4c8578b3105da06cc36785950bbd182668e8b991a210dee270857506ce0dec06d8587086a101c2898165037e160c268871c89c3036c0dc806f037e07644e785830aea134406a857d043e00b40de8a03038607c414982ed09c213ec36585990b3a166c2e98d73094a355425790af1a36342c24183dd17b513860ec87150e260de41b786cd080a16545b284478836082a12cc0db037201bc0df81d9139e064c2c385751a3235645708ce304b210d464b840709f6144c2358cc10fee015c4198727002a002a12cc0d5037a280c14982ed215e096427d87a1080e219421090ac876b416c3b941bf81b606fc0528cf2837f036c0dc836706ea0b042c1857509a2161c1da8435080e26fc67f8d0518fa10940df43b581b606e41b383750582160c2ba84d121a60ed206dc0db1a850ee606a8446835305ec51d40db80de035438c87170e26161c2ba81a909c2036c21a8403057e00c433e800f0b2a0ee42ee45f7841607c206dc0d501b513860d4829500de277c2c3857d0aea0de41ba836709c210d41118403080e07d40f88515025a083c87b806f041e035438c87170b060de41ba865b0b2a17740f091272135138603780d50e321c5c1bc83750056196c2ca90c70bbd06a62c38575035210d4270840300de035438c87170b0e15f4018800f077217742ce801f083d13862ba81a90b06134403784e11722348c5d9842515e6084c3c244e183520d9c1bc82230aea161c21a857d184906a606a81a9088f06f415a86b68353160c2ba84d10e320dd41b384e117220b042238d091a3e361c583829903522c4c5c6444786ce0dd427082c10b0615d4268806f0afa0dbc0158cdb0a2a0c1420281f503e62eec88c8af3080e05ec1068b03177600ac66d80d50e2e1c5421080a9088e421c6ae8d1d198e16542cd84ff05de182460644e18b0615d4268806f01aa1c6438b857d09c20bfc66844e18a2a0e66202802b001e0ee41cc85dc8773161c2c189a4874b0bb40fb81f2873705f48608258819f17dc2f680be80df350c067899b00dd03be17f81f4819f01bc07780d50e2e1c543898295019e186c4e086cd0cfa19ec17684fb0526129c15f8ced19ee03760be90ae819f01bc14a80cf1ada037425385750b0e10d41c083a51ac2328c212839a874b15d42c38435070217a420384fb074a05f42c8881b1042219440487d90ff20ef4212846b19150e961c08d110f96320206ec0dd00de1c5c3898a4881bb15d42c380cf086a01bc14a838101de0de41b38cff1a1233b467b822318fa17a421281f505da0374253839ba0f22e5206ec17d0e2e1c4c5a940cf80de035406d806f052a0e040778cff09c234246768cf70bd2055c0be802b001e037425381b1139a033c2c88133104213ec63441b182fa035438b87130cfa0a4c1d240dd82fa1c5c389867f19a20a4c50a40db857e06f2037c7150e2601bc06d862115a1036e03786c1036203bc2c385830aea0de41ba836f06ce361c6bf8d6b1a12347c394817d19960c140fa81f3043e10d465184070806109402b89c307e634dc3ed839b19d2129c00e8c9880df036c20384fb00de0ee406e8d691aa2323c288c4251731037636080db0806101c27d806f036214443c683b90b0615d4268838101aa1c6438b87df084a32046458c9f02fa12bc235881d0fee17c44198c27103e27b406e90f88fbf036c20384fb0a220ee42ba858309a235cc201839b16fe457a1dcc3811aca3564570846b07721fca3c6c78d1afd14460d880ef0fbe3422037c0db080e1b040d880ef01aa1ffc3ef806f0a221b2c2cc47df81b6101c27d84030b0615d426886c1070203bc06a87190e2e1c4c67f8cf91a0a33b45798cf70fbe05f423587f71066) (ReplayFast.packedGroup 6 0x2c445908125045e0c6403487f7222a07f2108cd551ae635dc14a8cbd137e33f401884fb070603542ba8367211a305c23584a70f520f5c108842f0cba05945e28ba91a2d0a560be81b91a2d084616a80bf09f60e0c62080d50e124164846875f182e11ac5b384a7095612b428f83d707fe10bc0398c930886015c3e1812522ae1fda0d8c0d71aaa0e0c2ca87130afa15d435689a9036232f428a84ff00de101c20984211ae61bbc4b7872517960bb441681f5041a17fa0d8c9a901ae35541c185950422345c14a8375036235ca1bac17d13520e0c38b87150dde2f2c5fd908d05aa21343d38c170cbe11ac233862b0d7211f46b78a6504ad0a5668b817d135235541c1859501aa1c5c389837906ea129c33d8d730f521bbc0198bcb107a0f541eb800f105a10842ff820d0386174c49f42119352035c6aa838301aa0844253829500660f5c2178c93173a0a4c15a8cfd02f624f46084b9d8b2a316a108c595173a035438b871304212e764d480d71aaa0e0c2ca8d730dde0bfc1348293056a199467e885102f64232573c5950e2a1c4c5734b9785fe04e2407c6ef101d2e5628784049723107c0a0813281af035406b878700dd2d0620d840281af035c263806e8bef125c23b40d78b2a11ec5c8800f07fe143c23b857506f20dbc06b8025003e2d042fb4b91806601ba1dbc4a7076d0a5614a87a89423195c5084b8f806a0f525c6c0d50b312e1e253846a970b00741c84b83804e41a25bfc1cd03592b1600e8ac496fb129c1498b7988422f925a6cb4d04ad2dde85f81ac96eb42f44154b73852609ac1324af783922bda5b7c1f7030d2d560bc801d16a92db61eb84a713c7278c2034b698d12197a5b2c3d708e2101a5b0d0c317e92d7e1bc8367005e00d41114b5d842606b25adc0570e592d568a4838e96a7455c3e14b518296038a437c05310dd21060298840969f133c33f4b4da1562d9a5a5c7731693414c0d746e18fb6171a36fc7430fc11a461c6860ba2b62fd20b5c23908960c6c293816b10e6210c36f86e10c0e182c34886f306b92d1e16f86a8968b052c19380e8968707d45a0c40301522cba59fd06902c92cf631190e6966b00a41d54b318482183a597c35502c9170e34485c2965b0f642f04b2b804a067a592c23f0199198e3438662964712bc1de4b178dba455c8914b1385260712587c5db0c9d2c3614c81ae9617129c584c47d08ed2c1e2b0816496070c9411d837c95971b54367852d15952c0662b8c5506f92bfe65a8cb306f92bf61ef85c695f70a648244247848e183a57bc26b034129d614c81af039229d2579c8510f0129d653a81a095db03f427684d095cb0f7472a4ae1895e0eea56ec47d15b313ec5b34ad588b21eda569c46707b2129c1ea4ad1858203f2567c36303d51f2636986cf06a61f22566c6d50d9a0c8c3754acb86521baa564c2df0d4d2b161c6914f030d2b0625383ba956b073c0d74491892211e2559c6d30dd60d7c3824aafa1122172546c62108f5030e061807c94ff16b453f4a81951e0e3253fc1db14fb0aa40e24a7b806a458a53ac26b209129c622b860e94d311443074a6584d6193252ed0c30775296683f8c0094ab009c8854a498c2a166c2cc4a4588fa2d9a51dc03513c928661f283d2942b16ac1f483d2940f009c1d4485d839621724f2c5ab13c927b600a872c93d71dbc1ae49e7804e0eaa3f5c7eb0ad927961f483d4927724ec1dd49e389f611aa4f0c59d0b3127761399048939f0f6423e83ac939b198c2df81ae938f0f6c1dd49c58d1218ca40bc8170b21270e1dd89c18f46119a4d5c0170e59269e3d29048934b055c53348158b4a20524cdc4590195264e27c80e890f30a340d1486f816e01b2432c3dd0775218e0e8885d802a061a427c22d0f81212619686ea908f119c8559048908302dc00987230e8e01b2419c273105f4124413d08b0315209630a87649043204c43d481f8b4a0eba40ec1410109206e2d28b24902f2d6423348158052068a408c61521951bb6332846b0dda13ec36a473187061cc2407c383168115360b6854c901b05ac86d480982fa2db23ffcbdf017d1a5e38786968ff305b452c47f78e1a2b023f7c2e121e51eee38b910287130dfc1c4439186fe0e4234ac70f0d2904f60b5813c8def1c2c37b438b86fe0e2a1c7c37f071d0e361bf838c8d271c3c349418782f2061a1dbc381076d0eee1c083ba830705e40c1418b82f2062a0c4c1790311182e388860a821305b408446dd8e1a1b72370c70d0dc11b6e38686da8dbf1c3436f46078e22181a3b7c8150edd002e3dd800a8f4f1eec3d347438f761d0a3b1c8090ec51d2640487488e8320243a047eb90821fba3f4c8410fd11e6e420879a8f2321043c847e390ba1f8a3d8c85d0f611f9e43787e68f7321bc3dc47df906621223b0c8330ec11d1e42787468fb72194413473f90ca1cfa3ecc863108d1f1643188248b2320842c8456d902215b23e1c80d0ad90d763e2835c8e5f1f0c1ae400b8e5e002a38fc71f0015119e1c1846688d70e0c235415382d2054a3e5c17d2105095e0be8256835f05ec0d741ab82f606aa0d6c17b03590ef61c083bc82ab05a40aa47c98e262d7a3e3c717221d1ef638a8b228f6f05dc5b447958046264a3c6c0290f6d03060b780c08f0f00cc89c441381aa104a3c2c4ef224d1ca617091328e4f)) (q (ReplayFast.packedGroup 6 0x133458b4b3b85ce03f259cc689137e171a594c5530ab211ea593c5ad14912c862868a8c963307d418f81f082870bd40a18130962f101c01a840313522c4627481b896070bdc0f94aeb88320f9c0524a378b6600d451b4aad83e20d1c16d8896946f070c16d81f5068e227e44f81f4918308740f7489f83e2225e121831f00e522560be81791e25224616d80729113075c38385930385220688081c090ff07fc0f8440d805a2222205c17102ea1032034c17102ea05e40bd8069081628dc6668a0f001a10323d6c17102e60bfc098474782ee05c4444406980d2102e09e909702fa05ec0188cea80d301a4013800f02f205ec0188ccc80d305e40348cdd02ee05cc0be813d0e4e313a034c17d00d2345409ec02502e605d4872406d94b60e42034c74700d205e466981f708fa01b44608a370aee05dc0b881730afe05d40bc817d112e220c440887f0816101449a888f06260b3c13a87ad0eba1da43fc813d113e044c08b846d11221f3e18085148e8f05e4669817b199a16140bb8589005a00d463b8cd507ea0f7405b889480db05e4669817b199a001c001840907221f3c3a3806d118200b405b8c76918305e40bd8ccd02ee05c405b8c771113087c055406980b2222403445878b5e161a444c57f0b12107a034c17702e601a4484888900ca2302034c177155a01a4573c063112d2ab60bb8173118a019c4404aab88fa299600f80e494b727a45b34a3782fa05e46674a2d804e0392507c17302ea03924e2c62508ed26fe8618828935316cc1e9493f88b6183249ec4e710ef15640524859801a004482d873f20a60eec02881af094e041c14981029097091460f483d819a08fc0f8480989d61aa22b5c5670ad215ac3598339162d1fbe264861d08ed1eee17487ba8fb3446c0fe47a98466181a33bc55b06a619dc380477183ea07c418f824504151c5619686e68e271c4c0328069136d1c4e51b8067131d1b2e12680cc8d17073c2e38b75035d197e27484f70205172630886e70b922924375458b803e038a2c3c033099e0f5a2bec4f90d5515d6286840486fb07c41a481f2841f14ac298847883b3021403f8245019501be0378b02837301bc58c418580de2ab206ac06f224902fe03787ee814b01bc2c5407386fa01be039820f1aaa01cc06a80bf0b32186c6b9807301aa02fc2cc86151ade06e468b858705da029423e848300de07d45af80bf1a5e15f459940a58e2a01cc389858705da1b4427d806f03ea2d7c0f981f701aa02945b387f10ff642243ec87a719fa15d482489c50526358c0e281d90392061466f458780e6035405f859900de197c3658405006615f62c3857d001e007c5d5465f8e2a01cc38986d109f601bc0fa8b5f01aa197c1eb84a708d61fec3d3857504ad197e38a80730e261b441ff806f09f607d45af81f3017e15d45a6847d090634bc57583ae8aeb1dc400741b9837201ca255c4fb17cd0de620483678842100a039c65f06f20d9c039806f0d16088c0f8857d095618942ba80ef0a2a10143d487208d17197c255862500de15f42ba842f005e101c2018515001e0bfc3d481f2895701cc6bb806f1352197c6b68d1719fa05f4345861d1aaa0e0c2558bcb0b22414c5ac8c111012324a345c68b1ae5202603780d5085e00bc5b644ab852612aa1b7c2ed03e901ce0378035001e01cc1b7806f006a03540f881c306f2063c50747ff88822afa31ac11914a501ce0378035001e087c649806f1ada00d432f8d7700e61bbc6b98bd10c26187468b8d6f1aaa1dc43ff81f315d61ea46978405090613ec31a86b316991ffe68b8d6f0ee235541c1817d05da095c3d2801122c631843fac0530e591dc6139802519bd01ce10f8a2d041a1fd40f6801f004e318438985870afa15d4697841f06fe101403987710a2a04b407847f580de00d40f9916320f91ea657585870afa01e420f477180de35b401a8d771352197c06a861d0c4a2d946b98d17084205f406d475f96722cec3588b368c6b18d45b38b5910951c6600e838f0e2f453c0c447098392068236dc54f068a21da315c62b07211b3e52d8aab022e2eb235cc30303e5197e05f8b8c8cb307242e3462b82f245222fcc1cf0359160e5ac8b668a471f4c1c744ad899e0b02255c7170e262d3a220cbc3022e298a209c74b0139065e0cb800e881b0ad407e437582f200743b8818885ab00741c640db81b60e6214ac483071d095601a81c4845f41fc82440bf817e35b2108c20d03e106c600f814101d5035e8448862819f00c40e140bf8b2a035438b87150e2606c46bb86cd137e33f459480d71aaa06c46bb8ae7197a1c4c38a85950d9a26fc67e80310d9e0bb427d8c410e2e1c242c1857d1ae6084406781b91a2e08bc05f82d5052a0ffc03984430a46095425584ad10261f0c43987e70db610343148809164d095616a8d5508d61fcc426865f101209546b7429585aa0bb406b8d550e2e1c4c609880910b235ba117cd770372345c03780cf05da13ec06a87190e2e17ac2fc822f07ae302c253865901b908be6bb81b91a2e01bc4df8cfd05da13ec06a87190e2e1c541ff842f1926015c117846b01ba1fd414986590ebe1ffc0e38bf9187204941df81ed0a461fdc5f68b2110e2110403487e9082108be6bb81b91a2e0bb438c87170e2a197432b8c0117362d5c5fc8c390f4a06cc0f685230ec6) (q (ReplayFast.packedGroup 6 0x16e0bb817300be275402d8a5696cb0f7c6a74a31a0c62fd241bca5902ee05c402b8055188a31042068055189a314c62c858506e605c40b9858906ee07a41fd81cf07be28c408a8a6c815729641b9817702e20db41bb836516ca015c02a8c45160210342868c6f18c63134635802b02ee05c40ba80ab015a08342108399106e42f4621904e96cb29640bb817102ea27d40298a89188210345b2850f195e329c0158a6701fa02b41068b7d01fd2d966598d390f5a0dcc1b282c116c931060bb8171187f00bc21780ac96cb16142bb817102ea0ec42688100951332242878c72939705cc0ba89ca94b3354c52c8a8900ae3242544c50f197529ce2878cae94b305dc0b889c9141b0ffc49a49fda17e061a4fac37306da0ddc1b28b010a1e311a4ecc9d10a1e0f7469c49d187ba32ba4e5c26b01c5209e0008826939305dc0b989b6904f209c12b49b7803e01fa49ac02b015921b60b8817510d9018600f80608f8304243b6c7590f811d9e18d86dc83571864132408b812231da030c17702e201844cf81ab18822a244fa804314da06cc539800d01563114046802718a200441b9836d06ee0d940128c4b06fe01a40b981750ed901864fa802718a201840d58c610ece010c1b2837706e60db40128c4b06fe0044034817302ea022c3b6c9ed00161ddc3ea8c3e8ecf0184620802513ea00340088177139627444db89c9126a276429084df0ece096c627476786ca0ddc1b9836d1896412c3d0879f0e7e4224027818b05a60c5c3b687670eb204224dbc1ab004e3144012800d002205cc0ba826b01ce11f44db8b65071d26de1b2837706e60db462581770392074462c85ad038606040f689b693eb05d40b989f502e227f46308c4118ae313c50684fb001a03fc25380dd18aa131c62983bb14b21f72630c17102e60bb408b8131188d315e0d5800d08153106006817102ea310a045c08b188a00343a34a3f88fa039a0d5c02718a20034008837302ee05c41b6837706ca05d4626898f004a312c0e589af14da28fc62081ab18870a4c07e4c4182e605d43c1877b0fa6422461fc38f031211f413580e6947f00340bb8171147d28360ba817113fa05cc0998a0d0232311a51fc20d012202ac622498f86e60ddc61f406186e605dc0b9837702ea263c4fa80431462018451f81b3187f00940f04a3f82ea05c400680fc80c305cc0b88a1f02ee263c00680ab147e0244622405f82ee05cc02f8061131d30f616e81c48193114c0644c3b85c20b640e24c2387c21a241c78c230b8d30de142852490f3080c43c4c3589fe11aa619c42507b62fd2618c23908962c52617c09106820552616c2db047a06cc0f44c2b85ae1a4a614c625185609a4261c34b02ca130c6144c2b8c4a0d4407c81651853155c23d4c2789fe2d9a5f8c41b17e1309627784e707a927a623389e9071d308e3e98828984310bc2014c1f847601ca60ec5b121f5306627586a2975b1cf402742bb80620aec0e34a7d88ba032a44ac5530869065e0a08130831f2eb40188bad112a063c0348c070e0e2eb444a818f032e01a4603859314f9305610281f298271c1c0394b8d87fa0f520cbcbad171a087410c889500d2075c0d9819700e5303e01881c4981b0d642b18164971b063c0fa491b88fa03a246bc52d0dcd222622980cc831f2eb444a8069031e086410e81ed111201cc0cb831d03662e92445c455221a107a0ddc0210375222644a8bad03ae2e340ddc28b0335063e5d68031112a2eb444481f1175a2254034820303fe01cc1a3818f006207020c7c895175a063c60681bb001d220e44588df11ae220a445c91b1116025c44c491b8122235c48d4c0d975a01a444a820303fe01cc1a38c0b8062071a604c14b01cd301e0f981f5040607fc602c21d00e52c6e1028b1a98071144306469180061a425fec7d317652fe62cf8bf78b5243ea58dc1f103e60df458d43238a6e0c8a064c23f014603224bbc3db0719256635986bf12d924964bb8bf7124a17ec4ac4bf78be617c448d4bf38f9a416c5f7c3dd17e92fb62b7841e97d71554364870097cb0d5c1a681f492ef25844bb85f512552f8e4b088f1012622c25f0c34f22012f7e1ab8b4e97bb1b445edc6d50c2a1baa5dcc0290b4a2ee2191c71506461b9a5ecc55f06a61c0240fc81f08052f562a880a509d2139c3c64bd3830a15643c684e70149207e01485a5103e101459a84ef0aa614a422780a497a3100c20383d307ae2c462a88b109777157459748d7812a024c46b4b1b8042081458d8baf1776068a5a9cb530db92ef60068bb983e607c40cf81a317720c745de4bbb863a2eea5e4c303026d2f1e0f981f1177b0d245ddc23d00e52ee60d182e1033d2ece1f0838c975f08140108b1b05c2068a5d6c17d02f63d825d5c02b015d065e44a8203032e2e3443c49a9806a26a25d4c73f009d2e8e05b804e96cb2d940274197912a2e8c5d48593032e0712467cfad07ba3e7a456c913119e018c4564ba9912a080c2cf836906d607cc18e81e9174b00940cd4ba3912a167c1b4836b001a080c58c81f3063a066c0da81e8974314c40524b9f899e040a5cec03507ad2e6e10181f29337266c03e4323864607ca5c6c0251129266e4cd808496eb19f434284eb0d552db62af870296cb1d0c3ea4b5f87ba0e325abc2e90ba207aa5a7c55f0e092c5e01a85b307ae) (ReplayFast.packedGroup 6 0x5cc0bb89910472139416b870f0c5215dc0b38365077221844f98c2a93ff05cc3af8a630afe0db44fdcbdb0dcd27de30a86d4928b15fc1b686e70dd6185436a88458aee0d944ef87048ebf05c40b98a25066e05dc4c886af0b120c3c3af8a61108a25142db89f7046208e451c824714bd27de36b86d109ca0b5c386857702ce0d941dc88610d2a27ce32a8704928b0b5c386817302ee26440b3858906ee184452f823906ba1d744a249eb8c361b4a4a2c4e505ae0422422c43f1ae91d7e36b843f0ebe210e3688d749043010c519475f8dae16142bb837306ca1d7c38086a70c2a1b4a3afc17102ea19ac33481008df305dc0b8899d04722a6a35fc17102e62a7408c8a508c6b05c40b986348d6705c40b9817513e604644fd443f8d5a15dc1b28703087d1ac608b8527157d1abe0b8817302ea27fc08b89f6887f15fc1b686ad0dce05dc0b881730b120ddc0ba86470d661ac44e98a090d7e10fc11c8235177e2ba430885d9008a2e9a21fc173149a15fc1b686ad0dce2f0c293831b02e22a642a7834502ea28240bb89d30e16059c2c483770ebe0d741dc887d0df219544108bbf0c2210fc5e085d5174e11242718608887f05cc526857f06da1ab43738bc30a4e1abc0b88a990a9e05d4504817713a62514385806902ce195c2728bb71026112421f8ba714222ec41df8d409043059c1dc884502ea28240bb89d30b0a0dcc2258c310c1216dc27286a917811d7e0b88a990a9e0d140ba8a0902ee274c385858506e6059c16982c905ae0b3c5748b7117822d8c2eb8bbf08961d7c3548c690caa19b45da86f9176e1354410475f8b6e176c58a8ba71086138c40945d78b120ddc2eb86108d7f15fc1b686ad0dce05c40b986470d661ac42c483770c1e2efc2f986bf0ebd1ffe3b581548d7f15fc1b686ad0dce1acc358858906ee183c5df85f10be61bbc2bf836d0d5a1b9c35986b1176205dc4e9858906ee183c5df823902e22a640b98a4d17860c6c2a7834502ea2824385857702ce1afc21a8089043e1ffc5b88d7119f6424c15c8d148fff0b244f581548d7f05c41bb836502ea10bc1118d71099e0afc08046b382e205cc35f86b30ffd1ac60b881730d6218d631a8a9e991f106c0118b41080a03541d54c8b98c61f845fa4c87984a0292255c7cd0fa2416c60b8bf509562d9a640c357044616c43824c7f8476082a63ec2f303e531d61c1837f1fb12e366308b8c92770e041ed893a98e304ac636c52f029531a6172863f0d55033612280cc98cb13cc252449f80ae002a24cc499093e0292631c17b001531861ea844f07ad317e2028c59889a101a62bc7db0ee53156228861096bf005c5af489185fe0094142826104ce165407781f3034208ec1a782031121314617f81f2989f14ac3c6845517a9312e110821b00e52e4e13382d904d12df620d84008ffb15c42b987fc958b062c4eac3a504ad27261f383ac927b1134310820f0c422a3449e8478936f122c25c84748c570dfc31548378b5227823d1c35f05fa2f945ee45e1870642da055c5ab07d216742f0405b80b605dc0b8817302ea13ec05583ff1392275423e89b70f46014c41b8ac514ca1eb463f80e304d604c41768b4c906f02ac27d805b02e605dc1ff89b7001a2b1441b47a388fa10843d1817102ea129c257810118d60a4c15f82b9189a313c5b387f30ff6414c4fac7a7155520de0b8817302ea29943d68131106e0bb44fa49d593aa2b164e480ab0842016c0b8817509f641a40068ac493ab02ac1ff817702e626dc4ea4b7b82e205d400680fe8f470ef43d18464958b295c85449d581562724210805b09f605c40ba89d50526040425390a893ab29940b9817102620bb43d6883702ea001c85784a701fe003407249c980b62b144e48b7b14ca1eb441b89d5006a05c40b9817509f604c41768b7d01ce11f45b387fb0f4e310c6004b7d94ca05cc0b8813105da1eb441b817504d6095c3d28b5914ae11aa5bdc17702e210324e4c0ab07fe2722562cac501560ffc61089c914ca1eb42564ac581560ffc4e48cf1015605dc0b8817313aa314c02a8caf0f5a343409882ed14ce05c40ba820d014e310c84944ad86e605c41b28175006603f425680fe94cb29940298057188d2996622805518e502ae0558a6519212aae8278c01151308341b74a6594ca05dc0b9879500a6317a532cd2d080615fc2c4841f081205cc0ba800114ca2aac1c84a658fa2305c02d84fb16ce11f40b9817514c929ce176825694b307445624a57894e03fa506c0fd020200cc26849f581fa03fc14984a701b9203e2f4880e8e631cc40d649e78522039a4ecc17102ea00c415f80fc93ab314c0298c84926b0a4c0804837989e014c63f40ab82ee05c449a405b82ee05c44ea805b1269017e2c4857f13c2107a02dc9d5188202ac41b85a914b20dcc1b6837706ca001c004842100b62c046298c630a1a187463789e10bd231441ee8b7a80b70ffc21089d5188220dc003800900aa017c4ec8cb31aae144c6af85e900b616745c989e680b7276402a89d5188216142c483f500b634924ecc05513aa310405588370b5216142c4850f0c3a27841fa8cad00b7276402d49d593aa01540298a8893ab2964622805713e920de41b8a5913ea014c5448c4100be05dc0b885850b120fec4ea8a0d00b527565b2850f07be32da02fca731a71)))) (q (q (ReplayFast.packedGroup 6 0x46c01b812102e605c408f81750aee0db42bf83650a7e150451186470e0a1c0c33786730b321b4c37586410c86039a09fc11b006e048408f817102e605dc4c4817513de04fc0228a1e827f05c40b98177131205d44f785c90086285a01bc17702e216241bb813f133a00dc225860f153500de08d86b302e204fc0bb899d006e011454880430b9229aa01bc17102ee04fc4ce811b0d6605cc50e80370d7e1394185851b02ce054432385411536204c1b6857f13f605c40b9864702d618d20a8c11b0d6600dc35f84e505ae0c2c0b88173027e287428d843f0aee059c1b6857f06ca0544409885f10e61c1432a82d30d25054608d80370d7e05c40b9813f143a146c359853f09fa2a5c27281710aee0db42bf83650e0a1c0c32a86730cde1b4c2cc86eb0c5219046159151152900de1858171027e046c0b9831302a200dc29f8541152e0d6c323430b82e204fc0b9836d0b1215fc1bb87110e161c3454d8647153e184442286ea82a305c409f8173143a046c359858506e6137c26d84e3152a2a5c548835b0c8e0c2c37c831b02a21aa43558c690cda18e45418a870c6a0c54167833f101905460b88177133a176c0a8431b82e205dc4ce8173143a16242bf805900ca1ccc549430b8b120ddc185431382e205dc4ce858906ee112c2248a9b15220c2e2ea8610806f046c0b88173027e287428d816710261f0c43990d9222e046c0b88173027e287408e851b0d6610fc1b6857f006e0b4e31486eb0fee18d20a8c04314d500de0b88177133a05cc50e88db00d20db42bf8767153e1bac31c863b152a2a0c1898045006d04fe09f857f06da27ec09f843f108504fe0b9811b023216241bb813f0c1e293a09fc11b023205cc09f8a3d02ee26342a186b30aee0db42bf83650e0a1c0c16986550c361afc272830b0a32294c37586291856215c3b58c2e827f04fc08d854302321acc2bb817306da15fc1bb83650e0a1c0c32a861b05a61afc272830b0a32294c375862902a230ac640885701121ffa185c11b0d66139416b817702e604644c6844b0e22150c0b3836d0afe204c42f86930c521bac36942d382e205d42e9835b020105460b9836d0afe146428b8a53149618dc375413f82ee05cc08d8119131a1acc0b8834506820cf43238a3d1486010c2e78a2e8237046c2c48377061605d408d8a09027e2f0427282d706ba05cc526817713a605c454c837302ce0db42bf837702a2110437386eb0c2a0c6c1698313062e2d8c58e864300862ba40c6872921ea07aa18dc175141205dc4e98171153205cc1a28341067a191c59b8b71108a010c6168ae885a708e43e041518472139416b831b05a605443e042d38a4e112c2a6413f86ba046c0ba8a0902e629340bb89d302e22a6421f858506e6059c1b6857f067204fc16982c9059e2ba45b88b630bae174c5df86470896153c1c586eb0d4e1eec2208655174e149c27186da871705d45048173149a05c454c81670c5218fc31d8bb50882148426f8b5286bb046c2c483770e220c2e3078bbe827f046c0ba8a0902ee274c09f804315d104fe08d835d067204fc21f830a86bb05c454c8173068a0cf432385d316e10ce60b9811b149a05c454c836d0afe0c4c18d8b630c8a1102185c175141205cc526817713a605c454c858502ce0d74891875d22ae01145d387bb06162ed426f8108861718a431c84410a4e1b7209fc17713a608d411c8ae90bae2efa08dc43f02ee05c40b381730d5e0c2c08b830d1346046c2b285690ace137c26d84e309ca2adc55c8aa7157a0ce41ad8647027e0e2c1dc8235047229bc2e48aba871716140b882d3059e29bc542863f0f7504fe2c2837302e221f443a86f70caa1a9c3148639027d0d6e2bb83650cd21c1219cc17102e60ccc19c8a8b0ba6191a08dc1710616045c0bb89a30d5e046c0218a6e823705c4185811702ee268c357843f02ce05cc1b6857f0716046c1ad82c905ae0b3c5458abd150a175c55d844b0ba6191c2ec86550cda2ae42a386f710f6204c35886458c761baa2ecc17102e6045c2e9864702ee268c225830d0b0a0dcc0b38ac30d522b243588abf0da216dc3148d850dba21c4439873710261bd461845d38aee0d94335870482370c2c08b817102e6046c19a8333067229e454586470b9f173c19bc57706ca0cda2e7c1b30aee0dcc1b6857f06ee0d9437386eb108a078c382867510210cde38289eb0e05046e185811702ee05c44d1858906ee046c11c860f157504fe36e8abe82370c2c08b8171066e2a1435781771346059c1c5830d06ba01143b483b9100221d4474811b00d20db42bf85cf0dd618a43228ab70a4200de09f8487006e2a022e7c30b022e10fc0b886b10fee2afa2e4c58906ee1764308438b82e21c443878abb0bae2af219bc1710616045c0bb89a30d5e0db42c4857f06ee011455383370e221c3455d85c9157d0cde1858171022e23a403486af02ee268c08d803700161f540228aa704d60c3421f858502ce05cc2c4857f06ba1da409f86cf066e2adc1c583931a6a0ff42e985cf0b32292431084a4866f05cc0ba8a3e861705cc1b6857f02ea1d7c53186eb061618ec31c80e6861715fc1b681730ebe298c37386eb0c2a05c4512833702ee2644357858906ee29844a2861114be27fc430830b061228e452086430b3220841b98377031a078c0db81f490c3) (ReplayFast.packedGroup 6 0x1a025a9c35716d92d3e606868493cf05d42bf836d02e60dcc2c284a513cd2cee7a485a320791bd60e481f70de92cde1028ac91829287650e9026958b00745624b359d1a166c7494b1d88120b5258ad0010b36402a589c72b16b92b160bc8ac49607144c2024aeb84e628ca55cc13b01cd1bde5ef85130ded036e2f480da94b72ae452d4ae98f0606ba56cc17b02f23bea562c37f217127ee56285090a0627ea569c0571cad2b260f882ed1acd2b1620389eb080921c64388390958710bc6208bd0957f1fec3ea8aba957b1f4c5ac8abb95a60e3a541c37f00ae2a0a55cc7d316b221c45c247eb8fd6109a55bc68106a62db2555c4bb07a92a1616f86aa944b0bf40fa47e9944a167c542456d8fd215b2526ca4d0b4216748174669890619a2553caab154d2ab67c4859b1f252aae2cf85a3205d2a9e7a5859b1e8125de1c08976953f36e42d28de4953b384402a8ef093eb42f44fa4a9b9f76166c7e24a998b42379254bca971bc616847054a978b3616746f44a95952a3f7c2ce901a952b166c2d08fd895273bb42cd8ef095233c4c2d28fa0951f014c70f49fd839a27f45bf4a8b80aa002a38ec5a30b2a144c35c8303080a080c38e4a898f061e945554a878b4636e2542ca250b4a3f92541c17d1712002c20487fb15b21012540c0550e5929fe848904881371d2c04d4a798a1a101a539c1e903351b963728bfa94b709cc52d4a6f8a26101a4bbd14912ed29ae0e58a6396960622305c3dd0c15298602b90b894bf10241b38bf494b71ddc3d28ac494b30f6c3f087d514a72fd41bc843e94a31a1c2e34a4f87022d6a3e1c4af05321f0c0d74a4d9fda166c7f24a4b839a1ddc3c18a43830e08445bf4a418a1210d23e1c7c30f0528fe0e382db038528f61c0849e94731f843fd87c0946f1d1c2c9821f037a17245568a0294671de43d38ac480db120c036460b8c162d7a517c21f067128ae0e181c705b607aa514cf11039e3bda513cf490bd23d3a512cf1f0b3a3d02439c48310e5288e1f08a5894430afc0e246f583e61bd40e24a1f860207ca50ec5e920411c7638e86d2943717a48044a17951e138a421c7d3108501b6203840309f610240364a11840207ca504c4c707a927fe0a080e493f71abc0528429080527ce2ca82f904d20d3c0fa49ef85e60c940f949ed880e100c2a8852b0a2927ae21686ae8e330f840e8871893c705cc0bb807c93a71d043bb49c18806154c28a49a3864a0c740f9499d876a2fd24c8d0ab08cd26361ee871893131f841dd4147803e051c103807c928b0f7432346af882e1aba49ec5950b2612d4612847691d3071c11e81ea8cd707443354877880e317c43b48db80620aa459d81c4910305d40b980e290fb08fc0654083863e020a117c189045e1dd243dc3570e0521d63bc87a710d921ce52d838e90e319bc5b3486f8eee1e94436c18903922c4c8244861856e099242fc7ff0949215e0c78845856a0992421c66f072120f611f8222904305e45fd8779039621741088ab0903b3a4440bc5e91d2d204e2818404901b00cc1f684bd07a9200611d82228fff14a42988404897312e43ddc48b08ed11963dd84648fef007c07447c3a1862d643e0c3bd0842278a3dec38f22b60eea3ddc7f120de2e123d5c7770f061dfe0e5885d035a08460fb82108ed300741ee838e8c5705e431547678a1a15d449e84068ebf14a4052475da1121e7c3e5473385fe099a38ac4cf0df300cc1ea46f786061b52320c01d06fe09cc32046f585da0a4c82546e5a17a2f1436eca89209d19060c581f703e60bb432046db94e607ca367c1f30d970df418246bf87ba072c38c46b387ba12ae255838e8d63081c58140dd85de13fc06e46af883a029233ac515006d19ce58884068c571784315866f89f61024202466b802e308a334c383102d191e1bf8a808c8b05f489f464182f2421231fc1690db50c26199830882d708c40b5463b82fa127a315c01d0c5518e61f28aea8c6b05e44f6408786fe021a2ecc38118c5175e009886e8bab087444045d3819a20f22e7ca3721d5172e10c887e8243112c090411b8b52046a2e4c02d0f5515f62d0802709460eb20f3c62508f507960f3837103c915ae00f881c8ad31894873456786ae1c1219cc03106710c2e1a6830a8acb13c4634454d806621b22a3c5b31739150e2d98b8e8a830bac2be453f88be1b2a299c34d17d514b629b87148a4f1894134451b8b4a2cd228cc03114fd145e29d87bc89fb2b8425789c089c7005c1f0838e83ab07140e381d703aa3012224c581083d110619685330dcd10fe1ed82d487170bcc625435d8a3a10421adcbe90efd0ce62d882bf038d0cde30f82b904c90c6e29686e4862b092c2e58c5486130c24162872e8627113c201430b8d920b4e2aa870282d7019c0fe4167a22e1d5a0a8c5b10b3104fe36986d10c362d3a090c2390c0d047e37786648237166c34c85de806f05c40b98135197605c40ba857706ca00dc08d87050ce619d4080411b887e0db42bf8bdd1ae900de21f836d0afe00dc37588430afe0db43758336806f05440b9811b006e04840bb8171023e262409f8a27089608e4388817513de10fc0b3862902d628ac28c830f0dba21cc40984df09b613945108a23145218fc1ad8a1b0c8e0b3c2b5416b86da15fc373861502d6190c2cc416b82e605d431b80e682a3)) (q (ReplayFast.packedGroup 6 0x5ec06088a303f2239c04882150f321ec40a982f305f201cc10b893705b60b7447f80431175085e16181ef82fa05ec14e4153924605ec06580c1114607e44738091042a1e5c3dc81bf02de019c0aa806902fa250c0a988cb03de145c4b6870d061e1384161821700e507be19581ee842f05f449180cb03f2239c0bd80c11146024410a87970f72250c0a988cb0f3606fc0b78155042e24dc4a1851712da1c34187830909c224bc16480d11175085e4a189230196030445181f911ce02440c78b9702aa05ec1a982af12de38847298117049a25620fcc9230196030445181f50196019c0c7806902fa05ec17f82f305f201cc0b282c3054a158449b8957053a02543d9879b0429032e0c78343066a0d044b7894311ce0bfc60640c18196248c0bd80c1042d032e03381550196248a0aad0dd031d03064918067031e437406080cb819625a422f860e819717cc2fa896f12ae2f945b640c1837e20e403380c10195054e08b830d05e1030621b845f0c0e25a2033c18f044a0dac0a98067114609140aa80c111ce343c68640c1831e342c487892302f205ec1a082170f2e030488d805903f2287c18c831712da093628b88ca82ab019c451824d12d2054c4918363031e17cc2fa896f12ae43745b640c1921e05e43cb911b0182232c18b81fa8183243c0bc814b0a7625b418c81fa80cf054c491836b044a063c0bd815511fe090c125890f1a1625a41a288e701220d0410a879d0ea6030402c806300ce232c4a686918a72052a0aac1c902a6248c112818f02f205ec2a786911c5a07fc4878d0b068a239c63d81548d23054c491818f0122239c07783448a9f00c415a81c082ab05540218d1711750d161b18d0f02c905560b7817b01220d0410a80430f3a06fc45d876f09c205541638549126e03dc4b2415386c6063c11d869102a625bc50f8702859b3c1c78486ef1e05054e1b18691047608fc11e88ff048225a43888d1102ca239c2a78345114605bc487822502f2010c45d8d1702a624bc16684e10e5e1dac3c88155016e07e20a9c90f044a228c02188bb1a2e344c2a7834502de063c0bc806303f21e2c88d876b2246054c1638117126e096c4a14d1786220c5c4978d1381a2232a688cc51031d1a460c786911a1e2e5a348c23f114608f447f823b0432063c6888d0f11ce458c00f80810d222b66142819a8d2310240bc817b1c5a024c0198ad9008e106c3488ef89a2315bc487836b031e05e40bd814b1196018c6d782851749343e2b084069a1b0d8c11f824502ca342e17f81ee8e030be418087009a13185c23c4d05869e090403941d980fe114c05081d89a03165c67fc40508f211ec2988cfd89ce21da67cc52909ce15440524ceb99d60eb267bc529092e1452679cc5f226a101a676cb11083206142034ceb875e2c4423c4ce3890627a25d0c3ad0756139c5d047178e2e0e3266fc41b07551cae0bd80530e55331e11d8cc699bb09ac5a64cdb890621c237bc6f714dd1f9614787e499b3317c29c841e933705044cd4cd19d22014c70747938b5e3d120b5c16b0f261042667c3dd039606a25e0c44f1781332e1c0872c8c8b0e0c3224c8b8702322a31fc70b0c7d1a762d5869c989f313c40d4087803a021a43cc02510f120362d5880c8e2b16bc38a440b8062102a663c13906aa088a661c3ed03713306083891a997b0f840e88ba2997307345a54b6380422d8a51bc02d146d32d617681ee99630de41c64b5f806a2d7a3a3c02d0b5a1d1a561c057157f419442e42118422217252dc48314b521d601a801d090609cc43a8abe90e31fec3ea887094b7007452d437b885e0dea378c02f1585180630086f09957430c52f4ca9895e27a2651c107020113f61ed84fc993f1f743f0907f15f742f453a4709895e1c22378d05b20a62fd437881ac9387120c4e14123824611aa3a3c747043e280c2e481f105fa076c44b4a5387b627d652590c30fa6294a4f4c01d13d12646257829913ea28e2384c99108ce1fcc3fd90530f4e2bec13582510e112646257899108c5325e27386809923115c6484c938bc63246125860e990312bc233480f895e203a545c37f00362a2a0a8c61302a131a630f89b8948742f45214c639e2a17a478b46f78dee1df262acbdf0da930c60bd81791e012cb60bd81791d3d2bce579811e9593156c3744a8183ee1bce56481f28de3072459646dd86fe2a02304c6dd08c518161ac87048c07180c30286f30de218225e1c5e91785180630085fc8e571cac6084c1390f2304a617c299182130ae7cb85e91f2126ae1bf89aa94a309ac528864e9577120c55d4c2389061782602c4ff10e519d61b2857f06da0c1433a4beb8fa6138a5a5cb4b030d27f650f90dd03ee08344fe4a43839a290a129c1cd08ce094c0d74bdb8ab61c0a34ec3ed0d3a177255bcab70cf520be135882e9503006c5404bc3a11a214408f4bc18af615cc22a851508012d3e2678b4e976f184c5db4bbf80aa015c6cb4bb78d32193a339cc41085e19cc6104bb5840a20fa5d8c6990cf51b960bd86e4974f1d3404e4b9d8d32068c32784418882192a5c7c07318960bec0f747098e1206ba5c4cc3b00dd2e161a6870496e314dc20f4b63963608144f14b5f8e8e087c2e748098ca21924172880894c305ec53044738ffe11ca331c6630c9d2c4e0bc81cd16252d6e2ca8593099e) (q (ReplayFast.packedGroup 6 0x8b20cec2870b4606720fdc0930be2229a003c179000e05ec2c788df050223544758f991d7a10f4093876310d61b0c18c87a904ee07ea0fcc8f112c22f8c04b883d125503663f784c90572036419b41ef8d8a21a441841d5819a30c20e9c18f05f201a4170838b113d0336058818f042e0be417f8069019a059415a821f018206f42cb81f1017e2112066c18f042e0be41798069019a032e10c8073054600c446d824b019503360c7821705f20bcc03482b5006203f42a782e703f102e615282288163019c2ab85550aa615cc0c7821702f6100c05880b904ba0dc413c81d503be08e40f68205019a220c0e9861103dd08e6058825d00ce154c0c78217080609e411c8265016201a42ca8bbd212d097610b818f00ce154c20180b104720be4179806900e607fc5e38285061108e60c782f905e601a412d81d505b607e644b8bc683ab15cc2b781d50b4a0f1c20f8021033507562b9856f033a068401483c68173063c17c82f300d2172c03982a3031e0be417980690b9601cc13c80cb031e0be4179806903aa003405c859504ba2ef40d081ed03ae227a05cc069031e0bcc17c826504f202e2058c18f00ce155c2a8883b031e085c03385510aae15542a9806902f205ec781823901620e2c01581f9020902c620180b104ea249211cc18f042e019c2a984030aa2155c2aa85710ae60c0417c817902f638b411c888303e201dc3db423982f205ec7168f03031e088c1b88241047e0a0414f89610472187c19b82b90cfe1a1414485a90d550a7e0bc817b1e0610940498efb1162161c11c428191e2237c2f888ea84eb07c403b853e842f07d410b817902f609d4780427f80de287a13ac18f042b07d410e8214849b0cb463e4217831e0934130834f03e607fc10b424d850a063a125c2a505c603f211cc17902f60b3211bc3c7080508b628a852b080508ae152827b04c1085e0c78069173601cc13c82a504c1085603482b50062086413482610b2e30ec11c41ef924a393a0e9c5730aa6033405840b98b9601ca033c0b90f7e019a0bec1ed174902e60c780b90572063c0f7830105f205f40bc817b03a63c1a0f7c17d0172063c0bc817b1e0608541a78353056605540f7421582fa063c10a8267042e02e403482d900de07ca10bc17902f605f405c818f21ba074c15c8f0682fb063c15a80b980ce063c0be80b9019606f205cc18f042e437405c817902f608ac30f81f51e0e0be40e9422b831e05f413242298c4a09920e9c65502f605e47848f030dfe074a10bc17d0172019c0c7821f0442099410ac17902f63c0c0c7861f0c460a040f7cf071e12074e377896e82fb08dc0be8067031e01a44f78c4a837f0be40fa417d8172019c0be82e1031e01a40fa82f9113d05f649b8923067602240c7817902fa05ec47f8229058e08543cc865b0f62074c14f80c104f6063c14486550b6e05e40bd86a51e0a1a244b540c1805a070205cc18f050a24dc0338089031e01a4126823505f202e40df88bb03de1e640608923189607b41738308818301a40bd82150182089403941ef926e08d405c87b1042e24dc11a817d125e0b1487e818f05f20934034817900e607fc11541bf926e08d405c818f05f224bc162824d00ce0224034817b02da07bc6258073124608940ff8215121e0c240df831104961384388896883df24dc11a80b9125e0b14033808902f205f40f787b30f5e1e6c88980c1124607b4115c275121d03061b8817b042a08a4116822b11fe25a445181df08be184205cc18f06020be419f833d12de239c2b1870280cf063c05c82c900ce09fc12640678172063c14282c9046a019c034818f05f201cc05c82c9018207b413c90b505e2063a184c19d05e3165413242c980ce03041a78069031e02e414e82af854a01ca14ec2f3173509361798260846b09840c741538a76052a065c59704c902e60c78c31056a30c40a980b90182019c0c7806902f205f449b823511ce0cf412682f303da01cc48782c3042e1ecc3d787892226032c4978275862209d2065c2c302f205ec17182e505c222ec4b588ff03a6010c2dd80ca849b30c411a88e7031e2e5c0a9806704990a0630f86230dfd09364a1818f00d205e413482610c3e188c37f896f046e01cc19383291196256408b8eb2846b054c033818f00d208d4130823704730a04039423784f6063a11ac18f02a624dc060806700d205e417f82f317762cbc6068073006214644b285730ac225bc081861112ae197417589690cfe17c47a841f9854a063a0a9c0c1031e05e40bd82f906aa0d3c10e835712862e5c4738b2d12de045c46591070a2e256478440b98182019c0bc817b03f2228c11c8969046e02e41aa821d11ce38b40498a6912ad02e60fc88a3046a23fc0608231121e07b411b815300ce063c034817902f602fc039820704c206cc71680b91b5d054e0c782e102a508de06081f9114608c448781ed046a23fc0c7818d02a607e44518231121e08d447f818d040603040f68943047225a4033818f00d205ec0398d05180e0d541ab826311ce2cc4534896f0c4615ec4ab86e70126256472941f980ce0fe44b48233046e243c47f81f9040a03120fcc0c103da063c03481f90366087405f826083f303040f68067031e0784394815385b60982060c923018208b411580cb92d20fe445140c19246032c033818f00d2) (ReplayFast.packedGroup 6 0xc611445f8006127a21bc00312ed0e2e001858c86af000c5274351800628f21a2c00319950d0e0018a16867f000c49d433d800642e219ac0030bc1036e00180da864f000c392431b80061c7a18cc0030e350c460018722861f000c234430d80062fea184c00321190bc6001881885cb000c82c42df80061642166c00317950b26001872c8017000c00542c78006326203cc3850b1215fc1e3836d06ee01e410542af800626aa03cc2af070a16242bf83c7081201e40078033058e000c02d81f7002e0b24001801706fe2afa164c94519a90b1e007805b0062005c67882b387ba0a1a157c3850b1215fc1e381f7055e01e4204817102e604cc007802b080e00cc21082b30842182c0188cf08567000c00b837f0c1633546578ac319090abe1c285890afe0f1c1b6837704150a9e0018840854715dc2c483cd08690a7e2bb85890b5610d214ec025051e220213fc17702e209fa143c0030c8d0a061f083dd1a7909fe551827f1376025c4cf427f82ee05c44eb4279821a127407242778936128405242758e761a52131c033173d0446012811101d10976174824d848607a2125c2f103410906278899284730f7c2e389bf077508d62798100844b15540f34217838a08f40e341bf8d82235c0df86e6842b13b42798476841f187c43041fb86a2040a0fcc02b020507be2d2819e80eb01d434841d585f607d20e9c7f515d106fe2478d08833b0e0c396418f909a414c82d84af05322734570417d87321bbc0f7417b854e09ec13241558e821f4c0288cc1071d02e615f8c0e8163038c0748535029501a62d5859880cf00540e58b770311000e0588067000613ec0c783010c461b5403480b902aa098c1a981f3183e07d20aac06702aa02e4033800309f6063c18086230daa01a41ab827e81e30c0459e40b980ce063c1808623172502c60c780670c46000c27d8301049a1b4a033c067031e02e42cb80b114060ad407888448163000c27d8407031e019c05c85b30162317c21a8561107502e6058818f00ce05e400184fb080e02e435a8b071075032e64384348163063c03381790162165c0bd825f1816000c27d84070ab202e40c7806702f202c42cb817b04be06f40b282f300d2032a0bdc18f042a019a0bcc2f9221102c6034818f000613ec20280b1080e156403380b910ae05ec17282d905c609a40bc8b6d01e241340b28a0c82f7019c0c7817b00d201cc10c889f0a9d05ee17989a304cd05e6276818f000613ec203855900ce02e4132826905f203c40b280c881e3087c0e980c0819300c407e40b18c4a0322033c0b90162000c27d818f00d205e40bd8b2d1e1213fc0338efc819302141078cfc8173000c27d818f00d22e5c06480f101720d440be806f18a105f6077818e81e3063c13d80c9831e0bfc00184fb026e2e5c034826106a203bc0f9823b06560aba058c18f00d22244058818f04f203c406482db1749032607880b10192063c13c800309f601a42028bb918be107c1788b1a81e302c40c7827901e2033406482e700520da41028b5081e3032400184fb080a31641e340cd805244aa064c18f016209e400184fb080a1ffc29c909a8163063c0348891016102e60c7800309f62e5c17f806904c203bc0f9835500dd02c60c78069016207fc101807305f202e41a78285046902e60df818e8163063c14e80b1031e01a42e5807305f22302058c00309f6063c034817b080a317c5dc8bc703f6107c3ff808501623e5c0bd84ff1d7502c60bd8f82810b189423c40678c4a33fa003c7ff19f9000e0bd80cd00063e4c0ea818f042e0be41798069000e01cc0ff8bc70339001e0c781d500ce085c17f830101620bcc0038c6d031e09e405c85150a52426a001c003000e05ec6e5406588a22cc2003c067031e085c17f83010162001c1ff81d500d2081401080850a5e145431282851636018e0f8819b04ca167c616400383aa063c10b82f305f201a4001807303fe07c40ea818f042e0be4179806900e607fc17f806700b231b40bd8301000e0ffc7cb80c902fa0c2c7c880f10dde3e5414283368007000c0c7821705fe0bcc033805918da075418080b104f20b7c17582290a2a14a40734003831e085c17f82f300ce05ec0ea8301000e0ffc75d8f9705f201a4032881f00c63db40ff807300063e240ef8c36800705ec0c780030d120f847ca8c0504963e0a031c067031e085c17f830103aa001c17986290636019402c8c6d00c603240f84063831e22b43168285044a223c03188c282fb242457388c480cb063c10b82ff05e6019c02c8c6d000e075405888cd031e01a4142909b004a14a407183ff09e6253c052806508a622aa003c1d50162063c10b830105f20bcc17f806700d208b4003807304f208a416d817d03f1089648389110c5a244a0fcc18f042e0be41798069000e01cc03382ff060202c411681d504f208a416e81f1040a31b4071802503a9001e13a818f042e0be417f80b104ba05940ea85cb03fe089403382390a660c0417982ed02f608f4120823f000e07ec0fc8f9083f7008456c41f982f631b413b81f903f6242c44c88c700c6372a13bc17b1c9909d643f81d484bb07540ff821b03e108e6033818f042e0bfc18080b1045a075417c82f300d2092c03981ff04720e2c0f8424b84f20a9c1144239842e063c17f830105f202c40b2806701b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f4827803901f614fc1fa82a30bc114fe0bb817113b6024455240fb8a7e00f431b8c88807314fc2f983b1007a16142bb84d10c6e0eec3f081a90cda0e0402b803901f6003c008800a80730e0401c800a8cf300ac52b853e8cb7413c106865b03e919b601e87ad197514fe0b881750056310c29f46078be60ec401e840b0f5a16142bb817702e205cc0ba846109a2283407f82930056181c6538c730d2233142578ae103521f840e590bd194a413c39389a114ca322a303c17502e200f42c283b10aee17cc23084d101fe00ac205866d095e181c68180570cf2322c2128d7a8cf305dc0b98013002a31ac3938ce48cdb05d40b8803d0b0a0ec42bb85f308c2134407f802b141a0a4c20583bb0fba1f8460b8851217a19e4311830121ba1bb4106904f1a0517ce0b8803d01b219b43f0858d00561eb41b9817702e60db41bb83650be62bfc644835100260054580872719ad17ce0b8803d01b205d415c8101094e187c13483010cda1f7460b86750fae422482d87e10b1a00ac006833704d60e043d686790d2217cc532831a8be71a4401e87ad02ee05cc39389e3194a07dc2f94691807a1eb40bb8173002600546238727194919e60bb8173186a32841a88013002a31bc3938ce68ceb00f420587ad194e33d461a8d068cdb00f40b882b902ea2b0408043b788420eda334c3810c8606b201ec03d1a29196e12d88808c87414c18d4637827a0a8c63b8ccf1905184609e82a318ee1afc6414607993a12bc64245f38396060a223c383088d178609e8cd68a7f00ac0bb817114ce14fc0564591a0b60b322c7c01d0311111e303846a807b111c01e854d1a81159e0bb8171135e024c53644678702163a223c03d06ca0db412784670a1a143c182844703e6159c03c8d2c8acf00f42b390690a9a16242bb84350805159e01e846702e205d400680fd16f611b4149801100b60e040b980e704d614ee16489a688cf0db401b824f06ca14ec01e8305151a1324233854d0aee162453b4467849e0dcc0bb817106ca05d4015840d15a1111e01e82a382e605d424a8a2c810f16b44f0403d807a354a030c09d21be06b201ec061049e119c006808700790a7600a81cb04ff111c0c4422f89062632043c37306da22042f985a5052100f6233802b0062003414e8087076205c40b9803d026204cc17684fb045d074e3e580150bc100f6006824f0b22159c2d482a3080e13ec201837306ee07a42c2858907f60d9411181f103ea0bb4364827f03a600f22b3d0fb0b21119e030824f08ce009c2f94467941e11f4440826b0cb50fce272828185ae1ce4349422f941e11f44e58b4c80c3021c1d8824f0b0a15dc0b88175045e0a040b8817302620c0c0b881730502018409984fb02620bb401589d9010e0fcc2d0846687e70dcc1bb89df03d216141d8858907f60034309857706ca16641518703044609fc20181f1007a2d940e9c1d3075a033423e8cdc80c327643098087076205c40ba80fd01fe19e433685990c5216141b9858906ee16842d1859b07e60182256cb49063509fe2c483770c220dcc0f48365044609fc63c8c95191a2dac0e78af50be22be2140c24f05020a7425685910b522092256c0870b120ec4140858507f615f214ec24f010e0ec42c2857702e205d41174281849e021c1d885850aee05c40ba8281045f08bc5064281810e0ec42c2857706e616241bb836505020fcc14e8031005600f40f48611086a088c13f8c79192a32340e78af5158e17d45784467876215dc2c4837706ca34b421a8223080601e40f8429d8b12161404383b105020fcc314837302e20ddc0ba80fd01fe0afc336829d0b4601860f18611007a003c0bb817502e60db42c4857f06ee018402c841f04161c4c5e78a0b179a2bbc2dd8696853b05c40ba824f0b2203f407f867921f50a0612785a90b3643e42c8422f8b0a15dc1b9817106ca05d426882c1006203fa043c6691aa6093c0b8817302ea021c01984ad01fa03fc2d982810526129c117847d08ce1fec3d38c0105da04c42c886150c6e1f22117c5b3053a093c2bb817102e60ddc0ba80e704d641243d28b5908d613ec099859121f218542cd86431456159c36640878cd20a742c2857702e205cc0ba8cd5010e03940738011001a2dec13580fd09a20a4c15f822f039633c2043c669053a33543148d530b0a15dc0b8858902ea11f42518d21010e22040068b7b01fa129c26883f50cf219b44f482bf007a0f844c78b150bc5021e00e847d070605dc0b9826b01c2196c018802b19e232140e58087031210243bb807f0a66314a334cd53049e05c40b981750be6009c072888108fa09ac32d8031006600ac6788c850cd2129c080829320921e848298c111a8919a60bb817308ce1fec3d3825705da00dc27d805b0c8a1e540098c528cb705c40ba80fd01fe0a4c25388468c8f0fa4885462d80260b22303c00b0ff517ce2c2857f094a05cc0ba80e5004a279a2f0c2c90f4916462bb86748b1f002c4c4458d82e205d42c74281806a05c40ba84cf01fd00f62c682811a4100e60bb8175007a00e44c1458f857203f22c6c28107be34a229fc20d16f114ee0b88173026514e65fa800b0fc1111e164877683a70db41bb84468007000c0e9453380061fd20cec003033914a600186bc89c3000c33444a180062a2a24fc0031785123e00186dc88d3) (ReplayFast.packedGroup 6 0xdc13b4007806e001a308c03719e5181e01b88768bd700dc68045e1806e33e22e8c03719d9032e01b80ca8b9f00dc66145c3806e304a2e0c037171d163601b8b168b1300dc4fd4585806e1d9a2bfc0370d5d15de01b89ea893300dc24c4567806e323a2a6c037112112b601b8c06881700dc6254377806e2c421b9c037189d0db601b889e86cb00dc5e342a3806e225a14fc03717a9096e01b8bbc837300dc5e94185806e2ee20c1c0370c7105de01b8bd082eb00dc2e74173806e207a037c03700dd05c601b81b8827b00dc0c240d5806e035205fc037017d029601b80a480e700dc039411d806e164c1eb855318c211dc49e875e822f164c01882bf038a1a042e882e90c7a13c435541158b66214c4148689022a17ac2e185c103920f6412a85430526129c4d941158d1200d42d9885310522da433084a705260f5412a83d90cb1022e01b80fb0116016a07dc4150805022e67c840680ff0dfc1c88079a0de0bc202fc5a102a1016e2d590ce80830f3c8748402807f16ac4f0403d948a0ea201dc3d90f1900e630d8680806f00ec01e840b0f5a00dc6538039007e01fa01cc03d08161eb401d803702ee05cc03c8ccd007e33d401c8cef004e220413581890eee1e548348a65033900e601d8037007a102c01f8cf500721eb4653817102ea0f74678803301fe458c2538c4d00aa128422387fb0acd00fe01c803d081615341518cf107ba33ba01dc039007a102c1b9817706ee05d401f803b0082022c4c04037807a1eb402d805f006e072c09e8ca480bf00e401e840b0f5a15dc0bb858906ee0d940ba854d195e060c6398cbf086a088c2128213140a01144de403780b600e401e87ad0b0a15dc0b88175022a32bc4e883df030632b465b859d006e017c6348a0c80bf00f43d68cb305260ae40d78cc50f0612bc5ac80fa806f167401e85850aee05dc0b8817302ea13ec01b8407080a1e54634829f00be097c5064115807a1eb401c83d902e205d4019871501fe03f466284a7052606bc3c1878116b2214433280fb09f600dc1808cc90dde32fa07dc03d0f5a11ac659405b807205c40ba805b0a9a00cc07e829300fe045c08e80fb008a27e445a8115095904760bb817302ea262c02289f0822f05c40ba803d006603f42a6840b0f5a15dc1b9857f06ee07840f485ab0b3e438c28a803704be166207dc05b0a9a01fc0b88175007a00cc07e829308160dcc0bb837701f6022c4ca40fb807a1eb42bb81770afe045408c8117035e1e0c16488930f9e229203fc039007a1eb42bb817702e205cc2bf8175008e01244be897f0232045c4c387cf1309016e01c803d0f5a15dc0bb817102e615fc0ba805b00fe011c024897d12fe046408b8987130a0c0428a80fb027a335207dc039007a0f7407d407f807a102c1b9837700fe022e09e81e080ff016c01e87ad0aee0dcc0bb817102e60db42bf837706ca01fc4c58995022e04644d689b10602145406c8701136a01e46728ce90dde338203fc039007a05c40b98175008a27c44fc8115027a335433481830115016e01c803d08160dcc0b9837702ea05fc0e581e100fe016c12d804513e20474500425b80b605dc0b9898b023a26c203fc03903960ddc01e840b06e605fc0f0817704b60114443807e84b705d445a807f859201fa0c1c17102ea19e203fc03d0b0a15dc0b881750eee1e0c0d781ad052608340f881f7030609ac19b8229141900e601e840b0f5a0dcc0bb817306ee05d401c813d03c2096c00f80e5110201fc4f1826b03ee458c019802b195e33c466a8785190a015c0e5801511ee0e2a12dc377007a102c1b9813d03c200e43d681770b1a022453285e118a633c412d8cd5016e072c44386068bc300f43d6858d0112299409e840b06e605c41b6837706ca05d42a6803301fa0a4c2f08b01189a31241c181cb002a12b2303c04f0be71cf418c45e18b1a02dc009817102ea00f401980fd052603fc253854d0bc21eb40448a65027a102c30385f319ea0e0c1878447182e159e27d85670ce917ce0e585f28c0f05d40b8803d006603fc253854d19ae111c27d84ff006e0c0467345f3a27a06ba2f0c58d007a04f401c840b0f5a05c40ba8ca7195e311c3488ca5006602dc0e580fd009e0a4c3a08ae88b1b00e401e87ad0b1a32bc6208c728b1b00f420580390b0a15dc0bb817102ea17840158a670b1a03fc07e820d052631046298cf109a20a8c8278d21091e1e0a2f0c03d027a00e420587ad02e205d46428a65188a31e463b854d0066004c0e58c8901fa06741498ae88acf0c0401b453f80ae067212dcc530032335203cc13d007900e633680790be605c40ba80390526040425383bb0fc216142bb8a0d06a200f400a801701f704f41518cd280f305c40ba8039052603f4015800d0be616142bb8a0d007a102c63c80fb141d00e601c803d081633ea01cc607007a05c40ba8039094e2dec07f802b00f232244e280fb88fa00f4440826b0c2101e60ba8171007a00e425380ff0056102c1bb836501f61f845fa842100f2088c01e87ad0aee15fc86e82a317ad01e601c84a701f61f845fa817502e204045bd83b10b0a16241fa8078835311f44e24079884200f4205837306ee04f444081e104b6159c0f981cb19a601e420140fb82ea05c401e810116f642f432d40398c0e0ec401e85850b120eec0d487e10396)) (q (ReplayFast.packedGroup 6 0x29aa219c32107261e14017843282371a642cd85a90236178c22d83f492370f6c31e8b0b077521fe0e88015031116461b1887e886715cc2194539870214e2294c3810a51137e1c0859082cf137c0b342b3802e0aca04dc0130135214e10188528e530dc4394434386fe0d0a268c57309a118b61c0862c884f151421341178b2a045a088c28b0221170e01285c283b7166c0ed45d18a1e174203ec01f00f921163098844908300cc4204913803a0e3a3b1c02319bd1a762cd869c8d3f166c5db460585b61d8a190c4ef0641158e2b186048687005c1a145c38b96170a0edc5ad03b61a7c2ef47c987be073c3e490b288bb11740634911847e0df411144d18b020af4268479989ce1e6225dc4bb0149243e25280ea82cb155c1a5812f02c9156e2ad8b8490171424203416d82da1514405490b8a5615440524717802e1c5a484c5530a0610a40524591884a17a42c883bc8a4f16bc26283ce853f297446141b982e6105420c829f0372101a185c2b9132e132418582290c4a079c4e285270d0a16a42b2476785fe03bc3b381f2920f00cc630480386fe14e2141c715099e16ac01982bf0672288408285db06aa200a13ec27d050601ca0bec5e902f911ce2d7861d098a2c8455b89070a0211ca483c42d0852029427884b6848f115c12348ff8fa62d6455d48f18c3a11ea475c37f07b610dc65582de91cf0f7c5b088c291bf0bfc13048d786d2081c3d44849806a16cc0e1407d828201f2401c587099e16bc01c8b6d0cfd137626e83988e5b005c39e908920de0144083872c8eab10b4214802704ee1fd40c183ae8da307cc368853710911216401875482cf0b3c24281670211109e1d9843b084d235678e81cf1df10bae27c82eb0d5105c62848170919f1054052483d9682337c5c0844f107923360e68a62919713c42b28b4704c9149e293830b0cfd231e1c182f0918b125423a45d1804e1742461c38105bd03ee21480fa84bb0a3c41f824904ba193a460c6810cfa0d345ed48bb842e071c61d872e8b1705042c548b18982123624680a4915b009c2d28285109a0992455c419082a10b40c185af15560292453c50d142500de30b85a1006d22962c985970c9d1ec62ca83db0f62271a451c42b080520e62ce8838913f188401b48998b2a11da44bc41504ed224e26c84028dbf05b40b790b30dbe012a448c02b2141223e01990968147114c051488385120cda440c535094921fe397835502611a561ed869490ef087415d486b87b62b8226ec4dd0779026e02980b701360c6a41dc623107521860a68aa890af17a416f485383fe2f94039484f847a0dc41b1836c84970094142824a8c6f156431b484d868e068c0d082db0545211e2788c96908b16a45d84841899a10b41e8483d89320e4c284840490770c0433cc2670cf209a201dc47d007520e64f28a1507d215643fa44b78c3a11e423b8501096e0292418c00d0ba3125486a8595080a17441d6481f8ac21b622e8c3930ba211d2051c0a310f91b8634486e1059919e616c867903e90ac615882f904c11f9601288790342068c12180728f2f1e5c0d642558b660952124c0250fc9031612480c490330b9c0f447fd87be267443147f793a6013a3fac02707560eb422682768fb704343ce47cf80661be407f83fd821a0ff23e4c6df00a11ee61ee83e11db91ede1f081d10b1e315c2e347b38b2a164c26486808f63129c584838e8f5f16543be830318a91ea60f981f105f60bd43d447ad86d60dc4148437583a204841ba471787c2074438b4795a1861f4c3adccb117e91cde2898bc88d1740a41398f388a472ad434587830c5e148a26cc00d0f2904860e883df03121dcc82d873f0fb60eec5fa8051009e17142e384d905ae04242f681210e6e1d6a3cdc5950a1e1e6c23d411d898e04723d4c21900e51e765a280e48f371654287800708f11e6627680e48f2f025402747958282076208ec59508f600cc08e47918fee30223c5c38300aa004c1874789801a0ffc1d483af0b2a1dbe23b8501027902160f38007010903664a98c2901b11dae13080bf03e51d9e1338b9300dd103e11f8a7c863b0c741a3840e89231234599859509211d8e1a382a28ebf0c7c3a9c2fd00e517de30b85f68e770fc4885443387ea10cc3fe47398056458a190c53108aa0292041c32101051a9e27c82eb0d4d1cce388884e8e5f0c741a480728c6341fc60b886904ae2d9c31886c283df00a401a85b30386095406681ef069e18e2396c00d03120e3c135891a8e5307fc1b2819a8e4b29bc2898303027d1c8e5c085e116f91c7e1e1844f07f51c6e20180d508091c4e20d81728e0b0034380c48909ee08542ca83ac8dff015454746dd82be055c05486c583ea2c6418246c18bd6317c2638033085e10b423a87ff01951af6212821300c11abe0e581cf05323d12352ca29039607447af4697919e0f7c1f08f9a8abb157426846958b222fd20fdc1fb02c91a467f882ef1f4100de0138495006d09ee62d873305fe03bc13d867983e60d3c03746758aa61ff2336c59708ed19a6015815701fd19960198a088cc30afc267866086b3158c1ac8a2f0e0919862d785470a8600d40e382550cc22e342ed803916a619fa330c57109ea00e443d867e8cb70da417080b08cb3139c268463d87b60e2201bc477006e33aa31cc037171118de01b8ba084ef) (q (ReplayFast.packedGroup 6 0xe6253803883130a4c0e68015000a16546eb823104d20994135818921120bc418082719c2a17a470741af8faa1f841ed8bf5077610fc489854508720d7428e84d50ad906565408cb8800b06bc0ca8dcb000a18cc0a98a9e800b06bc0ca8dcb000a0bb41258273039606243b9816720a637942ce8e0704b22dfa0cac2310062069400282ed0496164c0ca817f04e60b2c164833303e607d402b81f7047631fc6d4883303160da43cd82930ef237f40e28cdb04e207aa165c59310dd06be00a81ae858b381c138c59d1bc908c61c08383046100161388005049606bc00081d284e309c43cf908904960b1454f8de504e616740c481d11c0d0b1613887a506fe0b241628dfd0f3636a402b816706650b163d38cdb049509c612587cb0329092e42e81171c2106be00b8a9e832b18cc54f81531b962ffc6dc41918ece375a0b3c1171c22059c6fe8483032237cc01981171c22120c0c88df302a618cc00e859311fe1eaa0b3c80302a618cc2ca81cb032211f423b87ef094e384c4328ccf0fc20a640b3419187ba054c31981cb022e384435f891304e61f540b3c1af1bad054e08b8e110b2a073c00b83e102a61e0c3bd90c30fa61f1427182950b8e11f46fe868908ee1ec470984c51be5054e08b83850b6e169c55a8293032206540a9824b1bad054e08b83850b6e169c0c8819902a62ad414985f9002e073c7088b0d1c26098c0b38df283232ad414981cf0b6e045c2ca82651bae2c34709819104c7098c2a08b5a8323045c7088ab5052616541328dd702a617e41f08017039e0e142db85a71be60fdc56b819102cf059c86187d30f620b2a0b3c20d0f4a32d412b41538bf22ad419d829307c2005c0e78117070a16dc2d38e1118ba16542c9826b0a460b146eb8b0d04e2384c0128155105217142e387330d0e1a3c3ac8b5b0d0204246f984a70f91045e2c98629150e08440e8837504d6045c6e581670de236540a98b5d1c1d054e1f081d1003a1e0c3bd87410fa61f1402884e31766171c083847d08121a1c073864d065e145c58181528463200c6fe41679be6045c6e5862904220f84543801d13e9045e1ba826b0b360e142c98031022e059c6f98231094e2e342a1854718c2043427a865f0f9e039c32682bf065e145c0a98c710f5d08c6543801d0c5208442088bb30f9a1cfc5118167100637f41f088bb1bae27a423f837504da09bc0e8804f00a208c408487d90ead10460b388031bfa18a410883e1150e22ec6eb89e9090211fc1ba826d003a10443f8866e8823074439e804f00a2111408487570fce10420b3c1170c520dd410883e1150e074400e8595092e37f423b84a721661ef43eb873d20de01445d9851d02cd125e3148211150e00742d1849721661f5c3ee906f182e19bc5d94497806216542c984a7095e384c15f80b9042e2d5c34041178c522a1c018821107c2166c1c2859308fa127424b8dfd13d2129c5c681171be613f470942ab855623021baca870c52084438b871906ea18a4543821110fe11f44b68dfd0eee2d64337c66f08d50dd63148211150e00741f084a710fe1dcc39f81d106fe0144083897706ea37ca4bbca870c52084443f877520fe00cc0818293209223346eb896f9176372a4b6ca8710fe1dcc82d859508ee129c859880290bb2a647084803823a37ca3bfc3dd138519de33b8bd907ad1d6e2578a388c67381c2cf8db88667372c51b8d94859737f41ee829484eb18cc19982cb04e916361ee880284232a9c526801d06fe25b418c831b04224224829896e842308443bf8031155908465268aa7003a21743ea87e104221d6c58a4211949a2a9c00e916312fe02dc1bf896d06361d2c18c90890b2605dc2c68421155a084404e458d946e2cd44b680350b1a05d4210820d22c6027405b897e876f102423e8403076e11da3bfcaa712da293400e837f06320c6c84490530efd25b642e87d50fc22934553859312da2a4c02b897692db2934553885d0faa1f842c9896d12fe014c4bbcb350de22c541ee82d506f22fba4b6c85d0faa2a9c526801d22c625b4204838d07ba00cc58a496d89b2100a3adc3dd0eb521765538779217a25b442e8b35171625dc00f897e90bb2a9c526801d06fe21744c141afa17a1de42ca858f16e606ba42ec98115362174628498190ba02245538a4d003a0dfc31d800b1526014c4bf823f83e201f411f897c90bb26045568779154e07dc42e498388be2a4a4c0caa7149a00741bf800b00a60b444bfce110b36381a4bec01f133522ee01882b5117525de5538a4d003a0dfc00590bd0ef22a9c029896f966a28dc4b6c77f15591d9e2ca89f30ecd0e2686187d314be0e2245dc5950b2622ec132496b836a0f3c01785ab154207a2276c4ed121525a622c890a816700ac059496580ee2b52196c32d18fd2586171806e90470b6c17082288a47165413588230a45256602b863492af165416e82e304c9136626c916292a70f845d1494f85f205ec039494d85322a224a2c4310149182614c86088be717cc028494387ce2aaa49fc2e718790f4e49f8c0307a524ee3bc8a428f0b0a643c2470397ca1c0a2eec5e31922177249bc1cf16b924be64985dc925715f4353492586e20da410586ce86a7140405242d38d322114340835305a5248e139887e856f192c32884f1168d083e10782b7117722ec1344785802a) (ReplayFast.packedGroup 6 0x165c3dd416d80c203142a3837f059e101c28386d9165e0d4c2698a790a56083402d83210b9e13d427b840f138a18341bb833b05da07cc1e3823b0a5a1adc19981e504460ae44438901117e23ec47e88f911a622d4198844b0a42024c0b6437786fe3e8219dc37f126a424c7b643298fc61fb2167c05b088906de11e896a80b7018406282cf00b60e4c01983d0836b226c45485f11165046629686e70652205202dc2cf018a01841bb85710a7a10541c1805b0c1a106c203833b0aaa155c28483230ba630fc1d081b707921954741870b07a6046444e889b1152221428f84d5087a17c40da41198e160e0c1c0816f0232256c4a8844b0a3e135425843c987060f241e541b7870606dc457865f1bfd0f261e983c912a2046444e43c987a6147c26a83c8823305bc04988e311da147c26a811887a722844aa809311c90f261e9895b113605bc1e443d387a622a4442816902310f4e0b78093079223b21e5ce851d161bbc74443c98706409408c89550cba195c4998b4712b90466385843d02310e861c1896311e622cc0498e8286ef10fc0c183cf07a2164c00689c88677141c0c1866d079d0b3e0628061099a1b6420c84150836009c462849506a61c043ce41e3821a039208cc54b0be21312030c06107060e0406283ff023223147fe411983c615842af853d00c20ffc062837f07023f4c1bf838107063f3c4788fd502322c843778fd682330dfc1c083831f9e11d44b8896711e60b3c468813302323b3a167c3830702037c0698931117a0b3c26d87f9090a12ca0f1c06106fe151421f806107060e0406283ff06763ff2030c42f085a0ffc22680c503c6106c0c1843f0a860cec1bb878d0012442c00689e4801310840048383073e3a046fd90191f023cd410980b7039601821cfc383018e07947418f831bfa02dc0e7888686ef078c21688968677122423a41e387fe1b0422241e189ee03fa0dbc68912e9031606285bb0ab6031620a8419018a04f41bb8406836b05a426240c5818a0e7c1d086370bc2101a062c0c5083610640da84070a1e13b4013879c836b295420c80c50f1a0cec1c183811ffa13ac0438497070626a425d8ac90c1a130480f8f35203240747c086ef03962412062c0c50ab210fc275808707060e047fe83c9079615b41e984c1202d03162ac83ff03c5021e2de80c5010e15640da81e1036e10641ff813d03c711e42ca87f4836f16f406280870ab206d40f081b709d204f41a9849083c3139c24641b7940e16f20dac0870b7a113c2268a07010e1134062846d0809021e24b85bd018a1a3c27484e7080e021c5a0859d0a1e1e3420183a3001e150449281b7047a06d40f141b786da07c458c83630415021e06285bd0d1e160427484e7080e11c4287878d092e1c8c2cc808703ca06dc2a08925159e0db2043c5bd0d1e139c062858109d2101c238850f0e461e3424b80870a8224940f08363047a0db2347c5bd0806105419d468992f617c44af468181f60d4c20046738046003c1e58b40818b16f45c180c48c67178459940c5899a125c2de84cf00662b2406286330cdf0e0c8104633870618ca32fc0b71d0918ce81286ef204d03161c18e83214203146fe80b7116516f62ad85bb86fe0e0c2638fda8a8318942a0455b86fe15161c08fd08a830a8c33c451794d229c420143658ea225a461f42a390460bcc17c82a306c913161c087ea898313044b9894b0b7a240a260c4c111ee16e448044c18b7e16ec4a444978a82145c2a284970c421304262850d159a156c559462f984219cc1c644cb806a24e225dc4cb097515b62d583e90b3a24ba2a2c38306fe15b431085451fb515b62a085030ada1b3436984cf0ab515b628185370809151620c88128a830e0c1c085238b0a3ff228bc8a7092d13f62d080231079125e24b84cd87020e0c7fe4497897a133421c843f088b0dfc1c18fda887f1064467443988062424202441188061014214835287db1244052431386260e9a1dacc210a561d421c6c033085e210420a83d1097a02921bad057098e165c89b42cb8b56318416583d486bb143c2f5433391aa0ccc0e88f6a86a7141c1a9433b9216101a03cc37f00f20e3219bc013002a36c2199c1cb11a90cbe0e785c4860336f42418db085970fb405242c580a602dc35e42b98e221c343878c38846b139c11a42698c2a1b8c325424b85c20b9c07342318ece20ec28a42218b2a088410d876f08f108862ca8b2884371ffc27780a480df086c110806f0e5e07ca0b3c0571b15054e10c82f300e5001600281670c662a7c6eb815312dd064624589c482cf08c470780051bae06446d4883b1c2a09a42ca867905da059c2db824b0c52045c1938e130572098a134c4fb09fe02146fe4191800a06420b3c2c5000a375c45d81671b95094e43f83b5216508e62418ca8835f129c0d44117822e22ec0c4419383a208e20c4c0051bad045e6e58df304d206240c9878321861f4c08b81af003a1ec20d7c11704d206240c98783218605fc42e86290b6e16542d3849508ee129c859411784d2062408b8dfd002a09a40c488cd04d600140d78253095e375c19b8e12835f062413481930ef61f140e688cd10ba18bc57e411783261dec3e290890f061f4c85e81cd022e0f6c2c789130b8a171c388862f18ce06ba0c4c18904d3372c703859d02ce37920c4c1891b95)))) (q (q (ReplayFast.packedGroup 6 0x279402180090b66085c02481eb127e040a024c05b023a03ec21682771035010e01f82550013064408e804113ca03ec04b90a10011010602d816d023900fe0658097007e0e0c813403f847a04740658097007e00d42d98165214219dc0638041036607bc59880ab0706010c4598887204a1bbc80c81d11e71010e1c18049016e3a041e580431c6901261c18e031bfe37ec6da86ef008707444824041823a00fc2d9803502ca4284063823d019619dc1c18097008228fc021892d111a150c51d8921079602dc3e38e030cae24a201fc11d00b605cc11e811d00920d3c111837104760b040f9803304be428401f4049823a025c0208383008607842c985ab0ace03ec0f280c711ea22340af80b71b8e073c6fd4043823a0104043867301ee23d445b80430092223422e8916847b04742d782bf032207843398671007f047404b805b080600fc07d800883c30644390811d012e0034011816513ca00241eb4191823a016c0b9417d8146100a0b2c429143104761bf8383012e3f6a087c4cf0209032e02d8403006610a40658497012e016c087881b13ca4284004854307ce10e2087c429085a125c02d88130596183421c80cb1606043c0ba8543165e0782087c37f012e0e0c41d8f9d18ea134c02d84050d5a01047b4810f1232247c0fa89270a3a0bb436481650886424c49688d9053218fa087c05b16062cbc08e84f709f2043c260823d03d1047624b810105262f8440086f28197016c5818497012e100c20287ff085210b4484821b09e2032c59780330596183408e8c75098230b411a411d885a10a413b40cb812e125c02d84030ffe10a421680410436245c202890909e224a4019837f07060b2c065811d04ee3f6208ec0410b7216fc493831511e9025e02d8575023a0644210805b172a025c1bf80411fe23b4c7f5840508e613ec7f7817d05da06dc34842a386d6088a0fdc4f701ff07ec07f42478c3a12dc2838478818b009c062419180b610142808403032203142ad413d85de095a062c0c5092a04f41d4419186fe0e040138fd080830644020805b048e100c24a822187520ebc2278220848f009c0204227885625120c8c191099905b6216816c83230104013805b023a10a4216827705720ea20b6c02708520efc0b4c2770751057e72481cf1d010316013849511320eba04bc0c5012d01062ad805b184208340ba804106fe3db41098e6c80830104106805b06fe0e0c1c08fd31fba05b4286850f184204742148353096a07d458c816502be06447d1415f86fe0e0c7ee83811fa6093c18283472139047602d8402812b13bc27489c4808301041c0900881271c6c1d540458a021242020c05b00820f9c28d8581041a024c08e8169012a01142a18c2103ca130427884030752008c0044041823a0254049815f044e091c1518595073a010415cc3c3001d0a8e0af82a30eaa151a151c11d02be024c04a8227048e0dec1f2805b02d205cc2b3839e848f016c1e08402844f016c0b4851b0a8607942608227074e0eac00683d507a216bc351842d08521262113c5930df1057e08e809502be05b602d8404808b021c049816909820114267892a82bf133c0af404580b6146c0438849012605a41c186731f0a073c47b88b5008a1dc4443415f812605a402d803302da0f940af863282db1544043805b098230642d083a701f612620b4c3832031057e1ce800e823b047424a805b1665031624483e7074e0ea4006893c812f03ec3408353085a0fb204ac09301f61832049c05b0b3a0fa42d583a70756003450a89e5184a021c0558451116219ba048c03112710186015839480b7031403082cf02be079c4e2805b02da2eac22c848b06a501d601783d080b70b3c062815f03ce141c4e283210c4a05b402d806106fe0e0403a8e67079e149c2d588cb03ea0a8c0f88e6b048e130203ac09302be031403082cf0db230a40f38507138a0c843128383070202544aa88e1128e15240b483410122135c44d845912ca0d4c486821509e2089c45c895d0e1e0b5c259880707720c1c18b807511910256049815f018a018416786d91852079c28389c50642025404b845911ca23741a984f111de0ae41fc88ec857310ec26b837f070217d42dc842706520f8a049c15f018a018416786d91852079c28389c5064205b453c805b06fe0e0c1c0891d1242236448b854909ae10ec15c8093111a11641a984f1125212cc402865307c616e41fc892685730dfc1c08e671cea149c73786e91ce61bbc496415f82da018406282cf14f21b6402d837f0702057c15c81f5163207c4182896517ca0d1c198891d124224b446c8915111a19740498e730b0e399a198c0c500c2016c0b6815f05720dfc16786d914f207d458c8305068e07c44b283810662226c4708091212a399a198c061059e29e436c805b02da057c15c837f03ea2c641828be503e2259404a8247066239ba04ac097012a2212198c5fb0bea25e215cc15f02da01840fa8165080d057e0b68061016605b403082cf14f21b640af86c4836f189433c41b588b221f20b6c16d06fe016c2a2416d80c203141678a7900b60dfc203850710f605b42c0845508ae116420b83cf07a2149c2d5802f036e2a8435484c11fce39ac6f180b7036905b616780c500c205b41bd802f0b2e16ac1e890f108ed05b616780c500c2101c1a9816d079e) (ReplayFast.packedGroup 6 0x1e9413983a50f95117602a80190bb21d6c2ce8bf71f8d11361f88e6d07e2113422e8de3066e0fe222ec019070211465258057081e3f9a226c3f110760b3c6e7806d066e0ec41e68deb022f045c5fb444b8b0a3f6a224c2c90eed110e6fd850d21a910f664089cf15c1031e20a85310a1a031a1f8c06d06cb00741ee87950f550cce02a80571b25062600e8a5280db01b44a0836481f324440f8406d86ca03e40d281890de200bc610842f0ea20e342d584fb00da0ccc0e9845508b20f44057820d094e1cc20e9c38d076a107c610406d86ca06243a884fb1842102437885ab0b5e165c2c9838d076a10bc017844501f200740368449014a05c422c83d1015e129c232847d03a6202422181131539074e19686c703e506260c48365088a10e421f843d066e3fac0e5839f1cd9062621e8365107603e400a880d03a60fc42d790fb084e01540c443f187e201546c681b31b310fc61f48e5b053a3a3a0e9c05707f206743d2844b0b5e0fc420781cb1f7a40d413f81d304a227721f8c82507e1112e02b840f1f7a0f3481b443d81f210f422180551b29110e00e8426887b007402b8427833a1eaa1f8c3f1003237921f8c3f91fc90e7e02b839e860f0ea427d830687db008c20d83e709360ea2045c59d0c8e1d54045438d8ea214241da842f184200bc317818307a10d9600a838d0e720d942218426871b0d941c643ab8eba062a1b2c36501f20fb441d844b075610f4011841b0b3a0fc2225c83b075603547e88a5b15a6111a1d5ca4920150356011841b168210142ce80d50755111e0058cda887b3ebc52d8fd087db0d9452480f910760fb430d88371fa23ebc52d900a87db20ec07c844307d90d9600a836487e3228c2028813075614241f880a486cb0d9421e844380aa37ca21ec0f910760fb42d4842787d240021f6c19d1f5e2534806436590760d9208ec59317e2008c08e4365802a1ce41b2838da0020fe473d4365871a004400e8fd10b260d921c6c5a9071a3ec480881b38532072c0d943cd80ae0a721c6c739088639ea1b2cbf1023b106c38d40f9823a1614291883b0b5616bc1e6801501f230841c6836508790e367da83479f720d1c72c40f981f237fc213901881f311141f6843d07f20d9407c83b5088e060c1c64447884e378207cc1a503ca03e21b2c3f9084e364207cc385039a3a0c445842f076a01d420f858108ae0d942b180f9088e0a64812444795be2b6c2f88ae2888b10b4405443d9bf6407421dc05505390fb67da843b1ba50f362d585930ace0fb420183cd0d0616ac2c9856707da308480b83f91d050d1e02b834687db0fb400e8fda87db102480b8fdb072b2ecc3e98a4a853b0b244a6411d87da04742c283951ffa1bc48718a49087a11142218e871b2209cc02a829c888b3964221c057081d0e562c2811d1ffa0e5421ec80d0b110e563788e83000a0b3e00c83810f5504761f685851ffa1bc408e859921f6438c30a83951d1239641678e86872b43ec87185990c2a084c21e8b7f072a1e0a21ed01d1f6a406c14c8c2f2122277208ec6f1023a3a0a21dc019084f01541f4411d92820472207c01503960e7e1cf8b5c823b084c02b8595023a2dfc1988782823b015c37881131bf6006441d8fb5023a0a4c14c8033203a043e5a7810e87db0fb452485851ffe1bc48148e8500ae20ec7dc827305390fb61f6840f0de21614742801507f1103e2c28ffe87f3015c1f443ed8b0a40621f4c2c914950f9601689388733084c1cc43e3874e2fba15cc21705710e961d2833a87af12bc22343d580320c521e9c031041d06f60de821f0b92280c30281f0879f09cc00a833110dd0f2e0fb82a6879309cc1e0c309061a41fc3bc886c877f0a4c19443b980320e021d7c9230ef20c321d3d05b05990e8683782f0873f0b243c1400980121a521cec0090be50e56004895884ff002413f43938012215a04dc00901350e2e00486e08707002429d41d38012074a001c00900050e06004853286ff0024372437780121caa1a7c009093d0d1e0048b1286830024530433d8012117a19dc00907150cd6004863a81b7002406d432780120c9a198c0090c690c6e004831a8633002418c431180120c42187c009061d0c36004830c8613002418442f180120bc2172c00905c90b7e00482de859b002416642c980120b22005c00900150a9e00482a6865300245e243218012428a18bc015062b002419e416589920592185c82d0c010c1e23e833485af128c51a429d80120a72167c2730f090b2e0048820850f0f8414342b983d624fc12fc0fd1776040a05cc5b10171083e30f820e84ab002418682f100b61de43e2847d14a2163a11ec4af10c908e62d28613051e128c34f825c807700a42d28c9f0075086e25783df167242ca0f7c28505621f920f3c029094603a201dc0290b4a1c2401d8ae0832712bc0c941e1895e1dfa0d9ca81169506461ee823882db18740b4c59f1371059618581e682bf166c30b8598823b00243218c1081ef138c43385f88197166c03440c78c42107c24984890c222b32055c3df07c2377a04bc0091561021e227821a80b700245aa40078c3a11e400388f080930f7c51885f880870024318830880830a6453f904e807f19ec54286848013025c1c083831ffa016c610805b0806016c08e80fb085a002400683c302d10026020803f023a)) (q (ReplayFast.packedGroup 6 0x3aac0b88b83021e05c401e803f1b4204741b28da2823b00741f88c211b4e10241ca403f807e017601e83651da500fe00c8171007a062402e8655007e3b3c08e8edd1276292c52d81cd105621c43a087b908fe014414085c680bb00f40b88019031206540b8875109f63084017842f003201740d981cd030e1ddc5ac846b094e0f4422a81d2836700f4776405d82e23084204803d00323bb40e68ed317660f8414387cd00ba2ea20cac11d1dba3b8c14c819483130fc4767811d14b63b844ef81b31dc505c60878171007a36a20b8c10f007a05c40298e28824700cc49c411d90763b0a087c51306061df435c8139065a0564392404780a6002a01ec0470e7200f2034c29906fd011e023801120d200f2023c03d1706011c1a3812300da01a4087811d1b6236dc1ed879505be1e0c41485f9065e17bc6dd411d807a01b402a831b0e7e0b243c185d90fc207e47a0410f808e01b45fb89df021e01546d883010d65043e2db806d0bb23c7c66d8aa680d336fc79180550311011e01e86bb007a01b4023838d1e55011e01e834700da011c01f8f2a808f01b402386f118420fc420480691e4636fc1fc845c80d3308420483f100da01a414e80551b6e2ff44a64069887636c2023cdb308763cc201fc5af0de100f6034810f007a011c20d8b41080a108427d8b992152129c036841b023a20945a080d500223d341d881a5007d0cde0098d88808f00f403680131b7100f6087806907620d1c03681a5008e035408e802308362d044128405084213ec5cc90a9094e00f471f803f8c3600fa01ec057066a00f2023c34700d2043c0368e3900da11941ab861b106e0c6439e819d0f06011c7a181cf066d0d5e036829d008e3d4219bc52907be1e5a023c3110e9a1094023839e821f01a4087806d002e3c7a087c06d1c7201b402b810f06ae3c82087c057068a1e0c0874263802e0cda0e5c3790a71043e188874d16ba1094023c2130a72011c04e4069868e01a4087806d1e56060e1f68588821f01b4089810f0022060c07d8445018e15e413b87da818f11140634183802636ca087c06d08ca043c6dd8e3b07020a74239859d0b422a241498f2d04c63d42087c06d08ca0674795829d088a2a24019810f1c7e1c541f381830871043e14e83110e9a01b4109839f001e043c30d85af0b32250c1d18438821f36fc35780b7142a108404e406980da043c0348e311e32162479081cb06ef004439041cb834a0e7c40688d480d3005c087806900da2504796406980da01a402b8e3880d30d1c0e58068821f0d1c036845f1e3236c419b806d1c623c84089837705260a6479180330c3616bc087445f802e117a239cf2d1ea211b62d790fa88bf01b4232834708be01b4005829d08da186c7a8446d88da336c59d4471839e254a236c5991e5a16bc7a8445f868e01b4232845f00d301a4007446580aa015c6c4406980da06743c1829d00d2186c0198f3088bf01b422f8d8900ae072a22fc06d02261bfc0e5c00d068e01b40ce831900160a743c1906f0ff601a42cb861b0c2a3cc455d8f5280d3002c22f81cb00d1117e49b8e3880d31664034845d8f263ca2034c06917ee3cc2228c8c3089b2d6486184af0f8107e60e783df21662ad402884a70526041c0fc444b802636fa213c3dd0f290fe602a828687e316ac3784357802e06221a3c06d10763c4a0e5ccdb0421031e21f84388117009c045406d818e1ce4036418987ba0acc1bc8c8a822f045c20184070a1215fa08bc431044e15fc409406d8b0a01b203bc07701f101b60e58117018e01b400a834706ae3a040c48a4b1cd2430c5a084210e9d0d1e06a834706ca39a21a3c5b700ae0f341b283a51fc22a545fb41cb822e031c036858510760d1c7da801503950d1e2c2883b01aa109a0e5c9fd068d045e063801f20d2031c03681cb07e2005408b403f880a142421a858108a600fc0408be50d920804853411786ca007c1fc8e6d08362d04202842109f61eac8618b59022d0fe602b844b07f20e9408e8825205d0fc600a80c701aa01b41b283571cd9072e063806d07e2005441d801f089a11443f087fb0396106c5a08405084213ec08b445192760d4472d444d81aa39541abc3570f55112e1ab845083973e7c1fc8e54807b14e43fd803c822f2fd401ec3d90079031e03680c70396045c5c1858506ca378208bc0c7170601b406381cb0d76112c091844d022e11740e68a4b12761d044158a3920d212a41ef805110b21dcc2e38923050111761b28de2822f0ec408b444d86ca37aa225c83b17060d946e74123853a1d6c2578299129a1e9c6008b590245072e0638b83039601b41b2844a884f0d947ce440f829a04020e5c0550032109a063c06d107611340e580c7081d110e6fd86210885103e2078d93002a07341f48a4b1276430c415830d07be2fd42e285ed177d103e00a805707d2103c70441cb80aa05c600c82c90f55031e22e859d17ee05c46c68d99018e36440e587c282e311742ce8bf700ae05c422f8015053a031c701445f818e374a0b8c05708ba16745fb845f002a16745fb829d074a05c470d445f9bba1d6c00a835088bb015400c859d17ee11740638fb7053a0e940b8902a818f14343108575018e11e222ec055003217643ad845d074a00642ce8bf7208605c601384a305ae15f439d83d902e22f9c29c43a58592) (q (ReplayFast.packedGroup 6 0x4400783371d4e3ac401889911d3d0cde008800f006200448348a2709aa0cdc22583ff1e7e0d6c77e43ff88a2112a08fc3ff023e3a9a260c35b1c69047e79e8f3f049e147477e835b053204d471a88550982047a28ec031214236d428e80531c6a13d614d8157085613d228ec2811e7d0ffe1ff8eab004e024483484d50a3a264471f80531b7d147671680531b5d1436226894d1e0113e6226839289eb174c20643ff80160ffc51c44f1807a307477c43bb802e0f74166905b07762c2c1d0435b985e0d6c1cc44ef884a1632200c5dd08010e3e1ee838e84fb143c0a089b70266207c2bf8b94835709f40d542c7884a0b1a1fac3f5125d13b65378b030842102430544eb8056055c57690d289bb13ac26e8f2289d73c6c2578f2289d30a4c4304413802602dc209831a80870bbc27f804289cf089c405438b8b420e2a1ccc4250731136e2128b2289ab106c26c8b4089331aac5ba857110f511560e7821a87ef0fdc06c443d854a01ca208c7fb08790f5e6d88f2300aa0f5a1ffc4af1e990fde1d58ef71e0617a441d8f08875700f4513438b89462e02110c3dd04410d261ef81cf00261e5c5fa429f892a009c49c8831008a1e242838b4108061e74382843e848f0d4c2458246844b0b7c86187d31235088600b879481b303647a0417b884a015c29c40d99e260364780809502f63cb423083df04423c8424c838e8443073c1ef8ead044241a4448801110b236ec02a831a844338ec03d8dbb08362d0401190a1080a024c0ec8553029208c20bdcf2b1e0205ec16f90c30fa61d3c210840308120cbc78f417b9706012471c40d99e023c4c06c8f4082cb2c9403040d981de083425b4095812a3c0406c84551e2503667938f0f1e6a0f7c0e789991e7a09ec1c586191e75025678080951e1a3cb47938165044a036479841658c4a3a9479681651e3208947988221036e0bcc0bd83ab08161352110cdb3002e0882112c03d08223cca110c3491d4905960d781651b6506be20d8023092a08845a040959e6e3c0404a8f1282cb01540098314812b059404a89388353073c1ff4165812a05947568f431e420f6c0078011035201548b18dba82cb02540b28f1d001e00441ee829f035e0e820b2c03d1e9e00f40f283f702ca08941ef8f4d039e1bbc57c409580563d2401e80951e8e38dc212821301b603647a24095807a079406c822507be073c26d8af9012a1c7c58284e3884a38e21fcc42507f1136e0248e410dde38fa26bc3dd002e0e3a26ac20103e10e3e3ca82de83530c64233906f094e06a41c744d3927e0afc47480b8899b16dc10844c783f63e0a262c3310f4a275419d44c1894e0b7223bc40b03e90e0e23b80e88007000c57b838288ef220407143d18b6621d21bdc87700e50de63d38afa83f7131c0fd802f085e0dec61083d10b2e0de423b42dd8cd2434c160c2dd17c20b0225dc01d003636ba25bc1cf012d12d60108a468693015418a42a383e207cc1a482a30d9510a60298314882306dc208808487d710a41f589a8844b2b2411286e888ab143c042441185da13ec19343ff842617a404b408d811e023406d41fb8e42003426381fb0b2e0d742f584770a0e03fc279841106a60ffc22a83d086eb05d425a817683f7003426389070cca1e1c21683750a1e07ec1a944b5841a108406d44b394660c32258c1d107c21cb224fc50f1425121600b84848933005c79044979df200646e2449380263682248c01700263712246c017002a3c2a238c01508e10cde00a83368913004c6ea44858026373a23cc013002e37b223ac013002e37aa239c20501f21c9a238c0171df109360d0824d0345117e2cf85a51fd10e861d0838e88bb0a2c292443397d60b7a1fcc21301b509560e883e104a90abe15782de85a716a416943ed920e1f3a180c613060101ee029807a87d3006c23843d3804a03a21d5c2f3129d0e8e1b08590873f0b9c32d43758d820dd21cac01b19790c4e20a831282a708740a941198a6e04621bcc4ef08650d961b5872886af154433a41d9801a0762107c5b1041d011620c8044868f16bc4a1432f802e2eca196c5b107a505ee30f817a861705fc01e4155802e0552180c59f173909762d1825c850f0e947b7428185920e4a0fcc0131b69074e39e8318839b11f42c141b384e60eaa0cac20d012d062600f85e5032e062427d835516ce258423e89fe831306c456e85e483070c0c3be8cc70d7104d685e87a70c1104765128072822f0a4c15682bd0de6080403940a9884a084c185403d8b0a00f203dc013016e0f7c0e7806d975a0c62024c213084a012201fc013079900f601e8f37007e01ec2c2806d007a3b9a03dc513160629bc03d810e807f161401e806d007e069408b8ee6807f043c036803d007e16146d28e270032014c1d2829d07d23ba477589df1dc900fe036803d10761614762403d807e00f45818a6f0a26047403dc3030efa1ae4054807b026904760d281179606107428983030efa1e8c508822281432c0c39b807b0d71017675789df1d5100f601e8eab007e00f402e841b00462d04210811d0306045c24d90a1075202841ec808117ea07dc55787d6830700f401f805d023a2d0420d84050a12035401183b1084210d4229808103ee1ff4776411d83063b7a02ec03d007e017408e417197c20ab4039411d92823b7a01fc10f007a) (ReplayFast.packedGroup 6 0x10ac15d86c70a06089c060836d03820a4c41782b681c33ed43fe8faa81af28bc06b900d005a087c08181f116322e2c42580af084207dc5178747023e1ff481840d7805a087c08181f116322e2c42580af08561d1c2068359037a165c16080e107ca0aec28182272002040c10f877d21ba13ec79581f103ee2c6439c810d041631b43d680e708fa2d9c06b87f081c30b04016821f020607c458c90dd1716212c057842b081a0d6450182fd002206f42cb81f705da28bc51b874707ca0aec28186c7044e3cac80080c106da070415b826b01c2062c32487750d0e41fc12b87b71f35030615486a101820b8432542c1805a087c08181f116322e2c42580af085610842068359037a165c1f2841305771014366842316e10a96241866a84f700540ce423d895e1bb2116c3dd0397072c1594103813a08b4081403980723c9a116c02d22c613d2081c21f005a07d40de8b190205084e579904e841f0bfc33c85970de107ae1f083a0805f00bc2178751184227b4116807506ae0e5c83841ab87860c1a0b2c0530501055e0b28c1a80bb0d8402e411f823e161401c411f823e005c0ab4161813e01f20abc11f144e0e3a08fcf1f170600e41d88113053d046e22985d28227143c36c8b9518be10d42b7881f0ba22e42082c02d1406087c0de8b1906ba040e2d6830506c20d8c0f585d4807300e47a440ad86a21d6a044cbdf042d00e601c8f3680bb0dc415281aa8073017401c8089084a20ec51383e28113017401c8089107639042f4824f076202b471f89991c3e13fc2348e3d13be0cb41fb40ad907639042f484af09c238f430c867904f60bb470f84ff101d022602e883b0072289c16f90c3011210845f74089880e20ec054808902c208b202ecf3700ba00e4056829b1d5638e402b801709dd033e2128bee815b00e40568c63070a12341c740b5841a02d2056c05d007202b45138017019d03f616f8483108611a206cc4650dfe366a067c3e3084210942018407081213ec21b84691c6e277c71e40ad80ba02b406c8a2701fa109401c83850062003c0089163019d03f67208e1f06b638fa056c0ad01b303647a78f4d095e137a067c3b1019e13ec06ec405080e317c5f6843481b338b44c88e3e815b00e405680d9144e0b7c004844d1e890366018800f002202b428c87a9016a08640f682b911ae0cac09b84fb144e033e5cc8e3f085236fa05ac5190b5a0aec1b680ce815b108421284071c7e13ec257846b0fe6416c11e405d80ba3cda044d0690056100c04480ac812b17a41c7408988b201c42e9405d9e2600e406c805d007a3c0202ec095005601740898213011217a417780b5094e0efc08240b589fe044c06e90a9052610844f68104811300ac044811f016a2aa41498a890de6123c6e08207022d02d651c84a10e72370202ec0950056046c2f480b51d3e0b0419f84e100b902d60ab8143016a129c8698be1055a01cc205836f03e102d60ab814320d200440158a390e861e9c08180fd020e0f7402680b50216083a08dc089023e3acc0ab81430236129c869829317c20ab4379807308160dbe1228a668237055c0a19069002200ac51c87430f4e040c86980fd097e041c08d420f8816299a08dc38507620f7402887c9138607247a3811b1ea9040e14982ad1802102c1b74095820600ac7838f570bd2083c04a82c1894e0dfc14981050427058436e822d080d025675890690022025402a87391b7d083e0158157074e21942538105058219a2081c99109f23c2206cc0d9145e3d3206cca030762036417e829b095e0bb410f8b19145e00b451c87a71802095c149826b01820db41738103019205842ae865903f315e43c840d9843e2c640f88a0301b22f84154830500e6055c122840c81b306f42d6821f163207c45018a2f03f20304182824306c207aa04ac5d9147100e67a4809500723c2c41d8f250bd20ec41eb8e31084a083c77c80d9042616dc1e284dc841f20ec7928031041e003c26e8011041a03bc1bd43d7812a00e4785883b1e4a17a41d890690056004404e80d90b6e02a41bd83c58fd231a21bdcf251e363a8c27f916307ad02a617f815701de050c115840a813b05e435a821f056a165c0f8854f017e099204ac039012a20ec01c8f12812b02a479f85e91e1e0ec404880951dfa16746348f3d170638d406a842504260e646da883500a602dc1e2809c81530ec41bd809107ee16742d490c91dee167451382cd01522e0c717441389f62e621bdca2708a23d3219cc35f18fd0afe0bc82b504f603bc628803111be165c31c42b98a3216b41bd421793ee1b4208fcf09145e390201cc11f082600f414d82b909e23be47518593146e0afc05c80311c62085c007805700220b1c5ab8038857300f4225861b106e0a6c01e8f010b620afc19c80b900620ae2225ca2f1e0110c61ff8db488273c7c0488b8309c610c42098149829242821afc35f06d6088c58c443189c61354209cf011c7236e410983ff80a6104a1a0c0530c59047e78f811f007a0244783850d1df90cde02a800a85370284087411f823e3c9479184f91e3507e614d843109d5047e08f811301220cdc008800f144e05241ff81f88293106c5a0840503b2154c0a48514866f24e40158a27066e112c78383411c7d112e4c8831500ae38b21adc4ff05de203a19bcf3f1e7a130477e411f823e))))) (q (q (q (ReplayFast.packedGroup 6 0x84487d40d99fd6296481640ab874a0d442128585015616dc593821121f60326811875b208502ae49c822d0a523f92046c33b0dea09fa02dc42507fd0036006805b01b238cc0188f330182458c49c8db304c6059202dca7b001a38e40de8db8801b016c7d7805b001a39ea036c06d03e208644be406d83ee209c176818903e90036168800c80d7106c01c8b95053d00e620d8b4109b20522006c00d00b637ca006c00d00b600e4029808d020a3ff2006c05b015600e400a80c900a616b405b833100160c6c18c84c50e7e1d1413580e110e204ec006806b039206040e182a7041a10241b383fe80d711f402983190e8a0c6c39f80b700da012c1c38107157201aa070c3931fa503260298015011a0b5c2be840907b20a9c03681810989023600a83a5201500e6055808d00b600e46f780151bea17a408980e1062900e6055808d00b600e400c81368073039c13980391ff600dc80240398032014c18d874b0e7e0cc43d280b703a200e402581f7020e07cc0f882ed041a300404c8293029a0322073c05300321312055c05b01b2403a046c05b01b2403c07381b3026e377c6f880ab1bea296c0e885e91bee231c56280050e7a0544027808d1bf104de02982811fa6028c80140e781b2016c807801501ce37c46fa85e9118e0ebc8448df7004e21fc2d084a30afa09ac18980e9020713dc1fd40e7943610a2051c0530032040a02dc0a300b63972051ca7b0146039c02d80350b6605d40bb820d084204dc1ff8dd8826f16cc01a8177084205d4106837505060ffc6ee40e78146016c0fd8fb714f6039c00e80350b6606f46ea8dd90bd20dd40f580051bba120c0a88dda81cf00d42d984cb1b9e3e8c029817502ee02dc2f4820d08422e9c17240a381b23f2402dc0d900b6028c7484083982e020a051c0a301ce00d42d98e9706ea0a0c74a40e783f63a0c2d9803502ee10840ba820d070a3a5c1ba8661003a3a3c64d816a81473a447368035107216cc07d8035214205d40bb821d043210b474b83751d2a0d1c45584d3014a10143ff85050a5e249403989a301cd020e17784ff186a04dc600406583a201b202dc0350b6607ec06c805b00ca020c0ba8177041a10841ff91631bfd020e01a85b301060dd40de916303f60a0c7014083806a07ec0de91631c09019602d84cb01b2019404183d1006a00741f585b302ea05dc106821d04321084216821f07fe458c70b80a31b562cbc0f640a38c1e076c34e8073014a051417a80a2843f29ec1ff8e18810700d42d9817502ee083421083ff22c6379a032c065010504de274812680cb0f4400e83eb006a16cc0ba8177043a0864216813706ea087c14191631c3601945978dad03db015c17784ff033a19143d284a7073504de01a81bd22c63852032c06503b61a743d48073014a07b419580a38a0a04da041c1bd010616cc01a8177084205d410680db0506458c6f540838b6600d40bb8175014608646f6880d057215dc103808303e5087e2f48053158901b6029806c80b7132c06c805a82d717a401a85b305be0b941e08abd17d209b4137848108fe17f42ff87110c0502f602983d480b7016c0de803522c607ec6fe405b806a016c8b18015043d016e01a9163002a05d410685b3006a05dc21083ff054a381c01a8175041a16cc0bb842107fe00541f081d10552016c16f830d078212043a087d30ef209bc027832f10c602f40b542a982ea08342d9803502ee10841ff85e91c290a9601a9163006a16cc6f682a50bd20f22152c0350b6600146f68de902a20dd46f5421f806a16cc7078cd102ea05dc05b8311041a10845d341d388120cba036c0b700d906ce00e80191bbd057e29884a4822b144c5818cd9026d036606c8faf01b2132c72e80350b6605dc0ba81150cc22f7c0ba82190b6600d40e98176822b07ec7db829b088a05d459781151d42015c0af4115822a0a6c2228175165e06ca08ac48d053604542d3846c822b04547cf8fbf1d8e0cf466d4115888a05d459781151d963b041528ecc822b16cc01a8177084205d410c821d041a045435888db00e5045602b821f07fe0cc418a8dd9022a377210fc3ff1bb5085e02980e180ae368a06cc0e11e5638e426580350b6607ec14d844502ea05dc0078b2f041a108400f80d90862057e01a800f003e00442d98177084205d410683ff001636c466d81b31b7904162d6815e81c300c449c858501c2085c082821f006a458c6c78263088a05d414d8b2f1b4206cc02b83a51bd1087e1e8803522c611140ba829b165e06cc7084105806a458c6c8844502ea0a6c5978da500ae04140d98e00842f0b446f941d3901a0ae421c890905ee085a070c58501c2074c0de8e6c83a711140ba829b165e06f40e981b31d25074e1e88e82837b16cc01a8177084205d410683fe83672c9c0ba8219043a16cc01a817711b60fb403984bd05ee1b8c484813e827711f407580e90276041c03583870099041601a85b3079d03860708fd08207074c1ca40e19cf6006402983a500a600648058b2706361cfc1ca900081af1a5c5fa40c1823e3cb2057c02d0b0a0412016cb5f005900e62248862805b087c08190dd1716035c01c81f103ee2c643a3802d10961034057835908420f94070821f171600440f881f714060bb40d99023043e2e2c00881bd0b2e07c40fb8a0305fa28bc51b8747005a) (ReplayFast.packedGroup 6 0x41e2d28027020d04de318878a824f1694013854d050a041e08380cc824b22b413340d781ae02fa08cc5a510f2009c14281a303fe153406684b5073e0ac40394109804e41c2083c39f049902fe41f8249017e090c40c41058a160bec09c40e783ea07fc06dc2fb00e5035e251857d04922c7c14785db02321932017c1fb005d033e00b8492819312ec24b40bf851e079a05dc01f13fd00de0bf8036815f02bc00640b783be1172016c02d001901ae71c800d1e0200f4035409b8046428420d8b4103561012036c409079501ae027811f1e56289c16f803322c6098c1c08db8809f048c036404d8532063c43587a10fe61f740358462809728e4253829306321cf4188874d016e012c1d9804d009d026604988970759013602681a7020e103c04c404b8526014c00983190e7a02dc1ff809b034e0534651804a816b009c20a841904ee1cec05240ad8ba20a7a046c1fb00db047c7954031802e08b2006c00d057e00c415a817900da165c33c8265011a07c405f81c080db0ad401881c7038a097c49f817900d9024602a8e22811b0ad4018815305c6097a041c217062901b60a9876a801b003401b811e80d72144176823c80cb002c3f083db1866119c7dc84af1f99017e02b80531b41016e02b805a80a3002c0364037802a003402880651cbe00dc0488ae51caa017c537808d160501960068037010601940488051001a033c055806b084a0e3c7d1406b81560ec416f90c317de0ef406b8f9d095e16b40358fa680cb02440288037001a03840418fb700ca10947e14065815601941d882df061a430c3bc80d7017214640e48b6f0f5102ae7e485e91f8501967e38b230fae41bc032406d8fc21042028c06d00a23a42036c091019e01440068817071e39b2028c06d00a2127c01b4051819e0142035c6990b36184c1de8bf5094e0f641698ab708010146036800d00a20c5402980ad016a277c16f84270156380c0358fe08157041405d806b1fba109405540bb8122378205ac2df00a6430c3a08427019202ea056c053015a277c16f844d084e0b440488dea815b014c31482df21861d042268427019202b40a882d1152d02ae05a80da80a3003403680ab00a6039c02841059fc601ac70240e7943a039c1688e0e81cf277c2f48e1500d641147f8851109b60f7427d87d7080a41bc58e4051801a00dc028806c817737ec0358fd8815b38340358fe880a302ac31480bb205a287405681f70f5207cc1618051207e16c4309869b055501460fb81f305da0f7c0e8844d0eb612bc0c987a510521d0c12986df0e1e1a3460085c500a209bc14b810904661db205dc4250bd240cc02981d107be02b45fa81f70fae1f743d481f30e7a42243e2907f05860bb4027805110fe17142e38c0102de02ec272826f0e2207f43c7911b10b6448c14b8692815702ac4ef8a1d00161d6c11680e701223fd2073c5e9208902ae50e800b0c521d6c055821102a240ec2f49036819f0a6c01b40c983a20f7c047c04f011e2fd2056c7fd10c607441ef808f0fed02ae18d905b068a20a4055406d806e0034041806c811b10842048bf305a9020e1d8811280db024401b800d00da03840418aeb011a336c74280951d15023673a80ad1cdd020e0468e9880db0414073806d14b62bac50e830c80db02447ed800d006e02440738105010609cc57583a50ff601b2041c083034a032457583a50fc2014c0678dfe81930f74139822f0192120c0c88ce303a21f543e884a90f4e1f7c3e5827513b9020e0418aeb074a014c0568de68107020c6f64105801a024407382d11fda041470e80951c2d0416029822c81cf00dc070c10f1606107453785130d620c0c3d186eb027d02b62f4830c8107014c1d24037810600dc048848c800f091c00340659f4203247e2405b80a6367a01bc0831d9200dc02d405f812a399202dc0831cb900de00680830762016c01b8065020a1a5c1a8817b00bd019601b800d010618a41a8806502a2084452c8fa080bf3e8c52c8fbc806f020c006803700be01967db80ad1f8d016e02d8083001a0a7c02b822d1f41016e006808300b6015c03283510fc2038466d8fa081c33e940678fca80cb08b47ce405b801a020c01382d11bae01947dd859d0126102415381f703e23f0c106805a80cb0f7c03240d986a2336a055c3df03a22b8405540c989061da2055c3df0b8e0fcc1ce40838062020a046ce71012a3a72041c015001a020c0468e2900a6458c6d4408d815624e4046822d1da9023649c80c9084a0e9429c852907ba3b6c7688b271dad020e041805500ae458c6ca4083811a003406c8083053e0a041168e6e81070a04742827b061e1e943b0808281b30d441d287e101b20a7c064822d1fe617dc08284a721663f9a06cc3450f4a04f413683a5034a032449c80d9045a3f7206cc2ef068a1e94600830f0ec20d443fd8c2709fe30d43ad84a9024a049c290814f05421ed439a822d090d03261a28392811b003404680ab927208b4736408d801a023482083a506a205ec16384a7015624e42fb83dd1fed02ae21283a5127214a410887e117de3fdc7f181510eb63fe2046c585074a02342d885ad01560d4449c822d1fba1d6c7fa40ab86a210940bd83d901561f842948bef1fd21d6c7ec40ab8afa0322046c585068a1e941d28351011a02ac49c80d90b6e2c9c345875b208e)) (q (ReplayFast.packedGroup 6 0x168c0128039034a016c10280f901023f1472e8fbb1f861024241863d22b630ca032c05709060d0a02dc05b00363f1472e80d91d91016e6c68d9f1bb6121406c403b804a00e40d28b630122024c023805f16c602440d280391f5e039401c803b1cba375c7dd805b00360192048c02500be003c12d81ff16c6011c01c80b70ebe214c01d81f5041a024430a8249051e204436a81c90b9a13ec0d6864f039a1e0a048cfaf1f8a39746eb813b1d91017e02380391f41013e7cd8e551b9e0d247cf404d80be02446c74049839e0f840aa4047911e011c0248ffc808f01240278025007206940238bb50125011e0268025034a011c10281f10d7241a410680b5166e0a4c14c811d01ee404a05ad0051dba39e424180171505011e0268025201637cc241801b20d221c40238e7a812702d4124404d80723f42024c04d01ae01240e78025204241a40498e82816b213c0f480b5073d035e024804f202d013602480391fb50126027804d009102d61818114809b0694124883f03fe2ed4012803920d200ec1cf81e88093013c0248025022e049402680d720d23a6c00b80b481af0094092804d020e08140f8820d002e035c2fc4125932240c208bc049007226447f74111932201ec6f54049809e044401281a520d201243588117023903de24180f6823b08140f886b906fa009409281368093009408e90690091039643c8b630c3600940724049802e012405a8e928093005c024807b016a385a08ec025023a41a409382050d72005c7468eed00ae08b209dc01b01b1049e0129069002e1c7411683331dd904760128b6320d2005c746822d00a6381a088c04f022200940d2811d20d2049438e81270d6208141be811703e204de59f891108e6088c04083650afe034425f8100824f009483480391cda012403d8de6823b186c0278025007206945b1887920d2039601d80e50162042c126411180723f92066c013001502d624183db0955024e0a48c32809b21ac02687e10b2a0de2027c59f016e024c30a883f04920a3c0ff875f03921f940278be503ea166436a820d0b9a229427d81ad08fa1e0c5ac8b671ff9013e05b859f10f22d8c049883f03fe1d7c23b828f0492072401c804f0c2a00940fa820d016a04440d640bf84b2025a05ac0bf161a1e0442880b51fba39a41628de08127167c43c8b63016e00e4049809900e60bf45fc80cd03ea083401d8fd1201a0a646f9904f0f0642f47fe81198036336c1c0848f1c55033605b859f10f202640398bf905fa024c01c81f5041a00ec06681030532413c088c2210f05040e2cf8b63007211d48128e952086036477940d7884e1e0a066c039019a26447ed40cd80723fba05fce731bd60b147fa40b585321c24257847d0cc5013e12481dd051e02dc2cf86150b521a7c34c849d04d201cc37e88450cfa13441fa403b8a262c0c5378c5f086a15842b78b90807300e4185803b113e1694027403b807600e4185804e80a302d4063403b8246014401d803901ae3eba05ac02709362722028c123004e41a401c8713007606940288173030a044420481f7201a25343a48df30026175c05a829c80df0dfc166829920a6401c73e8937202101460d2803900a216942368bf700de02fc066406f82e6106420a8185023207fc13b878d02060f4c145806f0ebe07d208cc57109cd00ee5c1803a812721e405b809908160472028c61500a2024a01dc03b00720694088c513030502fe5818415024a10d4537409389460972028c5a500a100ee01c830b00d616945b1803a80a3128c2be8249051e2c3a01dc039061601ac013803b0126035c2d281a5017e03340288e591cc2044472d405180b6014402481cf1f9a3f2c10d8fb88077046401d8e9513223a0a01dc039061601ac0498119024e00ec03d8dfc807700e4185806b0076041a093c18503ee05cc20482a7088600ec70641258c3615bc28486fb1599046601c830b00d6069404980cd8472186c2d2802702e606140dc84150d6e0394066824d05d20b6c125867f0df609da072c28b01c9044622a8e6280a33ed47e0848900a1041e03d8e1281cb03940cf884f03d103960ff88530ebe2b2a06fc4a70201035e3118124812700e4185806b0b4a21e405b81730832061404981ff10a614243af8bdc80870da43ce814b05c603aa01cc0ad034a00e406b802720d2010a04cc1ff03ba2caa021c039008605cc20d818503ee10240a8809901be048c09b40df9b2a381c0d48e0e813300e40b9818503fe10540dc85a510f2009c1d881070232026421a843f04ee13dc203811107a60394039812d02562f8406f411990f20414285815b00e604e4145810b109a0402083c039004e05cc20d8043034a06141d8812703fe10640dc85a510f2052c083828b10a601cc5f0814d0936078a021c039030a07fc0fb8173083610242d28879016e046409d807300863a0c1538dfc808705440a78042826f0a9c73d4043820a04dc021410582ba041209bc2a71d26397471482ef09fe04da021c163020a010a0a8ce15054e3a5a021ce111b52010c6eb414f84e20a9c40e4039804e41a401c414d8d5619fc31385b50b3100e60278039059620741678270816b01547124093804e167405a80928293418c5ae414580de07c209fd07107f504ee05a851b10360fbc13b40df826204e406f80d106e60402092c2850249) (q (ReplayFast.packedGroup 6 0x377c01f8ece80f72d8c01d802500720c3485e87a700f60cd453a847480f73b6c76a83f91db1004e020805f00260694012824d04d601ec01d8003008207ec40e830d05be1e9c1108e25027a39fa03dc04100f6017e5d7805e80f7025c5b18013034a00941268041000621e401d86cf03fe214c0398be1012a034403d40978082000c00981fb09ae0c343a18b63002e0cd476e83e91b45025626487ef0aca19fa009c0130082025401d881c812b00ec00181fb09ae389473f82ef064205b473e40418082000a009c003002605b402080f700f7005c037c00303f640341e68ede808307ec0894013816e21e404c807309ae010400181fb0025010600182fb02b2143c09c4013861a3b7c00b83348007009403d8041007600e40d280030b3e016c0098fda80b7081460a916300ca07c436581610129004e3df8003008205fc548805b007201340bf803b0b3e2a442d185950b2606944478e6d1bca004c1c0829d0f4a025c066806e812f09ac0cc86da80b7009439080030072010401d80dd09f6012c02d406f88be0444806405b86fe0a4c16f8b59061a04d423584a70b3e16542c9803b0072037428587030d0a117c03781111ce5000e5b1802520d2223c0018039008200ec025cfeb0bd23fc2001c0390082000c026805b0076000c43c86cf0072010402680a504d6011e18683150f4e11e409e80ce8007000c01c80411fb5000e012803900823e8439080390076010401280131cda3794029800b00060a740d2800f04b6025c023804b2019004e0098de4812f014c43c802500720c6c005800320a61fec14980b1034207240d6820d012e042c07480e301be0e0a058c025001e096c0ff8879051601cc04b80dd02b2035c1d14041804a010403dc28500c61534049859504ce0994024c2f301e602c2020c041040a012401d81a500f62d8c0204049804a00e40208205176a02540a0856b009202fc84d80e309e6057a020c0250e4200948348040817f06641458144808300ec0208a1d002e0b7c05f83810185037e29a8581046a0f1c09584048187005c1c78dee817f0e3c73b4093804a0a14031809280f7167c03d4041911e00940208285017e018e25a82050b2a018a05fc041050a153401280bf0b2a099c17c82f30162255c1b28072817f0104049c54d03de017e012828b073e0682024c205004a05040618879175e1702020c02520d200ec0d2805f0b3e0104024820500f7019436740498082017c2cf85a3012600ec01c807b01be0122020c041012b081411f404180820254024c05f0b3e024c7d7802520024034024894c812b017c2cf85a3012600e403dc07b1f8e07847e2407b932211d435984831c3640e403d8e9a80830a2c1468097041a09ac049803b012a0104806409581e2135a02fc8790076009401c809500be12d40d180a5804a02c408680bf18da029442f909a814b31b484d87ff19ee15cc2a9823680bf00ec049828f0c4e02542cc8b63014a005c80680e51d86395c02b805e81cb04d44a68069023209c2052c28f012600ec01c81a50b6a029424280f1071d02964c88102812b02540d28025034606841218039017e02941b082e70446038c09681f4814b00940d081c910f2025c0528194812b21e4049826b0516025404b900d041a01060208fae812b2d8c01d803901ca121404a838e81cb024c5b1803b0072264404a8475071d037e14681990d9d02d618e80b5060902fe203840518be0f1c2b78434816b0d345ba4093804a41a404940b3860a0d2c059811b14cd025e07381f0812700e40d28093012e164c2ca85a30b3e009405f83650169036608580b0819b00941b280b506c20da40858305182a02c205fc2ad021603a44238382816b07a40cd820310a601cc15e8b74812f024c01d81a5096a011c04b881d04e2039400d80531436111c80a40a5804a06840e484b500761f9417d881d04e207d400d820d035a0e043c140978126025c25a80b4812f069401d8093008e00940d081c90072029417382db01d2038c1c18097046a083409481f4814b00940d081c90fca0bec05f409385160a3c135803b007202942c985950b3e06640f981f105da08340668293209e1e0c3c087d320fe095c0498fc4819b126446040a5804a003c146828b051e2d8c12d81ff00e62f8406f80a501ee005c73d80cd042e4004005831b19b61cfc1f48df6819b00ec06c82710ff6014c06640f796c6034601d80f0812b0a2c1468025001e096c0ff807317c22d8c0ac82fb103a09c409c81310036014c27d80d10202129c3228fc9012a3f0a052c28b051a0094007825b03fe01cc0c68b63051e09ac01d8169014a03c400b8e7b042e0b2400587a519b63ecc770813d202903c640e80e584e2014c01840df85160a34012800f04b607fc0398be116c60b7c5ac84d7002e036416482171cf503660ac82fb027204c406bc4fb01a2037c23540b5816a005c1c78e7a816b135c041c017010502962d48be1020a056417d8139026214140688101097e199c05285e308b6177a023c28f049220fc2d180250c260c040234093802e1a5c14a4065804a0dac1b4828d041229ca023c24d04ba0ba4220403b8b0a03c401d80471f6d00ee078803a80bf002c66d8fc480b7121418a403b911e0094834805f008e00ec2d1859f0e3a016c72b8fb31f5a0194761409180ae0d0a02dc71d0b3e) (ReplayFast.packedGroup 6 0x1df4181851314de2c0c05c8088806b00d4009800d00b200f201ac013001a00f401f81d706d2161401a857b0b02052c02480250516092448740498b0215cc21f8172806b00f4009800d007e0d8401a8403080e140c20f85a50b8500d6009800d212e004c006805f0b4a012401e8035009d017e009800d007a1c1c01f404f94820372024c013001a017c01e401380c2013c127804900263db4005803700d5013e01e883b009d012602480618f7e004c01e883b00163c02024c013007a20ec00580491ef2016e447806a809f004c7b04049802600f400b84ed07ba3aec0e5804f009100f601e804b97fe003201ec013185500de726817f02e606140368060802701943d5805b006e07ec001803d002500de03d80650f560054001803d143a00dc038819d00ae20740178012806f000c01e8a1d00f601943d58039009600dc40e8083034a0d7c03287ab0fa600548b18893081201dc1c8807d08fa080405d81b104d60b8c0338073041a075201bc003007a01943d58b59002610bc6109071006e01ba041c3b904e101ee03287ab00b7000c01e822100b501c677785e91de9019600183aa80c33c043898dca80bf28dc50182fd0b85016e01c804a80b300fc0eb8205037500fe2e5803e80a3000c01e403f895a0bdc3a9400d815e0274006403780e20182019c405112a100a018c9c10809002e0058031145e00da018cf61001600c42d78033007e1bc40bf805118563e4c726829b002a0e9402b8eba80a3022c7c483af1f2500fe30987648067002c01989df001600c42d786f1098e01447228015050e014c4a08dc48067002c018817f007e111414d85af0de200cc267871518c20ff407f403f806230ac00585af0de200fc02c807a807f25046e540319f22002c02f861b007e00c44ef88370b0a3e4c7b68a5b1f0500c600a8f791f1200c47b6817f00b63e4c139812080b73de427e857d021e0f6475d817b17063932018c17f053600c475d804f00aa372a01fcf790016017c30d803f13be20dc00a8064807f017c02d80270106005401382df20d20c540e8803f1c99020e186817f20d20a6c7258eb9002a0cd2032c4b304e60e3c7b7405f9ef230ac005805f002a12cc1398f93096609ac30985a1163e128c191865080bf30ac02dc0651ed9002e0bf80af0016016c7b2805f010607ec0848f5d1c86026c05e8dc281073d6c22880ad1eb9017e0bf80af00b63d640bf80af00b6002c26b8f5b05be1f4c02f8e430662014c4a08dc280bf0fc461081d31ebd016e02d812300bd01ee72680bd1b95017e005805f00b501d672880531b99017e03a827300bd01d61bb84b280bf05fc0578f9302fe02bc02f406f87e210bc6108751111613ec034cb8700e9017e16f8f6d1282372c02f83b91c99017e37883f10b26165c12a8f8880b705fc0578f91001605fc057806900b63df416f8939005639441a0842511ce373406a8f8c80b7017c7bc801505be009c259827320d202b47c3838b00b501a60bf80af001601a47b884d71ef901a6005817f015e017c0348f690b0a3dcc00a84b304e63dbc2fb806f142501a6005817f015e0c343bc801d0c8212cc0348f751ef616142fb8a131efe01be25384fb069e094419340698016019600e838e80bf11447bc405b9b8e39240298344808737140298e44801705fc057800b185616147c1400b808605fc057800b1ef2013c7b68b410836108420284fb17323e52027cc2b01423aec39c803100ae3932005c04302fe02bc0bf8c2b021e3aec7bc8dcb00320154005875b1f29010e0bf80af1ec207ec0bf80af1f0625040bf80af009e016c22286f700be0e3407d80c706be15e41f3814b0afa009c13b80eb00860a4202fc17f015e3db40bf80af1b9605fc057805f07e210bc61083b502fe07947c4841f111607441f0845715e22bd42f68f9080bf05fc057804f00ca16ac02f406594b605fc0578599099a017e7c480a31c99016e0bf80af1855013e0bf80af185605fc057804f0b2a165c87c80e100b63ad452d8ebe80b705fc05785970de20124027859521f205fc064828700a3296c7c9404f8b2a0144615404d809238840298d9c809301540b3404788061014280822680832d8c2cf8064807f0f7c8618741011d00160ab845900c1000e00180050ad20a1411480250a9a018c024403b828211ca009ca1b201d001601290690026001414583690b3e000c01d8025034a016c3cd80d8800b00e401d800501563e8400281a50076004c2cf800303f600e47d7805b090a0e3a002c03b00822074020803b0072012c01d8013034a167c02d803f000a168c2ca85930062005c03780cd03320a3405a81f2800b014c0024041807e004c0d2803b0b3e000c02d85a30b2a07ec023804105be01a41bf829309721aac3d982211cf9011e2ca8039009a0c5423c80cf05de0c841948475052612e435587b28083004c0d2803b0b3e000c02d81fb0106004c0018595077500fe009879b0005004e01f803b002602aa01fc0131cba000c00981fb00722d8c242803f061a0b343a190bd20b6013c1c78fad07d2374201fc03b002600e45b18485000607ec0b682cd05be20b47d784271f523e8c1cc8fa68027010402f803f002600e4736403f8076010401c801316c601340d28025007e0934135804b008d00fe00181fb16c600ec01c816d007e012c03d403f9faa)))) (q (q (ReplayFast.packedGroup 5 0x5cc2108011001e00ac7c480091ef100ae019859f16c610240b9800f02fe004420284fb080610847bc8b990056393400b80371b9a0f744ef88731f2500de029844700763e52000c0330002009400740018056393401b8001002e0124030801713be37247c5805309dd00060008032806f00cc01b800180022d8a01bc07900ea0aca015c7bf006500960149069006d008672682a71b95003e019817f00223d9c012800f0042017c6e2802b008618b2012c025006700cc034c06b00da04240084033849e002a000c0010081008e5a0841b080a154c230803300461ffc04382310ec500ce230817f00d1008e41d8b41083610142a9802317020ea42ce876704622f042bc813f006501160138939008a20c424a85d10a0e1e74382843f00ed01a6016806e8083005402040018e3a0002032c0af05b900c65c0841b0ffe00c2030c0611f25016e00e842f0ea2308427d840900ca01f41ec8c1700d1004602d9071004a3db402d9071002230841f884091dfe0f840324063802e027200cc019066d00d679380031ee900865b1801500032ffc0018021006a018c00080731eea000c2d18f930906025a039c03f0069000603180350006168c7c9859f1f023ae403980011f1d01ce27f808280c7008401a80030b3e1654031808f1eed018e010803500063de42ca83db00be025486183b7071100d62d280031ed9008601a85930de200040104035800616942c986f1006900861028021054500d602680348003009439080030b4a3db400180250b4a167c2d18f930b0a018c0338001009200347c040639d6e3d9c7bb8f75090641a40488e4680830094020820500c61b3a030c48300fd00d624880348077277c7c940158282007c39c80150266101c62f85610e4210d200ac73922c600ec09781f3182a07dc00a403b8a16141439c916304fa01cc0a0801f0286457c44984d50afe09e43cc810d0142040416c803b05210056051858b04d601ac03080150315028e08580ed032e0c7c10080da80e70bfc0cb8c5103ea08041038355045601ca050c1b118ca162a04ec00d1f25026e0798260801b003407e4099801a12da04bc00d086502560068224811f00341dd408b801a0c5a004c00d0011022600688c680ff003403f4083801a11a203ec00d061101ee00686c280430084031c28500c501e6006845080ef03142014071801a0c32037c00b00db047c77d4067801a0aba032c00d00f10186844800d05e1017e00682de80b30034315404f801a0b2a024c00d11d500f6006803c807f003426b403d80060b2c0354035801a0c52009c013048a2692009cc1b11122692006c03d0026003401f81d7006a) (ReplayFast.packedGroup 4 0x400784050a0213ec20185850096002c10381bf03ee06bc020847122c63e5c0fd80471146029c036800703ea0bb4038848b003e00543bc87a7031609ac3c88241042a19343128f930f960022007c01f20d20004025841d082e06bc2c2804108e20054726800f0c4a01c475d83351ec1003e25c83530c0e11ea005c01f002a458c2c281f10016051c04086cf082e021431284b906a5002e04f81b502f90006000804b1f0500267b283271ec50006000846117fe00b2000c00900d2003c00e800b00020bfc044805f0022016c00c80590662120c0268f9322c6186406584b11d71006629f8e4c8023000441d8f97001e01f4434800b05e60bfc176800900d2016423e84831f26004427f807b0dae186402e828911061944326859b0d520bac0fc4011807e3ada005c00900d2002c00786790c32018a007c0011eda0024230800f00220bfc75d4011804e20ec33c81f303ea165411d8011041600540184011864a0cac04d80e2801f003c0048069004601c400c8dca801f00240348109001e393475d80570115003e3b38c5101de083c2b38338801300947b68009007e3de2000c0011ec100260bf80110b4a00040498f60800300240008033001e16940c2802916c607dc7bc90710041003e0048001006605fc0088f78801300cc0bf84090806)) (q (ReplayFast.packedGroup 3 0x3cc47998299001e030410682130876129c0328ea48023000400180071e31003e0f881f51632004c059400b800e0004001808c801300e40004007809e00060008007008a012c7b6805f000207ec02582211ef1001e00a800122c6002c1008207001e100c0ec80070012187426487ef01a600440b881008023101428384c31685002602580010b0a007c0d78041000e01ac8b181fb001e101428385010806002c103820103ee11c400a8517086a113c03887790316061c13580091f2609cc008879108de00640db82f9087a08a200cc1fb1eb6023c7ac4011839209ac35380f30bce08a4352400999ee17dc07a8790800f) (q (ReplayFast.packedGroup 2 0xf4000400b8022002c0008003000e36ca005c00b001a001c000800300d602a4786400d8002000c0038ea500aa019a005c00d001600040d28007006900360038001000600340288f32801b00040018db3003601ac009824f0d5a003c10680991e52277c0068f2e8027093c000800300a2005c003806b1b66) (ReplayFast.packedGroup 1 0x1200040028003000e3c7a002c03f00160004001800700d641c400f8051184210bc002802e8017000401c800b0e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33819 : (runProg 6 (evenMask 217) (s33819,get4 s33819 0) p33819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h54 h57 h69 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s33819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R (R Z7782 u54 54) u118 118),(R u1 Z4 1)⟩,⟨(R u85 Z1124 85),Z4947,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5816,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2840,Z7019,Z2840,Z2840⟩⟩,⟨⟨(R Z296 u69 69),Z3977,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u74 Z1339 74),Z5234,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2141,Z6128,Z2141,Z2141⟩,⟨Z3049,Z7152,Z3049,Z3049⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4299,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u85 Z1510 85),Z5394,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u101 Z2326 101),Z6440,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3259 u119 119),(R (R Z7496 u54 54) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z894,Z4735,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2481 112),Z6704,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R (R Z7823 u54 54) u118 118) u119 119),(R u65 Z67 65)⟩,⟨(R u85 Z1188 85),Z5066,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u113 Z2936 113),Z7069,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,⟨(R Z1385 u11 11),Z5267,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u74 Z2180 74),Z6166,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3094,Z7400,Z3094,Z3094⟩⟩,⟨⟨Z634,Z4399,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5503,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6534,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R Z7527 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u81 81),Z4778,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1756,Z5705,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6936,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,(R (R Z7692 u54 54) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,(R (R (R Z7845 u54 54) u118 118) u119 119),(R u4 Z157 4)⟩,⟨(R u96 Z1236 96),Z5122,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R (R Z5934 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2989,Z7094,Z2989,Z2989⟩⟩,⟨⟨Z377,Z4129,Z377,Z377⟩,⟨Z1408,Z5306,Z1408,Z1408⟩,⟨Z2226,(R Z6336 u119 119),Z2226,Z2226⟩,⟨Z3125,Z7434,Z3125,Z3125⟩⟩,⟨⟨(R u74 Z702 74),Z4511,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1580 32),Z5548,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R (R Z6582 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,(R (R Z7552 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u81 81),Z4822,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1797,Z5744,Z1797,Z1797⟩,⟨(R (R Z2649 u50 50) u51 51),Z6958,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3616,Z7721,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z256,Z3864,Z256,Z256⟩,⟨(R (R Z1301 u73 73) u81 81),Z5184,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2083,(R (R Z6084 u54 54) u118 118),Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),Z7125,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4223,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1450 96),Z5360,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6386 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),Z7458,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u75 Z768 75),Z4645,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1644 96),Z5597,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6652,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3446,(R (R Z7583 u54 54) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z1036 u68 68),Z4877,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1834 4),Z5776,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6994,Z2677,Z2677⟩,⟨Z3651,Z7752,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R (R (R Z7787 u54 54) u118 118) u119 119),(R u1 Z14 1)⟩,⟨Z1138,Z5007,Z1138,Z1138⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,⟨Z2865,(R Z7023 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z300,Z3989,Z300,Z300⟩,⟨(R u74 Z1343 74),Z5248,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2164,Z6142,Z2164,Z2164⟩,⟨Z3054,Z7156,Z3054,Z3054⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4333,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1520 32),Z5405,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2335 101),Z6448,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3264,Z7500,Z3264,Z3264⟩⟩,⟨⟨(R Z907 u50 50),Z4751,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1733 u50 50),Z5690,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3512,(R (R Z7618 u54 54) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7827 u119 119),(R u65 Z71 65)⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2004 101),Z5859,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2946,(R (R Z7077 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z346,Z4035,Z346,Z346⟩,⟨(R u75 Z1394 75),Z5274,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2191,Z6300,Z2191,Z2191⟩,⟨Z3103,Z7405,Z3103,Z3103⟩⟩,⟨⟨Z647,Z4411,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5508,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z6546,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,Z7533,Z3324,Z3324⟩⟩,⟨⟨(R Z957 u3 3),Z4782,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R Z1760 u97 97),Z5713,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z6941 u54 54) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,Z7696,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3847,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1244 96),Z5137,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6046,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2993,Z7100,Z2993,Z2993⟩⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,⟨(R u32 Z1419 32),Z5332,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2231 75),Z6346,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3147,(R (R Z7439 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z715 74),Z4575,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z6592,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,(R (R (R Z7557 u54 54) u118 118) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z989,Z4828,Z989,Z989⟩,⟨Z1808,Z5751,Z1808,Z1808⟩,⟨Z2660,Z6965,Z2660,Z2660⟩,⟨Z3620,(R (R Z7726 u54 54) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z3870,Z267,Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z5191,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6092,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3031,Z7130,Z3031,Z3031⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4235,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6400,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3208 u118 118),Z7471,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4693,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5648,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),Z6668,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,Z7590,Z3456,Z3456⟩⟩,⟨⟨(R Z1040 u68 68),Z4901,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1847,Z5780,Z1847,Z1847⟩,⟨(R u49 Z2692 49),Z6998,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3675,Z7757,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,(R Z7792 u119 119),Z35⟩,⟨Z1165,Z5028,Z1165,Z1165⟩,⟨(R (R Z1948 u37 37) u54 54),Z5835,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R Z2892 u118 118),(R (R Z7028 u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z308,Z4005,Z308,Z308⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨(R u74 Z2169 74),(R (R Z6150 u54 54) u118 118),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3067,(R (R (R Z7163 u54 54) u118 118) u119 119),Z3067,Z3067⟩⟩,⟨⟨(R u74 Z607 74),Z4357,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1530 32),Z5412,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2340,Z6508,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7516,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z922,Z4763,Z922,Z922⟩,⟨(R Z1737 u50 50),Z5696,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6894,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3531,(R (R (R Z7623 u54 54) u118 118) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3822,(R (R Z7835 u54 54) u118 118),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1215 32),Z5078,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2018 101),Z5864,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2965,Z7085,Z2965,Z2965⟩⟩,⟨⟨(R Z350 u69 69),Z4045,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1398 75),Z5288,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2210,Z6316,Z2210,Z2210⟩,⟨Z3108,Z7409,Z3108,Z3108⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4467,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1572,Z5529,Z1572,Z1572⟩,⟨(R u112 Z2385 112),(R Z6556 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,Z7537,Z3328,Z3328⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4794,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6949,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R Z7701 u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3855,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1255,Z5145,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z6062,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2997,Z7105,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z497 74),Z4187,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1426 32),Z5337,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,Z6360,Z2236,Z2236⟩,⟨(R Z3155 u117 117),Z7447,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z740,Z4623,Z740,Z740⟩,⟨(R u96 Z1604 96),Z5573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6632,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,(R Z7562 u119 119),Z3393,Z3393⟩⟩,⟨⟨(R u4 Z1005 4),Z4849,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1813 u97 97),Z5760,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2669,Z6983,Z2669,Z2669⟩,⟨Z3637,(R (R Z7736 u54 54) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1314,Z5205,Z1314,Z1314⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨Z3041,Z7134,Z3041,Z3041⟩⟩,⟨⟨(R u75 Z545 75),Z4249,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1487 u21 21),Z5374,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2280 112),Z6414,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3225,(R (R Z7480 u54 54) u118 118),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4707,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5658,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R Z6682 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3488,Z7595,Z3488,Z3488⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4905,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1858,Z5785,Z1858,Z1858⟩,⟨Z2795,Z7003,Z2795,Z2795⟩,⟨Z3697,(R (R Z7762 u54 54) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7819 u119 119),(R u1 Z41 1)⟩,⟨(R u85 Z1175 85),Z5059,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1955 101),Z5849,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u113 Z2928 113),(R Z7033 u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4017,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2176,Z6160,Z2176,Z2176⟩,⟨Z3080,(R Z7167 u119 119),Z3080,Z3080⟩⟩,⟨⟨Z622,Z4387,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5417,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R Z6520 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7522,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z927,Z4771,Z927,Z927⟩,⟨Z1752,Z5701,Z1752,Z1752⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6899,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3539,(R Z7629 u119 119),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,Z7840,(R u4 Z153 4)⟩,⟨(R u32 Z1221 32),Z5097,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z5869,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R (R Z7090 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z356,Z4091,Z356,Z356⟩,⟨(R u75 Z1402 75),Z5298,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2219 75),Z6328,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,Z7417,Z3115,Z3115⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4499,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5540,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6574,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,(R Z7548 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z971,Z4812,Z971,Z971⟩,⟨(R (R Z1788 u3 3) u51 51),Z5740,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2645,(R (R Z6954 u54 54) u118 118),Z2645,Z2645⟩,⟨Z3591,(R Z7714 u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R Z1280 u9 9) u57 57),Z5156,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),Z6078,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7121,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z501 74),Z4199,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5353,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6376,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3165,Z7451,Z3165,Z3165⟩⟩,⟨⟨(R u75 Z762 75),Z4633,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1608 96),Z5582,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),(R Z6640 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,Z7578,Z3434,Z3434⟩⟩,⟨⟨Z1019,Z4861,Z1019,Z1019⟩,⟨Z1818,Z5767,Z1818,Z1818⟩,⟨Z2673,(R Z6988 u119 119),Z2673,Z2673⟩,⟨Z3644,Z7748,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨(R (R Z2134 u73 73) u97 97),Z6118,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3045,Z7139,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z557 75),Z4283,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1503 85),Z5381,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2287 112),Z6428,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z7491,Z3236,Z3236⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4719,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1656 96),Z5671,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z6692 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R (R Z7600 u54 54) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R Z1116 u21 21),Z4921,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1868 u68 68),Z5811,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2802,Z7007,Z2802,Z2802⟩,⟨Z3704,Z7768,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R Z7783 u119 119),(R u1 Z6 1)⟩,⟨(R u85 Z1126 85),Z4951,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5824,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2846,Z7020,Z2846,Z2846⟩⟩,⟨⟨(R Z297 u69 69),Z3981,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1340,Z5236,Z1340,Z1340⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨Z3050,(R (R Z7153 u54 54) u118 118),Z3050,Z3050⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4303,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u85 Z1512 85),Z5395,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u101 Z2329 101),Z6442,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3260,(R Z7497 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z904,Z4739,Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5684,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2482 112),Z6708,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,(R (R Z7613 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R (R Z7824 u54 54) u118 118),(R u65 Z68 65)⟩,⟨(R Z1199 u119 119),Z5067,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1984,Z5855,Z1984,Z1984⟩,⟨(R u113 Z2937 113),Z7072,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,⟨Z1388,Z5269,Z1388,Z1388⟩,⟨(R u74 Z2182 74),Z6168,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3099,Z7401,Z3099,Z3099⟩⟩,⟨⟨Z638,Z4401,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5505,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),Z6536,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7529,Z3321,Z3321⟩⟩,⟨⟨(R Z934 u81 81),Z4779,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1757,Z5706,Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6937,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,(R Z7693 u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3831,(R (R Z7846 u54 54) u118 118),(R u4 Z158 4)⟩,⟨(R u96 Z1238 96),Z5127,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z5938 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2990,Z7096,Z2990,Z2990⟩⟩,⟨⟨Z382,Z4137,Z382,Z382⟩,⟨Z1413,Z5309,Z1413,Z1413⟩,⟨(R u75 Z2228 75),Z6340,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3130 u57 57),Z7435,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4533,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1581 32),Z5560,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z6584 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3359,(R Z7553 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R Z985 u81 81),Z4823,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1798,Z5745,Z1798,Z1798⟩,⟨(R (R Z2650 u50 50) u51 51),Z6960,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3617,(R (R (R Z7723 u54 54) u118 118) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R Z1302 u81 81),Z5185,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2084,(R Z6086 u119 119),Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),Z7126,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4227,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5362,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R Z6388 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,Z7459,Z3191,Z3191⟩⟩,⟨⟨(R u75 Z769 75),Z4647,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1645 96),Z5603,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6656 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,(R Z7584 u119 119),Z3447,Z3447⟩⟩,⟨⟨Z1037,Z4880,Z1037,Z1037⟩,⟨Z1839,Z5777,Z1839,Z1839⟩,⟨Z2678,Z6995,Z2678,Z2678⟩,⟨Z3654,Z7753,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3758,(R (R Z7788 u54 54) u118 118),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1147 u118 118),Z5012,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1942,Z5832,Z1942,Z1942⟩,⟨(R Z2866 u54 54),Z7024,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z302,Z3993,Z302,Z302⟩,⟨(R u74 Z1347 74),Z5253,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),Z6144,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3056,Z7157,Z3056,Z3056⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4337,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1521 32),Z5407,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u101 Z2336 101),Z6496,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7512,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z908 u50 50),Z4752,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨(R u112 Z2487 112),Z6888,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3527,(R Z7619 u119 119),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3800,Z7830,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2007 101),Z5860,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2958,Z7079,Z2958,Z2958⟩⟩,⟨⟨(R Z347 u69 69),Z4037,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1395,Z5280,Z1395,Z1395⟩,⟨Z2192,Z6308,Z2192,Z2192⟩,⟨Z3104,(R (R Z7406 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z648,Z4417,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5513,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z6548,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R (R Z7534 u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z958 u51 51),Z4783,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1761 u97 97),Z5714,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2604 113),(R Z6942 u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3848,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u96 Z1245 96),Z5141,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6048,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,Z7101,Z2994,Z2994⟩⟩,⟨⟨(R Z404 u68 68),Z4169,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1420 32),Z5334,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z6348,Z2232,Z2232⟩,⟨Z3150,Z7441,Z3150,Z3150⟩⟩,⟨⟨Z721,Z4579,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z6596,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R (R Z7558 u54 54) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z992 4),Z4839,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1809,Z5752,Z1809,Z1809⟩,⟨Z2661,(R (R Z6966 u54 54) u118 118),Z2661,Z2661⟩,⟨Z3632,(R Z7727 u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z269,Z3871,Z269,Z269⟩,⟨Z1307,Z5197,Z1307,Z1307⟩,⟨(R (R Z2109 u9 9) u57 57),Z6094,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3032,Z7131,Z3032,Z3032⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4237,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5369,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6406,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3210 u118 118),Z7472,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4697,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5649,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),Z6672,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,Z7591,Z3460,Z3460⟩⟩,⟨⟨(R Z1041 u68 68),Z4902,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1850,Z5782,Z1850,Z1850⟩,⟨Z2789,Z6999,Z2789,Z2789⟩,⟨Z3677,(R (R (R Z7759 u54 54) u118 118) u119 119),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,Z7794,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1167,Z5053,Z1167,Z1167⟩,⟨(R Z1950 u54 54),Z5836,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2921 113),(R (R Z7029 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z4007,Z309,Z309⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨Z2170,(R (R Z6152 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3075,(R (R Z7164 u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z618,Z4361,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5413,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2341 101),Z6512,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7517 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z923,Z4767,Z923,Z923⟩,⟨Z1749,Z5697,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6895,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,(R (R Z7624 u54 54) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3823,(R (R Z7836 u54 54) u118 118),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1216 32),Z5083,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5865,Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),Z7086,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4047,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1399,Z5289,Z1399,Z1399⟩,⟨(R Z2211 u11 11),Z6322,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3109,Z7410,Z3109,Z3109⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4483,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5531,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6564,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,Z7538,Z3331,Z3331⟩⟩,⟨⟨Z967,Z4796,Z967,Z967⟩,⟨Z1770,Z5729,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z6950,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3577,Z7702,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1275 u9 9),Z5146,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2065 112),Z6066,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2998,Z7106,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z498 74),Z4191,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1430 32),Z5338,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨(R Z3156 u117 117),(R (R Z7448 u54 54) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z747 u11 11),Z4625,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z5574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7564,Z3397,Z3397⟩⟩,⟨⟨Z1011,Z4854,Z1011,Z1011⟩,⟨(R Z1814 u97 97),Z5764,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2670,Z6985,Z2670,Z2670⟩,⟨Z3639,(R Z7737 u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z287,Z3878,Z287,Z287⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z6110,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3042,Z7135,Z3042,Z3042⟩⟩,⟨⟨(R u75 Z546 75),Z4251,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u85 Z1497 85),Z5376,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2281 112),Z6416,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3226,(R (R Z7481 u54 54) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4711,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5661,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3489,Z7596,Z3489,Z3489⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4910,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1865,Z5787,Z1865,Z1865⟩,⟨Z2796,(R (R Z7004 u54 54) u118 118),Z2796,Z2796⟩,⟨Z3699,(R Z7763 u119 119),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3767,Z7820,(R u1 Z42 1)⟩,⟨(R u85 Z1177 85),Z5060,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1957 101),Z5851,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u113 Z2930 113),Z7034,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4019,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1378,Z5264,Z1378,Z1378⟩,⟨(R u74 Z2177 74),Z6161,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3082,Z7170,Z3082,Z3082⟩⟩,⟨⟨Z626,Z4389,Z626,Z626⟩,⟨(R u32 Z1535 32),Z5453,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6524,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,Z7524,Z3317,Z3317⟩⟩,⟨⟨(R Z930 u81 81),Z4772,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1753,Z5702,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6932,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,Z7688,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,Z7842,(R u4 Z154 4)⟩,⟨(R u96 Z1229 96),Z5101,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5870,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z7091 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u4 Z359 4),Z4101,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u75 Z1403 75),Z5303,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2223,(R (R Z6330 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3119,(R (R Z7418 u54 54) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z671,Z4503,Z671,Z671⟩,⟨(R u32 Z1577 32),Z5541,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z6576,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7549,Z3339,Z3339⟩⟩,⟨⟨Z972,Z4816,Z972,Z972⟩,⟨(R (R Z1789 u3 3) u51 51),Z5741,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2646,(R Z6955 u119 119),Z2646,Z2646⟩,⟨Z3613,(R (R Z7718 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z249,Z3860,Z249,Z249⟩,⟨Z1281,Z5160,Z1281,Z1281⟩,⟨(R u112 Z2073 112),Z6080,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z7122,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z502 74),Z4211,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1444 96),Z5355,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6380,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),Z7452,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 Z763 75),Z4635,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1628 32),Z5584,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),Z6644,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,Z7579,Z3436,Z3436⟩⟩,⟨⟨Z1024,Z4862,Z1024,Z1024⟩,⟨Z1821,Z5768,Z1821,Z1821⟩,⟨Z2674,Z6989,Z2674,Z2674⟩,⟨Z3645,(R (R Z7749 u54 54) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z293,Z3885,Z293,Z293⟩,⟨(R u74 Z1336 74),Z5231,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6119,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3046,(R (R Z7140 u54 54) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R u75 Z558 75),Z4287,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u85 Z1506 85),Z5389,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2295,(R (R Z6430 u54 54) u118 118),Z2295,Z2295⟩,⟨Z3249,Z7492,Z3249,Z3249⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4731,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1657 96),Z5679,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z6694 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,Z7602,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4926,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1869 u68 68),Z5813,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2807,Z7016,Z2807,Z2807⟩,⟨Z3706,Z7776,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,Z7784,(R u1 Z7 1)⟩,⟨(R u85 Z1127 85),Z4971,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5825,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2847,Z7021,Z2847,Z2847⟩⟩,⟨⟨(R Z298 u69 69),Z3983,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u74 Z1341 74),Z5242,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2159 u10 10),Z6134,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3051,(R Z7154 u119 119),Z3051,Z3051⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4311,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1515,Z5396,Z1515,Z1515⟩,⟨(R u101 Z2330 101),Z6444,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3261 u119 119),Z7498,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z905 u50 50),Z4740,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z6710,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R Z7614 u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3793,(R (R Z7825 u54 54) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1201,Z5068,Z1201,Z1201⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨(R u113 Z2939 113),Z7073,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z344,Z4031,Z344,Z344⟩,⟨(R u75 Z1389 75),Z5271,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2183,Z6294,Z2183,Z2183⟩,⟨Z3100,Z7402,Z3100,Z3100⟩⟩,⟨⟨(R Z643 u9 9),Z4405,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5506,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),Z6542,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7530,Z3322,Z3322⟩⟩,⟨⟨Z936,Z4780,Z936,Z936⟩,⟨Z1758,Z5707,Z1758,Z1758⟩,⟨(R u113 Z2558 113),Z6939,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3560,Z7694,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3832,(R (R Z7848 u54 54) u118 118),(R u4 Z159 4)⟩,⟨(R u96 Z1241 96),Z5132,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6030,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,Z7097,Z2991,Z2991⟩⟩,⟨⟨(R Z400 u68 68),Z4153,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1414 32),Z5311,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6342,Z2229,Z2229⟩,⟨(R Z3131 u57 57),Z7437,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z707,Z4535,Z707,Z707⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z6586 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,Z7555,Z3372,Z3372⟩⟩,⟨⟨(R Z986 u81 81),Z4824,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1799,Z5746,Z1799,Z1799⟩,⟨(R (R Z2651 u50 50) u51 51),Z6961,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R (R Z7724 u54 54) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z262,Z3868,Z262,Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z5186,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2105 u9 9),(R Z6088 u119 119),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7127,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4231,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5363,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6394,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3206 u118 118),Z7468,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z774,Z4673,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5624,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6660 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩,⟨⟨(R Z1038 u68 68),Z4882,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1845,Z5778,Z1845,Z1845⟩,⟨Z2679,(R (R Z6996 u54 54) u118 118),Z2679,Z2679⟩,⟨Z3656,(R (R Z7754 u54 54) u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R (R Z7789 u54 54) u118 118),(R u65 Z19 65)⟩,⟨Z1148,Z5016,Z1148,Z1148⟩,⟨(R (R Z1945 u37 37) u54 54),Z5833,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7025,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z303,Z3995,Z303,Z303⟩,⟨(R u74 Z1350 74),Z5255,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,Z6146,Z2167,Z2167⟩,⟨Z3060,(R (R Z7158 u54 54) u118 118),Z3060,Z3060⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4339,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1522 32),Z5408,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2338 101),Z6498,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7513,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z4757,Z920,Z920⟩,⟨(R Z1735 u50 50),Z5694,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u49 Z2500 49),Z6890,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3528,Z7621,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R (R (R Z7833 u54 54) u118 118) u119 119),(R u65 Z126 65)⟩,⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z2014 101),Z5861,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2959,Z7082,Z2959,Z2959⟩⟩,⟨⟨(R Z348 u69 69),Z4041,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u75 Z1396 75),Z5284,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2201,Z6310,Z2201,Z2201⟩,⟨Z3105,(R Z7407 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z654,Z4419,Z654,Z654⟩,⟨(R u96 Z1560 96),Z5524,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R (R Z6550 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R Z7535 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4788,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1762 u97 97),Z5720,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),Z6944,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3569,Z7699,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3852,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u96 Z1247 96),Z5143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6050,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2995,(R (R Z7102 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z405 u68 68),Z4177,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1424 32),Z5335,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2233 75),Z6350,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3152 u117 117),Z7442,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z724,Z4601,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5571,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6600,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R (R Z7559 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z993,Z4846,Z993,Z993⟩,⟨Z1810,Z5757,Z1810,Z1810⟩,⟨Z2663,Z6969,Z2663,Z2663⟩,⟨Z3633,(R Z7728 u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1309,Z5198,Z1309,Z1309⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z3035,(R (R Z7132 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z543 75),Z4239,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1466,Z5370,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6408,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R Z7474 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4701,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5651,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6676 u54 54) u118 118) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,(R (R Z7592 u54 54) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u85 Z1070 85),Z4903,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1852,Z5783,Z1852,Z1852⟩,⟨Z2790,Z7000,Z2790,Z2790⟩,⟨Z3683,(R (R Z7760 u54 54) u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,Z7795,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1169 u21 21),Z5055,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1951 101),Z5837,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u113 Z2924 113),(R (R Z7030 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z310,Z4009,Z310,Z310⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨(R u74 Z2171 74),(R Z6154 u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3077,(R (R Z7165 u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z620,Z4375,Z620,Z620⟩,⟨(R u32 Z1532 32),Z5414,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,(R (R Z6514 u54 54) u118 118),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7518 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z924,Z4768,Z924,Z924⟩,⟨Z1750,Z5699,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R (R Z7625 u54 54) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R Z7837 u119 119),(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z5087,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),Z5867,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7088,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,⟨(R u75 Z1400 75),Z5291,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2217,Z6324,Z2217,Z2217⟩,⟨Z3113,Z7413,Z3113,Z3113⟩⟩,⟨⟨(R Z668 u69 69),Z4491,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1574 32),Z5534,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z6566,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,Z7546,Z3333,Z3333⟩⟩,⟨⟨Z968,Z4798,Z968,Z968⟩,⟨(R Z1786 u51 51),Z5733,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R Z2626 u119 119),Z6952,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3578,Z7712,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3857,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5147,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z6074,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7118,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z499 74),Z4193,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1431 32),Z5339,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6366,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u117 117),(R Z7449 u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z749 u11 11),Z4627,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1606 96),Z5576,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3432,Z7565,Z3432,Z3432⟩⟩,⟨⟨Z1016,Z4859,Z1016,Z1016⟩,⟨(R Z1815 u97 97),Z5765,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2671,Z6986,Z2671,Z2671⟩,⟨Z3641,Z7739,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,⟨(R Z1328 u10 10),Z5227,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6112,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3043,Z7136,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z547 75),Z4259,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u85 Z1500 85),Z5378,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2285 112),Z6422,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3228,(R (R Z7482 u54 54) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4715,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5668,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R Z6686 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,Z7598,Z3493,Z3493⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4911,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1866 u68 68),Z5788,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2797,(R Z7005 u119 119),Z2797,Z2797⟩,⟨Z3701,(R Z7764 u119 119),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3769,Z7821,(R u1 Z45 1)⟩,⟨(R u85 Z1185 85),Z5062,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u101 Z1959 101),Z5852,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u113 Z2933 113),Z7035,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4023,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1381 u11 11),Z5265,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u74 Z2178 74),Z6162,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3092,Z7171,Z3092,Z3092⟩⟩,⟨⟨Z627,Z4391,Z627,Z627⟩,⟨(R u96 Z1546 96),Z5459,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6528,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,Z7525,Z3318,Z3318⟩⟩,⟨⟨(R Z931 u81 81),Z4773,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6933,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,Z7690,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R (R (R Z7843 u54 54) u118 118) u119 119),(R u4 Z155 4)⟩,⟨(R u96 Z1232 96),Z5104,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z5871,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,Z7092,Z2986,Z2986⟩⟩,⟨⟨(R u4 Z360 4),Z4119,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u75 Z1405 75),Z5304,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2224 75),(R (R Z6332 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3120,(R Z7419 u119 119),Z3120,Z3120⟩⟩,⟨⟨(R Z694 u10 10),Z4507,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1578 32),Z5543,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z6578,Z2401,Z2401⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩,⟨⟨Z980,Z4818,Z980,Z980⟩,⟨(R (R Z1791 u3 3) u51 51),Z5742,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2647,Z6956,Z2647,Z2647⟩,⟨Z3614,(R Z7719 u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z250,Z3861,Z250,Z250⟩,⟨Z1287,Z5164,Z1287,Z1287⟩,⟨(R u112 Z2074 112),(R (R Z6081 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R (R Z7123 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z503 74),Z4215,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1445 96),Z5357,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z6382 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,Z7455,Z3181,Z3181⟩⟩,⟨⟨Z766,Z4639,Z766,Z766⟩,⟨(R u32 Z1642 32),Z5585,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6648,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,Z7581,Z3437,Z3437⟩⟩,⟨⟨Z1028,Z4865,Z1028,Z1028⟩,⟨(R u4 Z1822 4),Z5774,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,Z6990,Z2675,Z2675⟩,⟨Z3647,(R Z7750 u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3886,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1337,Z5232,Z1337,Z1337⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3047,Z7143,Z3047,Z3047⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4291,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u85 Z1507 85),Z5391,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2308,(R (R Z6432 u54 54) u118 118),Z2308,Z2308⟩,⟨Z3250,Z7494,Z3250,Z3250⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4733,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1658 96),Z5680,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z6696 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4927,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1870 u68 68),Z5814,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2810 u51 51),(R (R Z7017 u54 54) u118 118),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3708,(R (R Z7777 u54 54) u118 118),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3724,Z7785,(R u1 Z13 1)⟩,⟨(R u85 Z1129 85),Z5001,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5826,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2864 u54 54),(R (R Z7022 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z299,Z3987,Z299,Z299⟩,⟨Z1342,Z5247,Z1342,Z1342⟩,⟨(R Z2162 u10 10),Z6136,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,Z7155,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4317,Z565,Z565⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨(R u101 Z2332 101),Z6446,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3262 u119 119),Z7499,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z906 u50 50),Z4746,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1723,Z5686,Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z6712,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3510,Z7615,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3794,(R (R Z7826 u54 54) u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u37 37),Z5857,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2942,Z7075,Z2942,Z2942⟩⟩,⟨⟨Z345,Z4033,Z345,Z345⟩,⟨Z1390,Z5272,Z1390,Z1390⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3101,Z7404,Z3101,Z3101⟩⟩,⟨⟨(R Z644 u9 9),Z4407,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5507,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6544,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,Z7532,Z3323,Z3323⟩⟩,⟨⟨Z941,Z4781,Z941,Z941⟩,⟨(R Z1759 u97 97),Z5712,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2574 u118 118),Z6940,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3561,Z7695,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3842,(R Z7849 u119 119),(R u4 Z160 4)⟩,⟨(R u96 Z1242 96),Z5135,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6042,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2992,Z7098,Z2992,Z2992⟩⟩,⟨⟨(R Z401 u68 68),Z4157,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1418 32),Z5330,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2230 75),Z6344,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3141,Z7438,Z3141,Z3141⟩⟩,⟨⟨(R u74 Z714 74),Z4559,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z6588 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z7556,Z3375,Z3375⟩⟩,⟨⟨(R Z988 u81 81),Z4825,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1801,Z5747,Z1801,Z1801⟩,⟨(R (R Z2652 u50 50) u51 51),Z6964,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R (R Z7725 u54 54) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z263,Z3869,Z263,Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z5189,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6089,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3028,Z7128,Z3028,Z3028⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4233,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5365,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6398,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,(R (R Z7469 u54 54) u118 118),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4691,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5647,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),Z6664,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7588,Z3454,Z3454⟩⟩,⟨⟨(R Z1039 u68 68),Z4900,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1846,Z5779,Z1846,Z1846⟩,⟨Z2680,(R Z6997 u119 119),Z2680,Z2680⟩,⟨Z3672,(R Z7755 u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3760,(R (R Z7790 u54 54) u118 118),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1154,Z5020,Z1154,Z1154⟩,⟨(R Z1946 u37 37),Z5834,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R (R Z7027 u54 54) u118 118) u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z304,Z3997,Z304,Z304⟩,⟨(R u74 Z1353 74),Z5257,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2168,Z6148,Z2168,Z2168⟩,⟨Z3066,Z7161,Z3066,Z3066⟩⟩,⟨⟨(R u75 Z601 75),Z4349,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1523 32),Z5409,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2339 101),Z6500,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7515,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z921,Z4758,Z921,Z921⟩,⟨(R Z1736 u50 50),Z5695,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u49 Z2501 49),Z6891,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3530,Z7622,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R (R Z7834 u54 54) u118 118),(R u65 Z127 65)⟩,⟨(R u32 Z1212 32),Z5077,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u101 Z2016 101),Z5863,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2962,Z7084,Z2962,Z2962⟩⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1397,Z5286,Z1397,Z1397⟩,⟨Z2203,Z6314,Z2203,Z2203⟩,⟨Z3107,Z7408,Z3107,Z3107⟩⟩,⟨⟨Z660,Z4449,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5526,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),(R (R Z6552 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,Z7536,Z3327,Z3327⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4789,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1763 u97 97),Z5726,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,(R (R Z7700 u54 54) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3854,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1254,Z5144,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z6058,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2996,(R Z7103 u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z496 74),Z4181,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1425 32),Z5336,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2235 75),Z6358,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3153 u117 117),Z7444,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z738,Z4609,Z738,Z738⟩,⟨(R u96 Z1603 96),Z5572,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6630,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R (R Z7560 u54 54) u118 118),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z999 4),Z4848,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1812 u97 97),Z5758,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2664,Z6982,Z2664,Z2664⟩,⟨Z3635,Z7734,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1312,Z5203,Z1312,Z1312⟩,⟨Z2115,Z6098,Z2115,Z2115⟩,⟨Z3037,(R Z7133 u119 119),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z544 75),Z4243,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z6410,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3222,(R (R (R Z7479 u54 54) u118 118) u119 119),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4705,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5652,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,Z7594,Z3465,Z3465⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4904,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1856,Z5784,Z1856,Z1856⟩,⟨Z2791,Z7002,Z2791,Z2791⟩,⟨Z3684,(R (R Z7761 u54 54) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3764,(R (R Z7818 u54 54) u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1170 u21 21),Z5057,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1954 101),Z5848,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 Z2927 113),(R Z7031 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z320,Z4013,Z320,Z320⟩,⟨Z1373,Z5262,Z1373,Z1373⟩,⟨(R u74 Z2172 74),(R Z6156 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3078,(R (R Z7166 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z621,Z4383,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5416,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R (R Z6516 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7521,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z925,Z4770,Z925,Z925⟩,⟨Z1751,Z5700,Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R Z6897 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,(R (R Z7626 u54 54) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3825,(R Z7838 u119 119),(R u4 Z152 4)⟩,⟨(R u32 Z1219 32),Z5092,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨Z2978,Z7089,Z2978,Z2978⟩⟩,⟨⟨(R u4 Z354 4),Z4067,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1401,Z5293,Z1401,Z1401⟩,⟨Z2218,Z6326,Z2218,Z2218⟩,⟨Z3114,Z7414,Z3114,Z3114⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4493,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5537,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6568,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R (R Z7547 u54 54) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z969,Z4803,Z969,Z969⟩,⟨(R Z1787 u3 3),Z5738,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2628,Z6953,Z2628,Z2628⟩,⟨Z3579,(R (R Z7713 u54 54) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3858,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5148,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),Z6076,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7119,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z500 74),Z4197,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1432 32),Z5342,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z6374,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7450,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z761 75),Z4629,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1607 96),Z5581,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),(R Z6638 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,Z7566,Z3433,Z3433⟩⟩,⟨⟨Z1017,Z4860,Z1017,Z1017⟩,⟨(R Z1817 u97 97),Z5766,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2672,(R (R Z6987 u54 54) u118 118),Z2672,Z2672⟩,⟨Z3642,Z7740,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R Z1333 u10 10),Z5229,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6114,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3044,Z7138,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z548 75),Z4275,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u85 Z1501 85),Z5379,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z6424,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,Z7490,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4717,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5669,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z6688 u54 54) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,Z7599,Z3495,Z3495⟩⟩,⟨⟨Z1095,Z4916,Z1095,Z1095⟩,⟨(R Z1867 u68 68),Z5801,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2801,Z7006,Z2801,Z2801⟩,⟨Z3703,Z7767,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3771,Z7822,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1186 85),Z5063,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1976 u118 118),Z5853,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2934 113),Z7068,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨Z3093,Z7398,Z3093,Z3093⟩⟩,⟨⟨Z628,Z4395,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5480,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z6532,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,(R (R Z7526 u54 54) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u81 81),Z4774,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1755,Z5704,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6935,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,Z7691,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,(R (R (R Z7844 u54 54) u118 118) u119 119),(R u4 Z156 4)⟩,⟨(R u96 Z1235 96),Z5105,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5872,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,Z7093,Z2988,Z2988⟩⟩,⟨⟨(R u4 Z372 4),Z4127,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u75 Z1406 75),Z5305,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2225 75),(R Z6334 u119 119),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,Z7420,Z3121,Z3121⟩⟩,⟨⟨(R Z697 u10 10),Z4509,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1579 32),Z5547,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z6580,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,Z7551,Z3352,Z3352⟩⟩,⟨⟨Z981,Z4820,Z981,Z981⟩,⟨Z1796,Z5743,Z1796,Z1796⟩,⟨Z2648,Z6957,Z2648,Z2648⟩,⟨Z3615,Z7720,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z251,Z3863,Z251,Z251⟩,⟨Z1293,Z5183,Z1293,Z1293⟩,⟨(R u112 Z2076 112),(R (R Z6082 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7124 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4221,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1446 96),Z5359,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R (R Z6384 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R (R Z7456 u54 54) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 Z767 75),Z4643,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1643 96),Z5586,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6650,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,Z7582,Z3445,Z3445⟩⟩,⟨⟨Z1030,Z4875,Z1030,Z1030⟩,⟨(R u4 Z1828 4),Z5775,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2676,Z6992,Z2676,Z2676⟩,⟨Z3649,Z7751,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1338,Z5233,Z1338,Z1338⟩,⟨Z2138,Z6126,Z2138,Z2138⟩,⟨Z3048,Z7144,Z3048,Z3048⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4293,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u85 Z1509 85),Z5393,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2314,(R Z6436 u119 119),Z2314,Z2314⟩,⟨(R Z3258 u119 119),Z7495,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z883,Z4734,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5681,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2480 112),(R Z6700 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3501,Z7604,Z3501,Z3501⟩⟩,⟨⟨(R u85 Z1122 85),Z4932,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1899 101),Z5815,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2813 u51 51),(R Z7018 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3713,(R Z7778 u119 119),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33819 ok33819)
