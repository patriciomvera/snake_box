import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22568 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9298113875234985246772) (lf 2113542) (lf 2113542)) (node (lf 64324987412517) (lf 9395650572) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 891797393312874522) (lf 8120901657) (lf 8120901657)) (lf 3277107)) (node (node (lf 17043571204103) (lf 945844441963970574) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094009373) (lf 747675611254013966) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 115459861659686) (lf 8523604047) (lf 8523604047)) (lf 3252619)) (node (node (lf 31337759301641) (lf 17248600134) (lf 31337759301641) (lf 31337759301641)) (node (lf 13826064583) (lf 91262820859924) (lf 13826064583) (lf 13826064583)) (node (lf 68727597867061) (lf 7248314418) (lf 68727597867061) (lf 68727597867061)) (lf 7822320290746845429784)) (node (node (lf 270361) (lf 693629113969360904) (lf 270361) (lf 270361)) (node (lf 5436416017) (lf 10066739222) (lf 5436416017) (lf 5436416017)) (lf 1056889) (lf 7896017198347805163550))) (node (node (node (lf 4765048839) (lf 9372081008709192351820) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 78067741655054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626341195803) (lf 909818389160312868) (lf 67626341195803) (lf 67626341195803)) (lf 3227973)) (node (node (lf 82209907429036952849072140) (lf 108862456250388) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341855) (lf 78072573739022) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 891803993469665318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506557)) (node (node (lf 1270064574955225115) (lf 111061479538756) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 181424653697099) (lf 108856349179924) (lf 181424653697099) (lf 181424653697099)) (node (lf 139654621749462) (lf 7785513010) (lf 139654621749462) (lf 139654621749462)) (lf 8855148809891132719132)) (node (node (lf 100617059377319) (lf 747672312719130632) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 909809593067536406) (lf 120410953392339) (lf 120410953392339)) (lf 3514795) (lf 8043708244528061857822))) (node (node (node (lf 900803498022609028) (lf 725157614727577612) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639543) (lf 675618012786769934) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855771) (lf 108856349179940) (lf 138003407855771) (lf 138003407855771)) (lf 3162451)) (node (node (lf 1243022086335823893) (lf 88521021095962) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1564857) (lf 9076707889463073259534) (lf 1564857) (lf 1564857)) (node (lf 974919) (lf 950322) (lf 974919) (lf 974919)) (lf 6346391609265000529936)) (node (node (lf 1286173) (lf 5682236760618164142088) (lf 1286173) (lf 1286173)) (node (lf 59928820162629) (lf 945866977925742612) (lf 59928820162629) (lf 59928820162629)) (node (lf 1702428837122097210) (lf 909835984165224518) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7379508363183486566428)) (node (node (lf 59927477723173) (lf 891787497708224520) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960776315090) (lf 1125982378402873366) (lf 120960776315090) (lf 120960776315090)) (lf 3293461) (lf 8855274919476792344620))) (node (node (node (lf 1207006484530069517) (lf 88520082161676) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67623924949019) (lf 78068681310222) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353243) (lf 945866977925742628) (lf 16980353243) (lf 16980353243)) (lf 3440993)) (node (node (lf 10256777044239291965446) (lf 135250735710244) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1459212463857270853) (lf 10334978068) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129722466349) (lf 115462277578826) (lf 62129722466349) (lf 62129722466349)) (lf 8043483061248158040088)) (node (node (lf 52228882915351) (lf 74771354255368) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027448519) (lf 693636813771980822) (lf 14027448519) (lf 14027448519)) (lf 114852675792886373586534460) (lf 8043699236229295472668)) (node (node (lf 3288719377) (lf 78074720927756) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068499) (lf 747682208323780634) (lf 135804653068499) (lf 135804653068499)) (lf 3522847) (lf 7379535397975390371892)))) (node (node (node (node (lf 9799024772) (lf 8043699252721969889338) (lf 9799024772) (lf 9799024772)) (node (lf 12617973941) (lf 115458116829196) (lf 12617973941) (lf 12617973941)) (node (lf 14564384921) (lf 891797395863027738) (lf 14564384921) (lf 14564384921)) (lf 3522871)) (node (node (lf 9961593105864873598982) (lf 88520216444942) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980091067) (lf 9530015758) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 137450094542886) (lf 14967070927) (lf 14967070927)) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 14093533217) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120453701) (lf 91267250044948) (lf 44535120453701) (lf 44535120453701)) (node (lf 1675407238955171892) (lf 909835981346619442) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8855355973274968883224)) (node (node (lf 1319065) (lf 747672307484622856) (lf 1319065) (lf 1319065)) (node (lf 14027448465) (lf 115458787917846) (lf 14027448465) (lf 14027448465)) (lf 2105593) (lf 7379535385880762466334))) (node (node (node (lf 22541666164743) (lf 725156514947497992) (lf 22541666164743) (lf 22541666164743)) (node (lf 135802102669463) (lf 78069889138702) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626072629275) (lf 1107976775717404708) (lf 67626072629275) (lf 67626072629275)) (lf 3162439)) (node (node (lf 97316511015053) (lf 135250735710228) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292335) (lf 945833992576860174) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 945847188461338662) (lf 2105567) (lf 2105567)) (lf 3441023)) (node (node (lf 102814874558611) (lf 945864784204152902) (lf 102814874558611) (lf 102814874558611)) (node (lf 113813212455051) (lf 7785037844) (lf 113813212455051) (lf 113813212455051)) (node (lf 2039929) (lf 945866977925742660) (lf 2039929) (lf 2039929)) (lf 6862945485923151052828)) (node (node (lf 12215238823) (lf 108860778528776) (lf 12215238823) (lf 12215238823)) (node (lf 119861130461395) (lf 1107967979624628246) (lf 119861130461395) (lf 119861130461395)) (lf 3326217) (lf 9298140884738121613342))) (node (node (node (lf 9597722763) (lf 88520081571852) (lf 9597722763) (lf 9597722763)) (node (lf 8120639513) (lf 7748308128972945932302) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 7785037860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293523)) (node (node (lf 1237015) (lf 945844442769276954) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 78073111085070) (lf 1548473) (lf 1548473)) (node (lf 1974473) (lf 13556596804) (lf 1974473) (lf 1974473)) (lf 8043492064049366286352)) (node (node (lf 85837127663781805736280076) (lf 639585917232857096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912724082829) (lf 115456506216468) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654890217658) (lf 1107994367904022598) (lf 139654890217658) (lf 139654890217658)) (lf 7379517370382741323804)) (node (node (lf 12617908397) (lf 1125974681821151240) (lf 12617908397) (lf 12617908397)) (node (lf 14765719765) (lf 84666959036442) (lf 14765719765) (lf 14765719765)) (lf 3326231) (lf 9298077842039919706156))) (node (node (node (lf 112709673787525) (lf 1157562552583929868) (lf 112709673787525) (lf 112709673787525)) (node (lf 104466222637210) (lf 945833992576598030) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832803997) (lf 115455969345572) (lf 14832803997) (lf 14832803997)) (lf 3539297)) (node (node (lf 118209782161559) (lf 891803990382395425) (lf 118209782161559) (lf 118209782161559)) (node (lf 178126521466949) (lf 84670180179988) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114734799) (lf 14093746258) (lf 17114734799) (lf 17114734799)) (lf 8043492068447412797464)) (node (node (lf 86441664369572614550798358) (lf 5682272789415183171592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14966972619) (lf 82466727821334) (lf 14966972619) (lf 14966972619)) (lf 140754468700348) (lf 9150566931048665137180)) (node (node (lf 7583703057) (lf 76969169551372) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164759) (lf 111061009776666) (lf 135804116164759) (lf 135804116164759)) (lf 3260709) (lf 7822320306140008218676)))) (node (node (node (node (lf 1543577607) (lf 8855419042361449857082) (lf 1543577607) (lf 1543577607)) (node (lf 12617973941) (lf 945832893065084940) (lf 12617973941) (lf 12617973941)) (node (lf 14564270233) (lf 945840591391571994) (lf 14564270233) (lf 14564270233)) (lf 3408193)) (node (node (lf 927837190414786698) (lf 10804822036) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091037) (lf 9530343438) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1107976775717503014) (lf 17114587351) (lf 17114587351)) (lf 3187075)) (node (node (lf 972865490711134344) (lf 2105452) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14027399367) (lf 13288128532) (lf 14027399367) (lf 14027399367)) (node (lf 8121147447) (lf 1126008766681628722) (lf 8121147447) (lf 8121147447)) (lf 6641539521041959993372)) (node (node (lf 160532187676709) (lf 945830694041714696) (lf 160532187676709) (lf 160532187676709)) (node (lf 16174948497) (lf 137449020801046) (lf 16174948497) (lf 16174948497)) (lf 3227907) (lf 8043618172535514284062))) (node (node (node (lf 40134926082057) (lf 88519813136392) (lf 40134926082057) (lf 40134926082057)) (node (lf 855785096552431766) (lf 78072573493262) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138003542139091) (lf 13288128548) (lf 138003542139091) (lf 138003542139091)) (lf 3162443)) (node (node (lf 10403111059) (lf 10805755926) (lf 10403111059) (lf 10403111059)) (node (lf 17114325167) (lf 1125977980356034574) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 91267250618406) (lf 2105565) (lf 2105565)) (lf 7379382255796850196496)) (node (node (lf 120407194820755) (lf 111061479882826) (lf 120407194820755) (lf 120407194820755)) (node (lf 119860459298954) (lf 115454224400404) (lf 119860459298954) (lf 119860459298954)) (node (lf 13872528070710125068344) (lf 1108000964973576260) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7822194192156302082076)) (node (node (lf 22542605918217) (lf 9127755784) (lf 22542605918217) (lf 22542605918217)) (node (lf 119861130453138) (lf 9076689879462610255894) (lf 119861130453138) (lf 119861130453138)) (lf 3244303) (lf 8043618178033072422952))) (node (node (node (lf 13624270987) (lf 17248124940) (lf 13624270987) (lf 13624270987)) (node (lf 12416622761) (lf 693632410356760590) (lf 12416622761) (lf 12416622761)) (node (lf 6241869901) (lf 7248314404) (lf 6241869901) (lf 6241869901)) (lf 3359063)) (node (node (lf 30238247673863) (lf 2105380) (lf 30238247673863) (lf 30238247673863)) (node (lf 1515697) (lf 82465788182548) (lf 1515697) (lf 1515697)) (node (lf 1646761) (lf 16509747268) (lf 1646761) (lf 1646761)) (lf 8043618164838932889616)) (node (node (lf 121508719730843) (lf 639585921125171208) (lf 121508719730843) (lf 121508719730843)) (node (lf 990906280989769868) (lf 137447141703700) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2072701) (lf 9224317903835385970762) (lf 2072701) (lf 2072701)) (lf 7896044218846057807900)) (node (node (lf 103365905588364) (lf 909801899304763400) (lf 103365905588364) (lf 103365905588364)) (node (lf 47834326425623) (lf 84669643391002) (lf 47834326425623) (lf 47834326425623)) (lf 3490073) (lf 7379508373079091216430))) (node (node (node (lf 112711552966797) (lf 88520215789582) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451571470490) (lf 1125977980355772430) (lf 137451571470490) (lf 137451571470490)) (node (lf 1826911) (lf 7785512996) (lf 1826911) (lf 1826911)) (lf 3457393)) (node (node (lf 963857191877664914) (lf 1125991177113255974) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 47833655336967) (lf 4563697684) (lf 47833655336967) (lf 47833655336967)) (node (lf 17047617742) (lf 950380) (lf 17047617742) (lf 17047617742)) (lf 7379481339386699038744)) (node (node (lf 7010483411371519295630) (lf 675614714251886600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13893165199) (lf 82470620135446) (lf 13893165199) (lf 13893165199)) (lf 14093889002893577273406) (lf 8043537107742221467678)) (node (node (lf 11879653521) (lf 693631311784656908) (lf 11879653521) (lf 11879653521)) (node (lf 9076770979996205891734) (lf 135250265948186) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863) (lf 7822338320538517733428)))) (node (node (node (node (lf 2617368583) (lf 8855355999663247949896) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 945832894810177548) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278171) (lf 11140382756) (lf 51133398278171) (lf 51133398278171)) (lf 3522881)) (node (node (lf 9346855575561) (lf 2105364) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341791) (lf 78069889384462) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 91267250290726) (lf 17114587295) (lf 17114587295)) (lf 3342715)) (node (node (lf 32437673631771) (lf 17249026170) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564270217) (lf 950292) (lf 14564270217) (lf 14564270217)) (node (lf 140204444672215) (lf 1126010965704917042) (lf 140204444672215) (lf 140204444672215)) (lf 7600770212876601507868)) (node (node (lf 2751782919) (lf 91268592222216) (lf 2751782919) (lf 2751782919)) (node (lf 1522266157846528083) (lf 945838390623223830) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3326211) (lf 9371783745845017919518))) (node (node (node (lf 92918464454789) (lf 88519813398536) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653869361651826838) (lf 5682272792713718054926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003676356819) (lf 950308) (lf 138003676356819) (lf 138003676356819)) (lf 3293515)) (node (node (lf 29139004497941) (lf 945844442500841494) (lf 29139004497941) (lf 29139004497941)) (node (lf 499769) (lf 9076689875064563744782) (lf 499769) (lf 499769)) (node (lf 1777825) (lf 13288128562) (lf 1777825) (lf 1777825)) (lf 7379400270195359711248)) (node (node (lf 8043618172539944263826) (lf 141304022384748) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 51132458688581) (lf 137447141310484) (lf 51132458688581) (lf 51132458688581)) (node (lf 69827377979483) (lf 137447141638212) (lf 69827377979483) (lf 69827377979483)) (lf 6862972507520915324956)) (node (node (lf 12416524455) (lf 945830694041829384) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 945838392368316438) (lf 64327135158293) (lf 64327135158293)) (lf 3522833) (lf 7822230229749414133804))) (node (node (node (lf 24740957921293) (lf 891801246301208588) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064487963) (lf 693632415188598798) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 909835981346619428) (lf 6241755165) (lf 6241755165)) (lf 3539291)) (node (node (lf 47832447049751) (lf 17247862820) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105521) (lf 909809593067159572) (lf 2105521) (lf 2105521)) (node (lf 16711753897) (lf 13288439878) (lf 16711753897) (lf 16711753897)) (lf 5829873772398985314328)) (node (node (lf 990895282853224588) (lf 693629111150739464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 43435743043599) (lf 693636810550755350) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329366109) (lf 9224480037820018114642) (lf 68727329366109) (lf 68727329366109)) (lf 9297996768450533867548)) (node (node (lf 11879702671) (lf 74774576201736) (lf 11879702671) (lf 11879702671)) (node (lf 135804250415315) (lf 91269800181786) (lf 135804250415315) (lf 135804250415315)) (lf 3277083) (lf 7379517383576880857140))) (node (node (node (lf 7527046286980976582794) (lf 88520215904270) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124061) (lf 7305658328797149446158) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 11140481062) (lf 6376087583) (lf 6376087583)) (lf 3178869)) (node (node (lf 1253401) (lf 1318980) (lf 1253401) (lf 1253401)) (node (lf 5839052807) (lf 7248052244) (lf 5839052807) (lf 5839052807)) (node (lf 1657395039200477232) (lf 16778215540) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 7896017195049270280216)) (node (node (lf 8191210140627843072142) (lf 9076473698983914684424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436465229) (lf 747680004871340054) (lf 5436465229) (lf 5436465229)) (lf 17114783935) (lf 8043564129339985739806)) (node (node (lf 168229171789875) (lf 909804095509135372) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401625) (lf 945840589646479386) (lf 5973401625) (lf 5973401625)) (lf 3359023) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 1138821) (lf 9371900851529957670964) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 9395798028) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384981) (lf 84669643653146) (lf 14564384981) (lf 14564384981)) (lf 3309875)) (node (node (lf 25840603766799) (lf 78072573599758) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107741) (lf 9076545759876487626766) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 11140956198) (lf 6375989279) (lf 6375989279)) (lf 3375481)) (node (node (lf 48929945346057) (lf 13557309514) (lf 48929945346057) (lf 48929945346057)) (node (lf 14362935495) (lf 91264028819476) (lf 14362935495) (lf 14362935495)) (node (lf 66528305913909) (lf 7785185330) (lf 66528305913909) (lf 66528305913909)) (lf 7896107267041817853976)) (node (node (lf 270353) (lf 7453178234893030866952) (lf 270353) (lf 270353)) (node (lf 7583965201) (lf 10066886678) (lf 7583965201) (lf 7583965201)) (lf 1056881) (lf 8043591150937750011934))) (node (node (node (lf 1122313) (lf 9298122900026426048596) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 747675606019375118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 945847186716147748) (lf 67626072694859) (lf 67626072694859)) (lf 3260741)) (node (node (lf 82209907429036952849072136) (lf 111061479538708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325111) (lf 78073110609934) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 7748542329347709157414) (lf 1827037) (lf 1827037)) (lf 3539325)) (node (node (lf 1270064576834273307) (lf 17247862852) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 181425459003467) (lf 111055640870932) (lf 181425459003467) (lf 181425459003467)) (node (lf 139654621749430) (lf 135247849947186) (lf 139654621749430) (lf 139654621749430)) (lf 9150296715071022415900)) (node (node (lf 100067236446375) (lf 9076545756577952743432) (lf 100067236446375) (lf 100067236446375)) (node (lf 118211795902611) (lf 945838390623371286) (lf 118211795902611) (lf 118211795902611)) (lf 3547567) (lf 8043744273325080887326))) (node (node (node (lf 900812294115631236) (lf 88520081440780) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639541) (lf 675618013994729486) (lf 8120639541) (lf 8120639541)) (node (lf 138003407790235) (lf 111055640870948) (lf 138003407790235) (lf 138003407790235)) (lf 3195219)) (node (node (lf 1243039678521868309) (lf 10805788698) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1564849) (lf 945833994321805326) (lf 1564849) (lf 1564849)) (node (lf 974887) (lf 16509747250) (lf 974887) (lf 974887)) (lf 6862900443329807499280)) (node (node (lf 15944730714125) (lf 639585916293333000) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 111058459639828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1702429936633724986) (lf 9076707920249398837318) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7822230220953321111580)) (node (node (lf 59926403915789) (lf 909801896486141960) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960776315090) (lf 1107967979625021462) (lf 120960776315090) (lf 120960776315090)) (lf 3326229) (lf 9150422824656682041388))) (node (node (node (lf 1207006484530167821) (lf 141296640294924) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11585104751533025091610) (lf 78069889269774) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853149) (lf 111058459639844) (lf 14832853149) (lf 14832853149)) (lf 3473761)) (node (node (lf 87421443301523) (lf 137449758998564) (lf 87421443301523) (lf 87421443301523)) (node (lf 1459212463857270853) (lf 84665750994964) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68726792233005) (lf 13556940874) (lf 68726792233005) (lf 68726792233005)) (lf 6641539518842936737816)) (node (node (lf 34636696870927) (lf 945830694041583624) (lf 34636696870927) (lf 34636696870927)) (node (lf 122609439695047) (lf 9224065673668950442006) (lf 122609439695047) (lf 122609439695047)) (lf 139105067049149) (lf 8043708243428550230044)) (node (node (lf 3288703017) (lf 639588116256112652) (lf 3288703017) (lf 3288703017)) (node (lf 122609976631447) (lf 10335174682) (lf 122609976631447) (lf 122609976631447)) (lf 3178789) (lf 7822257255745224917044)))) (node (node (node (node (lf 9463472261) (lf 9298077849736501100602) (lf 9463472261) (lf 9463472261)) (node (lf 12617973941) (lf 9396125708) (lf 12617973941) (lf 12617973941)) (node (lf 14564368585) (lf 891797396399898650) (lf 14564368585) (lf 14564368585)) (lf 3359035)) (node (node (lf 113811198713999) (lf 1107974028549603342) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058221) (lf 108861181181966) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 91264028917798) (lf 17114587355) (lf 17114587355)) (lf 3473785)) (node (node (lf 84628054252200188107194376) (lf 14094180434) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 40136939708425) (lf 1107976775717404692) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 945864778902454322) (lf 2023543) (lf 2023543)) (lf 9298077831044803428376)) (node (node (lf 1319057) (lf 9127100424) (lf 1319057) (lf 1319057)) (node (lf 14027432137) (lf 10067214358) (lf 14027432137) (lf 14027432137)) (lf 2105585) (lf 7527109338470707314718))) (node (node (node (lf 40133852209159) (lf 725157614459142152) (lf 40133852209159) (lf 40133852209159)) (node (lf 105015642742935) (lf 891790796242714638) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 1125991174495322148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342663)) (node (node (lf 7674638256168252850316) (lf 137449758998548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292319) (lf 78072573886478) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 945847188998209574) (lf 1826977) (lf 1826977)) (lf 3473791)) (node (node (lf 120407060603027) (lf 108858899480609) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410416439435) (lf 137447141163028) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528440393817) (lf 111058459639876) (lf 66528440393817) (lf 66528440393817)) (lf 7379454319987958022172)) (node (node (lf 1384489) (lf 111059801817096) (lf 1384489) (lf 1384489)) (node (lf 981902380739747986) (lf 1125982378402545686) (lf 981902380739747986) (lf 981902380739747986)) (lf 3178765) (lf 9371927861033094037534))) (node (node (node (lf 10403029131) (lf 141296639705100) (lf 10403029131) (lf 10403029131)) (node (lf 12416639145) (lf 675618016679084046) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 108856349327396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342675)) (node (node (lf 17044108140551) (lf 1157540563290570778) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548465) (lf 1107963581578444814) (lf 1548465) (lf 1548465)) (node (lf 1974441) (lf 14093533252) (lf 1974441) (lf 1974441)) (lf 7527046280379342618640)) (node (node (lf 85837127663781805736230924) (lf 639585918440816648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793849485) (lf 7785512980) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144052860663316666) (lf 1107994367904088134) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043600157037493141532)) (node (node (lf 11812577420) (lf 7453376393276635529224) (lf 11812577420) (lf 11812577420)) (node (lf 1761367) (lf 891797393312612378) (lf 1761367) (lf 1761367)) (lf 3408153) (lf 9371864818334892130348))) (node (node (node (lf 112710479126669) (lf 88520215658510) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705696443) (lf 78072573624334) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353229) (lf 115456506216484) (lf 16980353229) (lf 16980353229)) (lf 3244397)) (node (node (lf 100615985488019) (lf 891803994342080550) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630279) (lf 91262015537172) (lf 1630279) (lf 1630279)) (node (lf 17114734767) (lf 14093811794) (lf 17114734767) (lf 17114734767)) (lf 6641584554839210524696)) (node (node (lf 87421577519247) (lf 675614713312362504) (lf 87421577519247) (lf 87421577519247)) (node (lf 122609439694991) (lf 82467935780886) (lf 122609439694991) (lf 122609439694991)) (lf 2089087) (lf 9298140883638609985564)) (node (node (lf 11879702701) (lf 76973061865484) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 115459056353306) (lf 135804116066455) (lf 135804116066455)) (lf 3309861) (lf 8043681235024925491252)))) (node (node (node (node (lf 2617319431) (lf 9150566947541339553850) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 76973062111244) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 945840591928442906) (lf 16711884953) (lf 16711884953)) (lf 3440961)) (node (node (lf 927837191354318991) (lf 91270269943828) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9298010295745849426076) (lf 9530408974) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967038111) (lf 909818389160558630) (lf 14967038111) (lf 14967038111)) (lf 3219847)) (node (node (lf 972878685320454294) (lf 1319028) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14564270279) (lf 13556596756) (lf 14564270279) (lf 14564270279)) (node (lf 66528440148023) (lf 945866977925742642) (lf 66528440148023) (lf 66528440148023)) (lf 6862900449926877265948)) (node (node (lf 1368103) (lf 74774575611912) (lf 1368103) (lf 1368103)) (node (lf 8855378520966094717072) (lf 82467935895574) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260675) (lf 8855274911780210950174))) (node (node (node (lf 9740205143287027277830) (lf 10805641224) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1107989974287311014) (lf 78073110364174) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439131) (lf 13556596772) (lf 121510733439131) (lf 121510733439131)) (lf 3195211)) (node (node (lf 14161207443) (lf 17248206870) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 7453376396575170412558) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 1107976775717978150) (lf 1810593) (lf 1810593)) (lf 7526956208386795044880)) (node (node (lf 102815008776331) (lf 115459526393938) (lf 102815008776331) (lf 102815008776331)) (node (lf 119860593516682) (lf 7248314388) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712130777) (lf 1126015363751493700) (lf 16712130777) (lf 16712130777)) (lf 8043555121041219354652)) (node (node (lf 10920724719606218145800) (lf 135249057988616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1744981) (lf 7748542320551616135190) (lf 1744981) (lf 1744981)) (lf 3440913) (lf 8855355982071061905448))) (node (node (node (lf 13624369291) (lf 88520081686540) (lf 13624369291) (lf 13624369291)) (node (lf 12416524441) (lf 6125012664882062114830) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 7785185316) (lf 8389369947) (lf 8389369947)) (lf 3424599)) (node (node (lf 47830433718279) (lf 10804936740) (lf 47830433718279) (lf 47830433718279)) (node (lf 1515681) (lf 10066509844) (lf 1515681) (lf 1515681)) (node (lf 16712081609) (lf 16778215492) (lf 16712081609) (lf 16712081609)) (lf 7822320286348798918672)) (node (node (lf 121508719730829) (lf 639585921662042120) (lf 121508719730829) (lf 121508719730829)) (node (lf 120960038027404) (lf 693636808403271702) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727732084845) (lf 111058459918410) (lf 68727732084845) (lf 68727732084845)) (lf 8043618171436002656284)) (node (node (lf 1433647) (lf 9076707886164538376200) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 84670180261914) (lf 65426781003799) (lf 65426781003799)) (lf 3522841) (lf 8043618181331607306286))) (node (node (node (lf 6346382602072256233604) (lf 747686058359308302) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 137451705688218) (lf 91268994875406) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087639) (lf 135247849947172) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 963870386017198226) (lf 1318962) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4899528711) (lf 108856349065236) (lf 4899528711) (lf 4899528711)) (node (lf 17047617710) (lf 16509747308) (lf 17047617710) (lf 17047617710)) (lf 6715425574329711493144)) (node (node (lf 8191075032088930599054) (lf 675614715459846152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14966972559) (lf 82471157006358) (lf 14966972559) (lf 14966972559)) (lf 14093889002893308837950) (lf 6862963501421172195358)) (node (node (lf 16174686353) (lf 693631315676971020) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 137449289236506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424553) (lf 9371864822732938641460)))) (node (node (node (node (lf 4764852231) (lf 9298077857433082495048) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 945832895347048460) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978075) (lf 91262820859940) (lf 67626206978075) (lf 67626206978075)) (lf 3547567)) (node (node (lf 44533509398537) (lf 4563673108) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341883) (lf 891790796242960398) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 1107976775717650470) (lf 778329) (lf 778329)) (lf 3391869)) (node (node (lf 50029859676187) (lf 10805084210) (lf 50029859676187) (lf 50029859676187)) (node (lf 972891882211819656) (lf 16509747220) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140204444672183) (lf 115455969345586) (lf 140204444672183) (lf 140204444672183)) (lf 7822131141761518780444)) (node (node (lf 3691372583) (lf 747672308289945608) (lf 3691372583) (lf 3691372583)) (node (lf 185823237144659) (lf 82470620250134) (lf 185823237144659) (lf 185823237144659)) (lf 3350935) (lf 8043681222930297585694))) (node (node (node (lf 110512261177481) (lf 891801246032773128) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974220062870) (lf 675618011847245838) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066907) (lf 16509747236) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 46731190542357) (lf 88520753250326) (lf 46731190542357) (lf 46731190542357)) (node (lf 466993) (lf 9224263827654508593166) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 13556596786) (lf 2105553) (lf 2105553)) (lf 7822122127965194256400)) (node (node (lf 8043618172539944263818) (lf 630578717978099720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 59928551710789) (lf 909835981346619412) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827377979451) (lf 135247850012740) (lf 69827377979451) (lf 69827377979451)) (lf 7379481341585722294300)) (node (node (lf 11342766217) (lf 74774038855688) (lf 11342766217) (lf 11342766217)) (node (lf 64327403610133) (lf 945838392905187350) (lf 64327403610133) (lf 64327403610133)) (lf 3178773) (lf 7527109346167288709164))) (node (node (node (lf 42333143965709) (lf 909815644810723340) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232283) (lf 693632415725469710) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369885) (lf 945864778902454308) (lf 8389369885) (lf 8389369885)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 10805477412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2105505) (lf 82471156891668) (lf 2105505) (lf 2105505)) (node (lf 136355549610152) (lf 13288505414) (lf 136355549610152) (lf 136355549610152)) (lf 6862891440528599253016)) (node (node (lf 1302559) (lf 74769206771720) (lf 1302559) (lf 1302559)) (node (lf 12322848423588720590862) (lf 7305604289999667413014) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727329366077) (lf 1126035154961088620) (lf 68727329366077) (lf 68727329366077)) (lf 9371783744745506291740)) (node (node (lf 12819226791) (lf 1107960283043561480) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415303) (lf 747682203894595610) (lf 135804250415303) (lf 135804250415303)) (lf 3293467) (lf 7822239241346715402292))) (node (node (node (lf 7527046286980775231620) (lf 88520216051726) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8389107771) (lf 7453232281387094294542) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 11140628518) (lf 6376054863) (lf 6376054863)) (lf 3277173)) (node (node (lf 13745439023113) (lf 2105412) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512367419398) (lf 7784923156) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13577380161132188794928) (lf 108856349327410) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9150395792063801491480)) (node (node (lf 1318945) (lf 9224047651573859532808) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 7453232285785140805654) (lf 5436465169) (lf 5436465169)) (lf 9445881521099733975230) (lf 6862999530218191224862)) (node (node (lf 168229171806259) (lf 76973598867468) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385289) (lf 84669643505690) (lf 5973385289) (lf 5973385289)) (lf 3162419) (lf 8043735278220454035508))))) (node (node (node (node (node (lf 1204357) (lf 8043618185729653817398) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 108861046964236) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 84670180524058) (lf 14564384969) (lf 14564384969)) (lf 3326259)) (node (node (lf 43432789811215) (lf 88520216379406) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 9224119712466432475150) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 11141021734) (lf 8523603999) (lf 8523603999)) (lf 3408249)) (node (node (lf 48929945329673) (lf 13557047370) (lf 48929945329673) (lf 48929945329673)) (node (lf 14362984647) (lf 909818389160312852) (lf 14362984647) (lf 14362984647)) (node (lf 1675407239156768852) (lf 135247849619506) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 8043681219631762702360)) (node (node (lf 1319071) (lf 693629116653715464) (lf 1319071) (lf 1319071)) (node (lf 14027448525) (lf 108861718052886) (lf 14027448525) (lf 14027448525)) (lf 2105599) (lf 6863008537417445982238))) (node (node (node (lf 13745036271623) (lf 9372081028500401651824) (lf 13745036271623) (lf 13745036271623)) (node (lf 101717107859607) (lf 9529622542) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 91266713174052) (lf 50033349713947) (lf 50033349713947)) (lf 3293509)) (node (node (lf 82209907429036952849055752) (lf 17247862804) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325103) (lf 1107963581577969678) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 909818391979180070) (lf 1827033) (lf 1827033)) (lf 3359103)) (node (node (lf 1270064576834289691) (lf 10805477444) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 181425459019851) (lf 115454224252948) (lf 181425459019851) (lf 181425459019851)) (node (lf 136356019486902) (lf 108859436351556) (lf 136356019486902) (lf 136356019486902)) (lf 9297870667660967264284)) (node (node (lf 11678318759) (lf 9127215112) (lf 11678318759) (lf 11678318759)) (node (lf 120410819158163) (lf 82470620397590) (lf 120410819158163) (lf 120410819158163)) (lf 3178761) (lf 8855419026968287068190))) (node (node (node (lf 900812294652502148) (lf 725162012774154252) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825541145) (lf 7305586271203111387150) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 115454224252964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227987)) (node (node (lf 1243039680132481045) (lf 17248239642) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564833) (lf 945833994858676238) (lf 1564833) (lf 1564833)) (node (lf 581671) (lf 16778215474) (lf 581671) (lf 581671)) (lf 7379409277394614468624)) (node (node (lf 33537051025429) (lf 6124958618387998687240) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551661581) (lf 1107996566926999572) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204578660539) (lf 945864781184254022) (lf 140204578660539) (lf 140204578660539)) (lf 8043591149838238384156)) (node (node (lf 11068532865974057410572) (lf 74774575874056) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14497259730) (lf 10335059994) (lf 14497259730) (lf 14497259730)) (lf 3211543) (lf 9297996777246626889772))) (node (node (node (lf 112711552835723) (lf 141296640360460) (lf 112711552835723) (lf 112711552835723)) (node (lf 138001394393243) (lf 891790796242845710) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832804045) (lf 1107996566926999588) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 100615582834835) (lf 141304022384676) (lf 100615582834835) (lf 100615582834835)) (node (lf 178125984563269) (lf 84666958954516) (lf 178125984563269) (lf 178125984563269)) (node (lf 1639371844329504812) (lf 135253487173706) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6862900447727854010392)) (node (node (lf 52228882915343) (lf 74774038609928) (lf 52228882915343) (lf 52228882915343)) (node (lf 13893198023) (lf 747680004066017302) (lf 13893198023) (lf 13893198023)) (lf 140754468946140) (lf 8043744272225569259548)) (node (node (lf 3288670225) (lf 76968230027276) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164807) (lf 10335322138) (lf 135804116164807) (lf 135804116164807)) (lf 3195173) (lf 8043618184630142189620)))) (node (node (node (node (lf 9396355205) (lf 8043708259921224646714) (lf 9396355205) (lf 9396355205)) (node (lf 1507509) (lf 9396191244) (lf 1507509) (lf 1507509)) (node (lf 16711885013) (lf 7748542322750639390746) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 783713206245908618) (lf 1125988427059118094) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12684992669) (lf 111060204470286) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 945847186716246054) (lf 14967070879) (lf 14967070879)) (lf 3506553)) (node (node (lf 119307280507017) (lf 17248698450) (lf 119307280507017) (lf 119307280507017)) (node (lf 12101460469257547055112) (lf 409620) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523817079) (lf 108858899480626) (lf 8523817079) (lf 8523817079)) (lf 6346391615862070296604)) (node (node (lf 160531650773029) (lf 74771354386440) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027432081) (lf 10067279894) (lf 14027432081) (lf 14027432081)) (lf 3162371) (lf 7600896314765679738910))) (node (node (node (lf 22541666230281) (lf 88519813005320) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322663) (lf 909805195020632078) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 409636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457353)) (node (node (lf 7674638256168252850312) (lf 725164212468531222) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325175) (lf 78073110757390) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 9076743931454231822374) (lf 1810649) (lf 1810649)) (lf 3506559)) (node (node (lf 102814874558603) (lf 108862456627270) (lf 102814874558603) (lf 102814874558603)) (node (lf 119860593524939) (lf 108856349327380) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528440393785) (lf 1107996566926999620) (lf 66528440393785) (lf 66528440393785)) (lf 8043537106642709839900)) (node (node (lf 26940786663461) (lf 115457848393736) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661972979858) (lf 7453376400973216923670) (lf 117661972979858) (lf 117661972979858)) (lf 3244301) (lf 7379508369780556333096))) (node (node (node (lf 13624254603) (lf 747686058225090572) (lf 13624254603) (lf 13624254603)) (node (lf 12416639129) (lf 675618017215954958) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 111055641018404) (lf 1810525) (lf 1810525)) (lf 3391829)) (node (node (lf 30238650343447) (lf 88521021751322) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548449) (lf 1107963581578510350) (lf 1548449) (lf 1548449)) (node (lf 2040009) (lf 884804) (lf 2040009) (lf 2040009)) (lf 9371720687753653223440)) (node (node (lf 103914386186381) (lf 7305550239107557474312) (lf 103914386186381) (lf 103914386186381)) (node (lf 120960239378634) (lf 135247849947156) (lf 120960239378634) (lf 120960239378634)) (node (lf 138555311210682) (lf 945866980207509578) (lf 138555311210682) (lf 138555311210682)) (lf 7600896313666168111132)) (node (node (lf 103365905588364) (lf 891787500258377736) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232641470487) (lf 909811792090529818) (lf 52232641470487) (lf 52232641470487)) (lf 3424537) (lf 9372026947921477763116))) (node (node (node (lf 112710479093893) (lf 725162012908371982) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004373065261210) (lf 78073110495246) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 1108000964973576228) (lf 14832738461) (lf 14832738461)) (lf 3309933)) (node (node (lf 118209782210711) (lf 945847192018108454) (lf 118209782210711) (lf 118209782210711)) (node (lf 5302198343) (lf 294932) (lf 5302198343) (lf 5302198343)) (node (lf 16174932143) (lf 135254024044626) (lf 16174932143) (lf 16174932143)) (lf 7379454317788934766616)) (node (node (lf 105014032031887) (lf 6124994647185017716744) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893197967) (lf 909809593067274262) (lf 13893197967) (lf 13893197967)) (lf 14093889002893577470014) (lf 9371927859933582409756)) (node (node (lf 11879702673) (lf 76973598736396) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 10335649818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326245) (lf 9150485879449511854132)))) (node (node (node (node (lf 4764803079) (lf 9298140900131284402234) (lf 4764803079) (lf 4764803079)) (node (lf 34638307680295) (lf 76973598982156) (lf 34638307680295) (lf 34638307680295)) (node (lf 9150562459341049888920) (lf 84670180851738) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3473729)) (node (node (lf 927837191354310794) (lf 270356) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341815) (lf 135249460641806) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 945847186716393510) (lf 17114587343) (lf 17114587343)) (lf 3244411)) (node (node (lf 972878685320454280) (lf 17248993398) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119310502125705) (lf 14093533204) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523800631) (lf 111057922768946) (lf 8523800631) (lf 8523800631)) (lf 7379409283991684235292)) (node (node (lf 30239321546759) (lf 1107960283042971656) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728595) (lf 891795194289471510) (lf 1728595) (lf 1728595)) (lf 3293443) (lf 9150422816960100646942))) (node (node (node (lf 9740205152083120300038) (lf 17248092168) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1107989974287310998) (lf 1107963581577723918) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 138003542139083) (lf 14093533220) (lf 138003542139083) (lf 138003542139083)) (lf 3244363)) (node (node (lf 14161240211) (lf 88520752775190) (lf 14161240211) (lf 14161240211)) (node (lf 516153) (lf 891790798793261070) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 1125991174495895590) (lf 1777873) (lf 1777873)) (lf 5829873768000938803216)) (node (node (lf 6862900449933387776138) (lf 17247928428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1679437) (lf 7785185300) (lf 1679437) (lf 1679437)) (node (lf 1153058410315055288) (lf 7785513028) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9371720694350722990108)) (node (node (lf 11879653543) (lf 137448081276936) (lf 11879653543) (lf 11879653543)) (node (lf 64327135158341) (lf 909809595886157846) (lf 64327135158341) (lf 64327135158341)) (lf 3457297) (lf 9298077839840896450600))) (node (node (node (lf 909811796654784651) (lf 88520081833996) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16711622809) (lf 84671925010446) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 135247849619492) (lf 6241869853) (lf 6241869853)) (lf 3539287)) (node (node (lf 47832447000599) (lf 108862456250404) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 82466727706644) (lf 2105529) (lf 2105529)) (node (lf 16712081577) (lf 111063962566726) (lf 16712081577) (lf 16712081577)) (lf 8855355968876922372112)) (node (node (lf 990895282853224602) (lf 9076437670186895654920) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 120960239378572) (lf 84672461881366) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727732019293) (lf 1107996566927343690) (lf 68727732019293) (lf 68727732019293)) (lf 8855274910680699322396)) (node (node (lf 11142112670088899641358) (lf 9224281838754483224584) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 103367511432038939215151126) (lf 1107970178647621658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163) (lf 9297996778346138517550))) (node (node (node (lf 7526974222789667537028) (lf 10805690382) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1548349) (lf 747675606824828942) (lf 1548349) (lf 1548349)) (node (lf 6376087631) (lf 135247850012708) (lf 6376087631) (lf 6376087631)) (lf 3506545)) (node (node (lf 963870386419859607) (lf 2105394) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 47834057990151) (lf 111055640756244) (lf 47834057990151) (lf 47834057990151)) (node (lf 16107815086) (lf 16778215532) (lf 16107815086) (lf 16107815086)) (lf 7379508360984463310872)) (node (node (lf 8191210140627843104918) (lf 7453160220494521352200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8191291231262545068174) (lf 1107967979624366102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114816759) (lf 7527046288075924013086)) (node (node (lf 1378133375436881971) (lf 9395535884) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1777753) (lf 84666959151130) (lf 1777753) (lf 1777753)) (lf 3522857) (lf 7822347327737772490804)))) (node (node (node (node (lf 2617434119) (lf 9298140910026889052236) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 675618010907705358) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232909905995) (lf 91264028819492) (lf 52232909905995) (lf 52232909905995)) (lf 3178821)) (node (node (lf 82208726765350394861289480) (lf 10805084180) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228309023) (lf 909805195020877838) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 1125991174495567910) (lf 778321) (lf 778321)) (lf 3416479)) (node (node (lf 50031738724379) (lf 108862456250418) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 16778215444) (lf 1663051) (lf 1663051)) (node (lf 136905775308983) (lf 115456506216498) (lf 136905775308983) (lf 136905775308983)) (lf 7895918118056491204636)) (node (node (lf 3691307015) (lf 7748380183268449107976) (lf 3691307015) (lf 3691307015)) (node (lf 185823505580115) (lf 82471157121046) (lf 185823505580115) (lf 185823505580115)) (lf 3449251) (lf 7822338308443889827870))) (node (node (node (lf 110512261243017) (lf 88519813791752) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 6124994650483552600078) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 16778215460) (lf 138003407855819) (lf 138003407855819)) (lf 3457357)) (node (node (lf 46732801155093) (lf 88520753315862) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788214909369626001440) (lf 909805197302775822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 14093533234) (lf 1712289) (lf 1712289)) (lf 8043483056850111528976)) (node (node (lf 8043618171440365453450) (lf 639585915219591176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 108858899480596) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727731871803) (lf 1126035154961088580) (lf 68727731871803) (lf 68727731871803)) (lf 8043564128240474112028)) (node (node (lf 828759099802173576) (lf 74774575726600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 64327135043605) (lf 82471157596182) (lf 64327135043605) (lf 64327135043605)) (lf 3195157) (lf 7822257251347178405932))) (node (node (node (lf 42334217707533) (lf 945844441829752844) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576115739) (lf 747675606019506190) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 108858899480612) (lf 14832853205) (lf 14832853205)) (lf 3375457)) (node (node (lf 10256777031044749778950) (lf 17247928356) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9445588753034933305504) (lf 84664811470868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930637) (lf 135253218738246) (lf 68727060930637) (lf 68727060930637)) (lf 7379400274593406222360)) (node (node (lf 17044242358287) (lf 9126969352) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912858300615) (lf 7453178242589612261398) (lf 114912858300615) (lf 114912858300615)) (lf 114852675792889672658288700) (lf 7822320292945868685340)) (node (node (lf 11745419407) (lf 639588115316588556) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 7453232287984164061210) (lf 119311441649815) (lf 119311441649815)) (lf 3391773) (lf 7896026217641687826484))) (node (node (node (lf 7527046286980976582788) (lf 891801246435426318) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094074909) (lf 7748380186566983991310) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 108862791794726) (lf 8523604055) (lf 8523604055)) (lf 3309941)) (node (node (lf 31337759301653) (lf 13288128545) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393167559) (lf 137447141048340) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974481) (lf 111055641018418) (lf 1974481) (lf 1974481)) (lf 7379517368183718068248)) (node (node (lf 270367) (lf 84671522357256) (lf 270367) (lf 270367)) (node (lf 5436448841) (lf 7748380190965030502422) (lf 5436448841) (lf 5436448841)) (lf 1056895) (lf 7379508364282998194206)) (node (node (lf 31339638579237) (lf 91268860657676) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901717) (lf 84670180376602) (lf 8120901717) (lf 8120901717)) (lf 3195187) (lf 8855392017465150701620))))) (node (node (node (node (node (lf 1204363) (lf 8043681238323460374586) (lf 1204363) (lf 1204363)) (node (lf 12617973941) (lf 111060070252556) (lf 12617973941) (lf 12617973941)) (node (lf 16711885015) (lf 1107970178647883802) (lf 16711885015) (lf 16711885015)) (lf 3359031)) (node (node (lf 43433863553039) (lf 78073983500302) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107357) (lf 9529868302) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 135251071254566) (lf 14967070935) (lf 14967070935)) (lf 3424633)) (node (node (lf 84628054252200188107210772) (lf 17248632906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 945847186716147732) (lf 1646665) (lf 1646665)) (node (lf 1675405039931916340) (lf 137447141310514) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7822338305145354944536)) (node (node (lf 1319069) (lf 9224065665972369047560) (lf 1319069) (lf 1319069)) (node (lf 14027448521) (lf 111060741341206) (lf 14027448521) (lf 14027448521)) (lf 2105597) (lf 8043600158137004769310))) (node (node (node (lf 22541129293831) (lf 88520216551438) (lf 22541129293831) (lf 22541129293831)) (node (lf 135802102669479) (lf 78068681179150) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 91267250044964) (lf 67626072694811) (lf 67626072694811)) (lf 3342661)) (node (node (lf 79724190736521) (lf 10805477396) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325087) (lf 891790796243107854) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 9076707902657212792870) (lf 1827025) (lf 1827025)) (lf 3383707)) (node (node (lf 87421711769747) (lf 17247928388) (lf 87421711769747) (lf 87421711769747)) (node (lf 120410416455883) (lf 7248166932) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654554370230) (lf 1107994367903711300) (lf 139654554370230) (lf 139654554370230)) (lf 9371657643955939688476)) (node (node (lf 12215189671) (lf 9127362568) (lf 12215189671) (lf 12215189671)) (node (lf 120410953375891) (lf 82471157268502) (lf 120410953375891) (lf 120410953375891)) (lf 3211529) (lf 9150566932148176764958))) (node (node (node (lf 900812294652559497) (lf 725164211797442572) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 7453160223793056235534) (lf 8120639529) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 7248166948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277139)) (node (node (lf 1243039680132513813) (lf 891801247240732698) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105535) (lf 9076743918260092289038) (lf 2105535) (lf 2105535)) (node (lf 2040049) (lf 13288128580) (lf 2040049) (lf 2040049)) (lf 7526983229984559317008)) (node (node (lf 51129237069845) (lf 78074452492296) (lf 51129237069845) (lf 51129237069845)) (node (lf 100344827939109294114947084) (lf 115455969345556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654890217690) (lf 108859436662854) (lf 139654890217690) (lf 139654890217690)) (lf 6863008536317934354460)) (node (node (lf 103365905588364) (lf 1107960283043233800) (lf 103365905588364) (lf 103365905588364)) (node (lf 14765695186) (lf 84665751076890) (lf 14765695186) (lf 14765695186)) (lf 3277079) (lf 9150503889449974857772))) (node (node (node (lf 86321394720901) (lf 1107974028415385612) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001528610971) (lf 909805195020763150) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353237) (lf 1126010965704917028) (lf 16980353237) (lf 16980353237)) (lf 3514795)) (node (node (lf 118207768879251) (lf 11141390374) (lf 118207768879251) (lf 118207768879251)) (node (lf 178126521434181) (lf 84669643309076) (lf 178126521434181) (lf 178126521434181)) (node (lf 1639378441399271468) (lf 137452510462026) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7379409281792660979736)) (node (node (lf 52231030431771) (lf 1107960283042840584) (lf 52231030431771) (lf 52231030431771)) (node (lf 113813078204559) (lf 10066624534) (lf 113813078204559) (lf 113813078204559)) (lf 1153060609606779068) (lf 8855419025868775440412)) (node (node (lf 7583703081) (lf 9395404812) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 108861986488346) (lf 118211661586583) (lf 118211661586583)) (lf 3227941) (lf 9297996781644673400884)))) (node (node (node (node (lf 1006706695) (lf 8043744288718243676218) (lf 1006706695) (lf 1006706695)) (node (lf 1540277) (lf 891789696731332620) (lf 1540277) (lf 1540277)) (node (lf 14564368537) (lf 909811794909413402) (lf 14564368537) (lf 14564368537)) (lf 3375425)) (node (node (lf 927828394321764490) (lf 88521021014036) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16980091053) (lf 115458251046926) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 91266713272358) (lf 14967038159) (lf 14967038159)) (lf 3539321)) (node (node (lf 828750302635278472) (lf 1319020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12101460473106039095304) (lf 557076) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121147479) (lf 108859436351538) (lf 8121147479) (lf 8121147479)) (lf 6420178592157042720796)) (node (node (lf 160532187643941) (lf 909801896485879816) (lf 160532187643941) (lf 160532187643941)) (node (lf 16174948553) (lf 135249997512726) (lf 16174948553) (lf 16174948553)) (lf 3195139) (lf 7896044219945569435678))) (node (node (node (lf 40133852274697) (lf 725162012505718792) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968320663) (lf 945833992576466958) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 557092) (lf 121510733439179) (lf 121510733439179)) (lf 3539273)) (node (node (lf 7674638256168252833928) (lf 88520752660502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226783) (lf 1107963581578117134) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 9224317884044176670758) (lf 1810641) (lf 1810641)) (lf 3539327)) (node (node (lf 120409073885339) (lf 945866983227408458) (lf 120409073885339) (lf 120409073885339)) (node (lf 113263389532298) (lf 111055641018388) (lf 113263389532298) (lf 113263389532298)) (node (lf 13872528070710259286072) (lf 1126010965704917060) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 6862963500321660567580)) (node (node (lf 31338833174565) (lf 9127690248) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860996235410) (lf 891795196839772182) (lf 119860996235410) (lf 119860996235410)) (lf 3211535) (lf 7822230227550390878248))) (node (node (node (lf 10403045515) (lf 10805673996) (lf 10403045515) (lf 10403045515)) (node (lf 16711622839) (lf 9076473702282449567758) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 115454224400420) (lf 6241869909) (lf 6241869909)) (lf 3473749)) (node (node (lf 47830836387863) (lf 1318948) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 9224480000436622770190) (lf 2105533) (lf 2105533)) (node (lf 2039977) (lf 950340) (lf 2039977) (lf 2039977)) (lf 7822230214356251344912)) (node (node (lf 121506572230797) (lf 7453124191697502322696) (lf 121506572230797) (lf 121506572230797)) (node (lf 114362968260748) (lf 135247850012692) (lf 114362968260748) (lf 114362968260748)) (node (lf 139654822838458) (lf 9076743951245441122378) (lf 139654822838458) (lf 139654822838458)) (lf 7822257242551085383708)) (node (node (lf 12617883788) (lf 7748542312855034740744) (lf 12617883788) (lf 12617883788)) (node (lf 65426781003847) (lf 945840589646364698) (lf 65426781003847) (lf 65426781003847)) (lf 3473689) (lf 9372080991117006307372))) (node (node (node (lf 112711552835717) (lf 725164211931660302) (lf 112711552835717) (lf 112711552835717)) (node (lf 1126004373065261210) (lf 1107963581577854990) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353181) (lf 1126015363751493668) (lf 16980353181) (lf 16980353181)) (lf 3285391)) (node (node (lf 819742003801809042) (lf 91270270582822) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 5839069255) (lf 3355738132) (lf 5839069255) (lf 5839069255)) (node (lf 17114456239) (lf 137453047332946) (lf 17114456239) (lf 17114456239)) (lf 7527046284777389129752)) (node (node (lf 122606218043535) (lf 82472499068936) (lf 122606218043535) (lf 122606218043535)) (node (lf 14966972615) (lf 945838390623109142) (lf 14966972615) (lf 14966972615)) (lf 115457138711704186634616894) (lf 6862945487022662680606)) (node (node (lf 11879686289) (lf 82472767504396) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 10335715354) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407) (lf 9298059832039456702516)))) (node (node (node (node (lf 1543626759) (lf 9371927876426256826426) (lf 1543626759) (lf 1543626759)) (node (lf 34638307680279) (lf 891789699281633292) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 1125984577426194458) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 1187857) (lf 1318932) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 137448483930126) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 91266713419814) (lf 14966972575) (lf 14966972575)) (lf 3277179)) (node (node (lf 1269787) (lf 16778535034) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 884756) (lf 13490512009) (lf 13490512009)) (node (lf 7986667575) (lf 1107996566926999602) (lf 7986667575) (lf 7986667575)) (lf 7526983236581629083676)) (node (node (lf 3691323431) (lf 1125974681820889096) (lf 3691323431) (lf 3691323431)) (node (lf 50033618231379) (lf 909809593067388950) (lf 50033618231379) (lf 50033618231379)) (lf 3318163) (lf 9297996769550045495326))) (node (node (node (lf 9740205152083657170950) (lf 88519813251080) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1107986675685179542) (lf 1125977980355641358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066955) (lf 884772) (lf 122610245066955) (lf 122610245066955)) (lf 3260747)) (node (node (lf 115459056910483) (lf 88520752922646) (lf 115459056910483) (lf 115459056910483)) (node (lf 516145) (lf 891790799330131982) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 557106) (lf 2105561) (lf 2105561)) (lf 6862891436130552741904)) (node (node (lf 8043492070650799079562) (lf 137449758998636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535388921925) (lf 135247849619476) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056315) (lf 135247849947204) (lf 2056315) (lf 2056315)) (lf 6715398554930970476572)) (node (node (lf 101716168335497) (lf 74771354501128) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734814781461) (lf 9076707893861119770646) (lf 46734814781461) (lf 46734814781461)) (lf 3490065) (lf 6862999537914772619308))) (node (node (node (lf 1155085) (lf 141296639967244) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 693632412504244238) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 137447141310500) (lf 8389369933) (lf 8389369933)) (lf 3391835)) (node (node (lf 30238650327047) (lf 115459526115364) (lf 30238650327047) (lf 30238650327047)) (node (lf 1450145) (lf 82467935666196) (lf 1450145) (lf 1450145)) (node (lf 16174882985) (lf 115462009143366) (lf 16174882985) (lf 16174882985)) (lf 9298077826646756917264)) (node (node (lf 8117414157133615939724) (lf 9224011622776840503304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 693636809342795798) (lf 1695823) (lf 1695823)) (node (lf 68727732019261) (lf 115456506429522) (lf 68727732019261) (lf 68727732019261)) (lf 9150422815860589019164)) (node (node (lf 11879702695) (lf 945830696323792904) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 1125984577425539098) (lf 119311441748167) (lf 119311441748167)) (lf 3244315) (lf 9371783754641110941742))) (node (node (node (lf 7527046280383705464964) (lf 17248141326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094124077) (lf 747675608032788494) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 137447141703716) (lf 8523604059) (lf 8523604059)) (lf 3539313)) (node (node (lf 963870386419851410) (lf 557089) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 5302181895) (lf 115454224138260) (lf 5302181895) (lf 5302181895)) (node (lf 17047339182) (lf 16509747316) (lf 17047339182) (lf 17047339182)) (lf 7822230218754297856024)) (node (node (lf 8191210140627843104910) (lf 675614718681071624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1712209) (lf 91269531746326) (lf 1712209) (lf 1712209)) (lf 17114816703) (lf 8043555122140730982430)) (node (node (lf 168228903354419) (lf 76969169682444) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401673) (lf 891797393312727066) (lf 5973401673) (lf 5973401673)) (lf 3391789) (lf 9298086853637220974644)))) (node (node (node (node (lf 4764917767) (lf 9372026965513663807564) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 693632409685622798) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 891803990382395428) (lf 52232909905947) (lf 52232909905947)) (lf 3195205)) (node (node (lf 82209907356971112272592904) (lf 8657600532) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228243487) (lf 945833992576712718) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 891803992932794406) (lf 1056857) (lf 1056857)) (lf 3441021)) (node (node (lf 50031738740763) (lf 17247862834) (lf 50031738740763) (lf 50031738740763)) (node (lf 1486237360290627659) (lf 4563812372) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140204310192311) (lf 1126015363751493682) (lf 140204310192311) (lf 140204310192311)) (lf 8043492070646436053020)) (node (node (lf 10846928735012546469894) (lf 747672312182259720) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 185823505596499) (lf 1107967979624480790) (lf 185823505596499) (lf 185823505596499)) (lf 3482023) (lf 8043699237328807100446))) (node (node (node (lf 756688309946753156) (lf 1125988426656464904) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655833) (lf 82472901722126) (lf 3825655833) (lf 3825655833)) (node (lf 120410684874907) (lf 4563812388) (lf 120410684874907) (lf 120410684874907)) (lf 3539279)) (node (node (lf 46732801187861) (lf 1125988427595989014) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 909805197839646734) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 884786) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371648630159615164432)) (node (node (lf 8043618172539877081226) (lf 5534662808028219293704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 59928551710733) (lf 108859436351508) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827243499579) (lf 909835983628353606) (lf 69827243499579) (lf 69827243499579)) (lf 6862999529118679597084)) (node (node (lf 1417261) (lf 1125974681821003784) (lf 1417261) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 1107967979624955926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277077) (lf 8043618180232095678508))) (node (node (node (lf 42334217805837) (lf 1157540562351046668) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624193450011) (lf 9529753614) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853197) (lf 108859436351524) (lf 14832853197) (lf 14832853197)) (lf 3408225)) (node (node (lf 10256777044238889312262) (lf 135247849357345) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 46734412161093) (lf 747682203089190932) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930605) (lf 137452242026566) (lf 68727060930605) (lf 68727060930605)) (lf 7526974227183351070744)) (node (node (lf 34636696870935) (lf 74770146295816) (lf 34636696870935) (lf 34636696870935)) (node (lf 14027448523) (lf 693636813235109910) (lf 14027448523) (lf 14027448523)) (lf 114852675792889672121417788) (lf 8043681221830785957916)) (node (node (lf 855780697969049742) (lf 6124958620587021942796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631495) (lf 747682207786909722) (lf 122609976631495) (lf 122609976631495)) (lf 3490077) (lf 8043600170231632674868))) (node (node (node (lf 1171471) (lf 909815644944941070) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 747675610717143054) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 111061815083046) (lf 6376054815) (lf 6376054815)) (lf 3342709)) (node (node (lf 48929945346069) (lf 13288874054) (lf 48929945346069) (lf 48929945346069)) (node (lf 117661570236615) (lf 11140382740) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727597867093) (lf 115454224400434) (lf 68727597867093) (lf 68727597867093)) (lf 8043618169236979400728)) (node (node (lf 270365) (lf 693629112761401352) (lf 270365) (lf 270365)) (node (lf 7583965257) (lf 9076545764274534137878) (lf 7583965257) (lf 7583965257)) (lf 1056893) (lf 7822230222052832739358)) (node (node (lf 29140480991253) (lf 747674507313201164) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 1125984577425653786) (lf 5973286937) (lf 5973286937)) (lf 3227955) (lf 9150539922645040398388))))))
set_option maxRecDepth 524288 in
private def p22568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23d61db86788133003c04c85910b5a018234ec2010d2707dc348cd7503211a261da839a8d031684356467b86ae0c8233cc39b0ce7362c174466f83ee19ae2e280de8cd30cfc1904667884a0e7a1c8c0b5072105a60be81688b6b06042da414b82fe052a32dc17f1b2d183602988f4885715fc21545318b0214c2297c5810a5d05260bf81488adf15f42b745718afa15c22b6c57d0ad902760c1809c813f060c04f40a583060292085c1810215041e0c0810682130604084455d8afe15722afc57f0abd166630685988c0b183430245c98c1a17222e1c60d0b8516a630685a88bb7196c2ed45c18cb6170231ec6730c79194e34486528caf1a7432b46658cde19ea2ecc66f0bb116fe33785be8cc71a0433545ad8d0216b22d3c6930b4d19863488678894319a4250465f8cc6128232ec6610941185e32f84a08c2b197425042bd8c2e0af22c6c615057900062c680008b33166400040a38306028a32cc4890cb113ee0c486668143060c050428b8b0613ea128c251051502be0c580ae815b062c05640ab831602aa0abc18702ad05e60c2817882eb06140ba41e78b06079a08ac189022904460c481108227062408945698b0e15a229ac5890a6905ce0c2817282ef06140bb457b8b0a15ea2b3c5870acd15962c3856483e7062c0f940e9831203a2309c1b3057a184c2f9c6890be5186615e84a10cca1862307c60f0579186e15e861b0c3137161b883049af7012405380768d4f02c40b58dc48bf31a9c2fc47cf8a4608bc3e745938b2600022c7c58f000135be16d84bb05b202b400580aa91eb10fc19948178b0e161421e85468d2f19bc34b480b896212a422580b508891eae21483248edb02c40b580f6824f01d4093808c8eb7161c3e5880b0a722022043c085010e1de239ac15d002e16c604480011ade16c21c8c13f0762124c0bc41f3872207cc0564659870a35ea2f0c38b08be12fa27cc58309f105660c3815888570a0c2af40e981d20934333416982d210ac32c85e08b6b092420084a10b6a041a333c4090225177e33a85b78cce16da050c1e9070602822b0c04b1bad052e22d814b0bbe1582393c3e701e1177e35086670bbd1b36366876d0eb6047c39346cd8d9a1e6408d881689c3231448c826111e907363e584e103991b3608e81190f551afe1308d7e839b161416c82cf10c6073439a86bf00be1b3239ac05b00ba1cd26f2c2cf058e09aa6f1c3a1078137660c0845b0172052a2e6c6890b99247e25d82db05b2022c05648d98c260af2452c58b025918260c0810b014a168e2e686890b65088e34782230b461822303c6a70c0d209625b82db05aa002c08a45d18cce1742410c0510011052e141814a903f162c2c481ab09b516d62e686890cc1167e2cf85b48cb3168c32c47f387361f366be81f6806b025c01a44e18b16161c2c287cd09c220923e7c3ef0a41138627087ce8f9b162c2c284dd09c61f323e5c5850b16207c2c388210fe6137c6ec87ca8fe7247c46c85851bc61fcc0ff88a49bc70b5416782069bc30ba46efcdc9031d16e62d185b89bbb0b946e4818c8ce3167c3384ddb801607426ecc2d9059e07226ebc0b500113756345862d8ce618b26e9c00b001117d62d185f49ba3013400444fb83d20e0c27d4dcf8d0a1a6e34e869a9b9b0b843138dcb8b3606426e4c5eb0c4b196c31245d38b46174a6e3c5dd0d093716027813e9b870e7c323c0010c8e19bc2c94dc18b16161427845a58d2216926dfc3e7060936f605a804f001136ee10281909b73108c1ce44958b0a125425f4db7857a14bc2ce8612825b16142794129825a04a40044155830e05526dac4a10ade1a9432e413b830e118c09d4db3830e0a1c15182dc9b6307ac0e64daf8096002209dc489097d04e609d80070271215e42a885705b936b625484ab05b935ee19383748c23184415e46879b5a0af2332c5a30cd117166bd85c48b3b167434345f78d3a17da326c69d0c9916862d08665094136b630786a58d4e1a926d5c6930b8936a6637842518cd23961ce884b824a19142ebc6810bad18ce31985c49093212c42482dc91c7238c47282dc80cb0194004428b85160822087c189021d05c60c281709b4f23d447982dc8aef15dc2794da5854609a26d1c39f0c6b18d42e24899912e226416e46338d2618ca6d0c39d1b3f0c8c6cec61d0c89365e1418d968c171a9c3054d9b8aea149a6ccc57509e115ce2be85729b2f15fc22d82bd029618442eec69d0bb936562c184f9057a19c433986148d2b1a0434a46518d4e1942324c39d0b2f192428485970cf9364e1f285248b8f19bc2e34d9180160d522cac0010b2e16522eac15d024a02242ea85af8d2616ba6c7c3e701ed35c66b883248b2316440004d8d858e161c2c282cf04d2152231ac6930c85187634086348bdb187434885fa8b37166c2f64d8b9aca19026aec0011aba06422ddc6910b7536260a181229b0f140427f8d8583f235f41ce4d838cb619226c0c66f0c8d35fe1cf81fb1afb192432d86029af71a4c2fe4d798286031a6bbc21b03f535d62fd85e38d22178a6b9c20103f116ae34885aa8c0319bc3004d71800218d46b7c6810b2135b602480909ad7359c17246398cb618e26b4c33b0645359e3188d658d2218726b1c049014e02426b0c18f1abf00046aec5e30d2216321bfc0490011079e1bf81e709f1) (ReplayFast.packedGroup 6 0x12c63868777023a1dca254c0a700810b1e16387fc86a30c1431083571d210ca6005856085b308640fb42d58c4a0b9a167c3eb046504be40a81190ed504a6094812f120d09be1f383b0825f0b5447d84bb025212c41a683291222162c2c284f309e20b6416781c9025e002c412891f106a09bc1a884df0e121b54017802d103213443d943518b0a162c27884f3123e12ec09484b1069a161c38586d7005e00b440c84d10f6909be41a82cf05b2072436586ef005e00b46ee412f897604a425882d504de0d34025832900121584097890d12323794405842306a10b1e26f87b884df0ca409484bb096212a416782c71b1a231448c844b04de10a41a683518b0e1f2c40e853b0eb50ca6488833b11f504be2c385850a8e15246c6804b025e01ea16ac91110a20cfc16385850b1613c41ab8329059e0b5416c85870a92369c2a38257082e04a425d84b106a216243e5831f0c6e18040fd82130a2a148c48a43298baa0b3c16c81d1025212ec25883510b0a162c27883570b12161c16a82c70d7e1cbc49c88e310d2070c19087c90f8e0ca4318472f8e5e154c488472f825212ec2588351059e0b640e8858711a21f2235fc5850b1613c41ab893511ba249c43281c3064218c42f18d65031a0b94183881e8bab0b6416a82cf058e175419f885706761756491833d10c5140e0058d7a89c3140427f8de0896f10941ce43918b3a1972195c30705cd08261da82e683bf18040fb41298252162c2c28ea509e624040ef820909822452194c50105b7178c0c842098b12161425b84a90f9d073621386be825b014404a41299b82082420b812902ae0d5c0968817039a22940e984e11166231400b85d4841304a40ab8817059e0b1c198804d04de1384488891910a21d6c1a288fa82af014c21f8330825337040ab836d097612c46e08327016a0d54194812d05b612a41638179072204dc036812882af3704193812d102e161c2c284a9059e0b1c0ba826f09c2073448c88c5116605740ab41cd9b820db443b41698f1e1e1406a86e482af1e443cb85390f3104b66e080b30192205c1ca858b0b0e12ec25884a905b20b3c163826b041200240298051009a0ca419584e1025a05dc0558db102ae073446887bb0f8a1cbc3df877308ae11dc29c811b054205a2104c0b3096e12c41e482cf058e205c135858b0b12161c16c82d5075e10fc19384e1041207246b787bd0f6e1f043e187bb0f8a140c26e89349adf0b3c16c81c9096223440aa807906da35ba757c03f09a20102756c1c900e5206e2ad86189033162c2c3881909be206a468c91111a2070c4284eab840a063a6eecddd11a13aa66b282e683bf162c2c282d9058e077c1b684f09d4f0f241d647cd84021f32752c58b0b0a0d942784ea19b0618947504ea3876a0e62750c3b505ce3a7e73783988bbf0cf447a40eb81d605d2145c28b0bbe028274ec423073d39162118e4485770f4447a41838306197c32e859f0b9a028c15d810a9d3711742254e99855e05da01ec03d04a6045274bc40b08060bfa74ac441016a0eba701c1d31c053a4e07c80449d2318741904e8f860e0c0a746c33b05d20c8c1d98417075d3a2e10981a680c7018c2d685909d13110405a83b09d0f02b403b48cb802e35b242fc85f10ba0b72464c8cb11920b722bbc1db0aed3a161da85089d07086c0fb4e8187da03c2739c3b51c8f39cc310861d06420d5c72383049cff0ed45844e7d800235947324e7b80261662343c6870ae139e630e83229cef388c7024e75882e0e72739c2e1060e0c0c723c3cb1c8d39c61cd8e6f860e0f2c1814e6387ce36fc18183871cc539b626584f49cd7105c733ce67064539a631282e89ccf18c46b282e89ccb0cec1744e6386060ec418984389adb1644721861d1ad939862f681f89cbf07ec03ec6010b2501e603e800300f139761d783ad07ae10e272dc54f0a8e0a242b44e5989da136a72bc31703760c0418181a5034e0f5c27684db1cab093c29a4e2b86c20c4418042c1843a07ea074c00b034e03a4022423b86ae38ac180423784760b0411b41eb80ea07ac14681c89ca7105c1d783b31ca3388c1744e4f802e16626cbc6250c720b946b6cd97064110e62188439097d02a60548d6c9c9b005c2ca4e4b83720692724cd6505c9391e1cd86450c8218746b283211b2e0b82722cd9f073d390e71182e49c8300442c84225837208940d342c38022164a0ebc3251b3a0e720dac2c305a2075c0da8235034538fe30081fa9c7b075c0da81a49c7704dc0c3814f097d38e61dc839a9bef10946fb4e379b3a0c9271ac4d1034d38ce10e8e269c63191c1cd4e2f860a0c0c1ab83071ad60c82716c1b1031938ae1838e069c5308045844d678676381c6b383209c4f08040fb4e259c0e388e6b280009c4308740fb4e1f842638760d581a69c37003c2cc4e1981be171c2c94e17801e165270ac5951c27180c0fb4e118b3218ec190424b835206940b6824b0469383e33884f89c1b197c316830e9c17080c0fb4e098d0a1a6c2ae4e0786760b92702c33b076e0ba2701c213035138063338dff864a37f61e58dfb86ae0c126fcc42506020c0c1ab83cb1bef0c946ce86669beb06ac0d24df3860219146f8c3570c3a0c926f7c0110b2937b66c185ea9bd707740d24de986e20c026f3c1ff0d25375e1dc82030fe5365e18383570601)) (q (ReplayFast.packedGroup 6 0xb140c480ef059e03c2380c3b510c63a8a37ec4c511dd1bb610085530c911bae1e882191bad1b9e0c58185011d1b7626288ec8da7062c0c28367011d1b16440843f10dd1ae60d5803e8d63154c1de82050a1117ce1b2832e8bdf0c2c01345b383fe1baa103c185031202cc39341bd85a60b3416b82c510be0edc42a40278972062c0c384b30312009c35c86b1112e02ec1e486d2813b173446c4027912e009c0c481870dba12e4259809d017e0f2438040bd859a0b14135409d85a60b340c482070de9009e013800b000a000c2f7809d1072009407d88b7017a07fc48d40bd8312061407782131c2a246a04ec003000a009c00585ef037a1b1405c80bd030a0b4c166809d01021b9a04ec02d03ca091404e85b30be606640d946e7840e1df2362c003000a009c00581bd005a17bc1698187059a1b1441b40bd8316061c2cc80011c86189c2f1833505ce01e405e81bf032106f62f782d3030a061c16b8189124e1bc438a872b037a1b9c0d080ef0e920334417802500011b9e0c381850e2a17bc169818b059a023439d808310f21b1610381ff0e8117be169818b030a061c16b8189106203ec01688af01de1b1438a872b037a068404685ef0e751b160c48185106203ec45780ef005a0b4c0c582d701720b543d6877d037a068404687d10bdf020c43842d585a60b34103402785a6062c0c28187059a0b5c1628855004e0b5436287150dce244442142d59086001401382d5019621140c3818b0dda1ae44298189030a03bc10985ef03f6180c312885501760b9a376c0050312061401382d50196211407780030316020401288411052023c046804703422134262837110b117be0028189030a009c16a80cb108a03bc07888550006062c0c38257126a04d435c881d108e1b9c08f872b0ebe06844218923109a1d7426283b710b20f9c42e42d5804e2154169818b030e0b3416b82c510860b5449a86b90dce1c1400042d59086009c42a818b030e17bc35c87030176214c37682d50c0517be421802710aa0b4c16682d7058a247c37386fd109a24544838213033e17bc382c6f110911bf601386e710862154169818b059a0b5c16281890dfa20a40238849124e20740d089068dfb210c013890d0e0601f437688528de335942f182e7017a063a376c0b903e91b9e0c58189035600b40238828804f2154002818b030a061c0c486b10dba1b9c48a8703123e214c37e86f10342011c3768829004e24d4382822f108a38641e5830310b20f4442e83ad0766219a314cea90c51219e71f862305cd1c160c481870dba061437389350e061bf44298705082e001416982c510ce08d407883cb1afe21741f384c110b124d60028003030a061c12b8119026a211a13ec27d05021a4a381c915000a06140c4821301de211449a8e1d0e0524d60c2818901ae03443734703800a06240c2821301de211442a82d3059a0b5c16288491086249c373870501b21c0c4918701017e3582493c0bb0172162a48fc0030316061448f49158316062448a80470019248e25c84b31bc51c160c481850dce00140018187026e1c1408d884692330fa41194915909a00140c281891086245410980ef108a086442949158356000c0c581850312245435886e71232247e0e98083011a210248cc85505a60b3416b82c5109224640cf84c5003a2164261884506060fac43349198be217bc31285e305ce02fc0c749158356215416982cd05ae0b14488c0bb0172162c424490d80460b4c0c5818705ae062435c86dd005a1cac40e8907034206f2483c189030e1b740c28715000a03bc3a480cd108920760c381850e2a062c35c8003011a1cec0418840836f06dc40e8046920317043128595018a00ae01582e691f7109c1cf48dd809e05ac35380b1026a118c0ac41cf862e0c020e5c1cb0596073a468c01b118b0d6470845a383d20e0c27c43f38492100408485a301450fc61f984a507e122ce19b83390cb9126624c8178914b109c1ce48778816100c181486987be0c12432c39b10c7362c173485780a20d9c197485186da0cba115c22b035120d61e8839a904b0ef417380c5103f170c313481d849a069a3f3c301060a121c3f348198b86031a40bc1dd03510d4e1f580f2869f0d4c257834e90170c2c17247d788461f5a404c43d07611dde0dd81a48a8b15143bb47e7880a0b723ebc3251b3a0e7a3eac497093213da3e7c3bd05cd1f2e2e1864a8f8f1f1c17447c9866a0ba23e3cd8b07391f1613581348f87124c0b947c188061ef624782728f7715d429047b7887a0cc23dac33b06411ece02480a70016140c03a828d02a91e7e02883308f33147472a45f781660fa41d641c58bee07123bbc4910eed1e160498091092603b4155804f02e91dde156851f0af5104e209825502291dce20981128ec30fac182475b88be11941d741ef80f601d40f780ac8e5f01341a5832e8e17005c2d78dab011237f407041b98372089c0d341298252398a2f0c1291c7512fe0948e5c887304a421c42dd8252178209dc12902750afe0948db284e704a425f427182520b72107c271057e09ca106c20f05920832384c59b03191b5e09787a88dab046c3ac46cb84c21f9a35fc7d50fae14e43e945d58c4a19f22c5cddf05cd162624282a11b69161e1da86788b0b084c1e58dd68ac31d843cf8119101112ee05a8441026d) (q (ReplayFast.packedGroup 6 0x61c16681d50ee200b40f28245013a1b3404387a50706028c30480b904221e0a051c185030e0b3416b805700b20744258408783160614364817b09d213ac3d080930ef20dec0438297104e028a04ec50d048a062c0c281190d920794016827902f615f414d809d0c360af40a186af0b6e029424e857083ab0614042811903161b24286809b02f6061c16684b30442075415a823f04921e1c3d384d50f4a0e0c11c86cd04a2142c28e87a308fa15bc35685a10ad214e2128c4b91ca908e625c851b1ca90756042811904420614286818704a20adc14b829505361de43c386cd034213ac3d2809f0a7208e40ea425f85a60b1411942398316061436484ef0f4208e42e786710b4508e60c581850d920e0401782d302f60b1408581090b72032423d82390a3e1e8a128c085023208840c581850d92026c0bd8187059a12cc12881e103d21de43d284d709da13ac3cd87a10d9a153c1c084810ace15c429c868084a3021408c82210316061436482790a1a05ec46c82bd0b9a16dc085879b04a213643d34251810a04640c2850d03161b240bd822104f223642e682bd0b6e042c3cd84d70f4a186c35182cd096615a404282790232026c0c281870a721ea4215855d0a02137c3c182510961042e01783810216050c0524221830a160c2c087a509aa1e9a0eac4d10f35060e02b8354813b00b40f2809d021502160c380850ed6027e25982cd0ad102160c281870e3e0a640c586bd0a1a154413d809f0ed2092420081830a9602140f081e90e7a13ac3b340858aa2152c124857f030e062c35e81850e3e05ec30d860f0c7e19dc2fc853f1b2a1d9c27484eb0ec61cf4241808506b613140ea4183830e061404d84ab058a24dc0c1857b0d9a06140c3871f090a15fc0c586bd02f608843b381e90706186c30c868f0ab214c2110c185030e1c7c242857f03161af40bd85710d521ab4357859d0c3614c40f085590e7a1684276837b0ec5060e2bf818703161af404d818502f6142c29786830d1e1a9430d81e103d21cf43b384eb0ada1b3204fc5510a1a027c2a5809b126e061c0c586bd030a060c3b384dd09be15843998221107e00bc016875f09b21cb2110c18b097a12cc0c4822109b2364401f422183160b3416b81891bb601020c1c18703161af40c484d509a61cb40b4c047005a20fa04fc4b905a614d40c281870e3e143404d81890a3614643a580f5019a15d445f409b895606140c382c5031214dc04f857b0306146c28c80f5013605a4130850d044204643b2874b01b222d2110c185031203d43c387a301aa22d20b4c185031203d425982cd0a6e159c3c88815101e201406c88bb0aa622f204dc53709560b142bd850b09660b342b3818502f6062420d84270842088412d847f0afe026c08d825f02d21e3c1fc865d0ca60f5204dc57f030a062407a818b02f6061c38986b70e8e1d44066823f053a0fe41ea88bb0caa19442ab85d30c1e185404d8108844306140c385728307027c25982cd0a6e159c0c28187030608842b9c11f023a14f439242218a6e12ac162857b0a16062c0c3853b0442097c08d86b707060dec3aa84e90e990886110825a8aab062c0c286c303d21e4a29dc185030e1e5408d875688ff06140c386d484bf062c0c286c307060dec3c984e90f19096e0c2818703121b6c08d86e48443108420d817b0721041e0508143020d060e29b84ab058a027c2bd850b09660b342b38185030e060c130825b04be14ec110876902321e9a110c50d0a16062c0bd81870b020924200852f0d061a2c34786070ce2186c2aa83910ae60464241847f02c21af43b1876504420784277851f0e6d15ce0c581850d92168c0f087a509d61de22aac18b030a14fc08c86c90b460dec3d284e90f4114fe0c581870d7a168c1bd876709d21d8a29dc4b3059a14dc2b38185030e14e43b58555121d14e608c845b0f5114360c2818703121ba408c86e0872316041248401072214ba0c1c18b030a05ec0c381890f221b4440a87530dfe204c2bf845b04921004297868b0d1a19c42d1881109d22034241837b0b41027e25982cd0a6e159c0c5818502f6061c0c486cd0afa14ec29c87910da220543a986ff090a116c28681e903ca078440887b10d7e135426b84ed1026201c4068401005e0e04042865f0306167c0a1809e8a1b061c3a984b3059a14dc2b3881508b60a0c0c28791090a0a840c486ff03161b442be817b0a7e186c35785730b1a2044286881309a6201c1c083ff0c3116360bd861b0cee062c2d186d08a7f06143c8848503121bfc0c586d10afa05ec12282490f62204c26a88110706136427c88070cea0ffc2d040a38146167c2c6453b830a061c29f853b0dad14e60c281870a721b5636a879690970f3c71c4849800e10f43db83a908ca211643b827290730b5c166818703163ab241bc4c514b920c626281bb14b920be1808305060e0f2c432482990522bec1db8c5290530ed41dc8af089270c5c6fc43ef890e0fba076c0ed092605d223dc3f708f6128240ec0210b311f4611788168f830c0c1c383048f5b102420783a88c5318a417d475d91f6109c425474986620e1419947418b2616fc30080c7023a07e239dc3850eb60ec43e083ae8e570edc1ce472787ca0c12382c5bf0bd10dfe005837e8e07062c0c382cd097a12cc16b834d039201e2167c2d3030a) (ReplayFast.packedGroup 6 0x396a13dc01d04222912137c04d04dd09e61978333066a105c3e3426f94ca29b41b283b50666105c0e2425f86ca073a12dc3b5076e28ca12ac3650e4d078620b81e084a729e4128c365047f0cbc11cc7e7066508861da81e884230d9441741e9803e0f4471841e1866a0cc20eac0c71b7607460a081bf00f50716323839c805b060401641a1854608d20cfc279038905f60be85888307012c2f0417b83020e420a5c283029505a600584a8814710040514167816609ba0b2c45b085503b615580ec82c7014436941618566126209cc4070f3104be12a8772807b104401e410b84a6044a083c2e9066a0d144ee80871cca299a07ac18f040207fc51940ab845e06a2052c389015a374c05540a3849214ba050c3eb0605027e6bc85bb0001027608c8744813708042cb839a812706140c4800501e1021e0268330810b15d42a7408387ca0ec2023c36d066500960c2818702720094461402f86da1b9a016c249080236da012c18b030a061c04d8085004a047c08e86b5005a1c840f48383005e011c366829b0139011e0178187010a009408f818b030a047435a802d0e420e0c2c1817b059a12cc04185a30cea168422980468107061c0c281890db20fe4200871d01461c8a017c187010a009408e811f030a0b34259802f04f6011e2b48724805f0094042811f023a06140c384770d9a11d438c84ef0e1e0a5c0c486d908e61c7405187230492062c35a802d0e420e0c0f4817b1b2900b60428025023a047c0c28187005a11dc23a86cd09d21c62016c085004a047c08e8083005a06140c3809f0e4a09ec229857f03161ad40c486d9013612e4169817b0b421a842ae80870e2a00bc049872309aa14d4023883f0aea152a049c185030e12e425984ff07921c6a043c185030e027c39282d3059a134c391850104221c42041c1850312061c36c83ff08021c542698722805b00940c28085023e04740c3809f0e4a09ec2bf818b0d6a062436c809b02f612741bd83810e321c5427484ed09a61b343878723053607841248686804b00940c2808504b600b429d84010492061c38984550136027c23f82830172140416a877a805b020c0c28025010a061c050802d012611cc23b878f01461b32041c185004a0b34259857f010500b60c28025010a096c1ff878901ea134c2aa81850f2602840c586c309b21dbc01680a50b6e021a07ac18503161b0c0c38713097a12cc02b805b06aa1e2a050c18503161b0c1c183810f26134c3c44093810a06140c380250e2611540c586c304b605ec2d0861709421a842ee85b90ba6024c3c984d509a61dbc3c481e5048a042a049c085030a061c012871308aa096c04d82cd097a12cc2b4847f085613743c582d50ef6060c6ec40838ad21e5a012c18b030e021408d86b701261d541c181e9030a020c366802508f2026c04ec5711c1e1aaa049c185030e020c366857d004a062c042811b0d6e11e412d809b0312027c2b8847f0a961aa435686af08a624dc2ce80930a76135426981690e51024e0c581870d6e05ec12484010a6216842ad837b0c361d340f084ed0e71020e012818b030e021408d86b708f2026c25c82d3030a05ec04e875509d613a404f87390e9a024c050847f03c2020c1bd8885111a15fc2ba888b0a6a222429d852b0a5a206a04ec187010a046c12d809b09720b4c0c28189013a14ec11c80a30e8e03d406688bf0aea14d204ec18b030e046c35b838303d2160c23c825b02f6100404e80a1830e0b3425984530ad21d6204ec5a1010f19d427c40258316061c042811b0d6e096c04d8185056e0a840b1815f053e0a7436687390e8e13ac11c87550a760e0c1f98025005a165439485f10342067c478857504bd02160c28187010a1e440508811010e0a8414f86cd09d61f4a043c187010a1d4c0c287910142204404f812f0506116c0c486ff010e204c2008249013a062c368809b02f6041c36684850ae21ab435785a10c360dec0f0880d09da1f4a083c18b0da206143c8817b09d613a43e9880d03c2120c1bd86188173382429840a18312021437f8087102602740c3875303161b440c2879102f60b3425981d503d2100412482830142059c0b28161057a16dc2e8810681430a0c22d838303d2100412486190942058c0af85b90142050c2da4087813a02140c486ff030e1d4c0c586d1030a1e4404d84b905a605ec16684b3010e091411f87b1100a135411c88110d9a0e0c2b4853509b204bc285880708b60ffc2c4409d810a06143c88187059a12cc2bf81d4810f02141288221010e062437f81870ea6062c36881850f22026c0bd82cd09660b5c15e86110b6e027434d880701721ec40168569025e134c22d842b10220e0c26f80a50f7e015c0e840b9810a09441108087017109460c28791030e0a8414e86cd04722012110c187010a1d4c0c28791059a12cc14181d58ad204ba05cc1890dfe061c3a9818b0da205ec15e809d09b2201a04ec5d10b6e0ffc085408783161b440f281e90f62135440840858136062c0c2817b030e1434042811904f21b24043849b093e0fe41ff84010f461e6c3d3809d01461b3405c81d50c3607940f4877109ae1e920eac185048a13643b840b989720b4c357856f0a1614d2051c4b905a6146429a409d830a061c14a829b0f0e08e43664087830a021408c818b0d9209e4286809b05a6)))) (q (q (ReplayFast.packedGroup 6 0x21c20b839d0c92190427182da813708041cd809b0c82178c6b2819109c60ba2140c6251b060f72097c25301d20f140978281145a28ac51884c11cca28d431386230b36360441a8a1d045e289c0d381ab01e90a061408abf156e13645644281840a0a041848ab3156a2a6c19d83f51bc217ec1a3c1ab1d1607da184c20509820fcc2cd86051d5606ac0d38213045e0c22140c20505022acc55a8a45067638141fa88f50c4e17ec2e180c5153603540fb4281840a0fcc2cd8dbb037e0d1c1f985c3018e050406284c111ea0e6c19a84590c8201e46b2866105ce141c176837d02f61fd4238838906e904be12980e9025e28941408ab7154613041f981ff159a166c1178e1d031d0a060268193040a0a041f78d6507ea0b9c1778ab487df17ec320839d082e0cc419a82e91bc2188c0d58665034e141c109822f0a1e0c260fb8aa48503081447a839b066a190404385bb0bc6359433083ff082e031c0628eab1b760b9c7428507110e220c5508031048a078c1408d871bae0a54309412f809a0c245158a1d07a20e6c3208d6505d20b9c19a830706160cbc097893c861301341e28309156e29341e888f507360cd4320832f1aca0b9c183830b12a604be00581bb034a0114276812f09b50c26102830907960fbc1f88347148a2a6c1fa85fb03ee084c06a8525025e1bda1facd6507fe0ba21f8cab507a2292a1f7c3ef148a0f4c55c43ef89820f44527434787e60be42cc4309840a0c7447a839b0ff20cd432083f1010e16ec6b2866107fe142c1f780c7018a0b9c2838ab514960fd422c80fd061214bc1a3863d0d1503a607484d514ce29a45368a21078a12a45308203044a0c7c2698a6b14de14d419d87ff0a1e23d2254ca6d144229ac19d88f5079612a226cc33b1cee0be447a44d590e2013412880e889a702841178e34896306ec02244a99476288418184790626250c08880fb0dee080c53040e981d22992250c22f093f15d424ec1a707f3133c29140e994d20f1453680e907f22882242c575052d0fe62608a6f07e6181453082030ff207dc17782130fd2133429243f38c96189c1eec39b05de0b9a074c3cb073619046b282e7060e0c2c4a1883101d10d6e1c48076863f0c4c1ee830284ab1174232833084a70954129835b08550bfe2cc864b0ccd094e12a83f304a60fe417f8485063e130c439849f093a28f224fca7b14fe0cec73286210c4e18742cc832100220d5c0e78944863f0c7c541449d9b7e02cc1f3816709330d841b783ad08ba211218fcac115960cec73286210c4e187420d8a4f1b7e059c1ab8417063d1216242849909860f2c5408303060e0b9c3118665093a0814511449d8a1e141a24cc48507962b345418ac108f22b2c4aa833b036237841028a34890b12142618498893728b47328a30893329ec53e839b0c8235947328a7e890b2b04563839b0c8235947328aca85ff29e42618ab884a70fe412a825305fe0d6e261835a890322241de886a88fb2adc1de8a2a86b70d6c54042ff88f6222c5668ab905fe0ed41b28ac70e5e0f7c1eb827284a70fe412a825308fa0f2c26182fe88ff080474142ff88f601344458ab906ca1cbc19982ff06261324139848b09e111f6129847f098611ec026888b159a2ae41b2872f06662b2c21b843d04e611f4567447f809a130c55c8ac706ca0ccc1978417066a19cc1cc4253809a21cc129447d8aca0f5c74b855310450fe612a83f888f701341af8349065d11de07c803688572b341de8a3487f313142608a8287e7095452e8391898629ba1c0c43d0f6e1cec199425587e6095423b8381144a0ef4549438187022a4c5398a8d07222b0c55a83e508f2254400981b10002178c7558a3087230cec5458a8f07ca11e41c883c784022a1a1c0c25b152629cc1e383f9156a2a84100841114960fac050842b099a0e040fb43f986763994313860507f22a1a1e3cab3078e2af223bca5d14ce29945368a6b08ee29a41f2837b06a111e618b830288ef0ed473286210c3a1ed41ab87611476007473e4475867600746b644538c760c8a215c6030c4a108674782e6883700742cc4411803a101e03e82d887f308046f0819703ed0b6610082d8878f2a7410083c70142291c10c81f70d3a180c2fd86250cc20fe417443c7860e0c5c2c581b1129d0f161e384ad07890ffe10285e30cc236ec1fcc4e31d090d4619d83511cc90fce1f98255106e131453f8a7b06b6399431386230c0a19941fc8a850aea29d410085090a0e154429485490a46095c10981f487f31ac451143f3898a2a021eaca9d06762a8216aca470676292a137ce65067639e4310425584de0b545458255151d0e466f081b1128d0e0e03e8d728703084c292437b877a28821adc3bd144509ee2ba829884df0b541378575052e105c12d804d073a19046b282e9066a0cbc1b28a8a84df0b54539826f04b601341ad804d15360d943b0832f04f60cd4728426f94da0ed4137435b86b6105c1988333066a0d941748ab715762ad431182010aa61994742435b873a19046b282e9066a0cbc1b28ab715761bb455a426f94ca0d943b0827b04dd0b562628a72857b180c20b86250f920cc214bc04d052e0cc215bc1fb0a86084c2b58526856b0f440e642b3869609ca150c44900490a7e100829d84c2109c6c2429b945e0ef45624299809a10f43db82978696) (q (ReplayFast.packedGroup 6 0xea424584890a42131c278435d84e60f6429983a90f76112a087c25b090201340878171089a0acc043832f085e0d7413942b386920aca226c36310d1043e14d825b0766043c1d7842f075a121c240837b07b211ec139443b8376069a1eacaa3077a289a087c25b01660f1c026848107660dec0dc82d5075210dc217847b04e614cc29285210426043c0d284ef09d60cbc26d8335060e0b94313860503ee2a1a087c4d10376043c20a42d5809a0e9c1ec833106960b521bdc42b098211f2152c93d077a254a14dc37b14d9096e12d829a85470a8c152409d87aa0274388811d0f05027608f809c87ab1cfc3f2811b0ef50c5618a8302862302cc1f3810685ab0134168c3330e921ef2156cda504d20a9615281a881ab07dc06a80c48517076c0d482ad09ed07ce25184a50791077e25784b50791068e2ba854682c305843c080cd0df1058606c80d50dc5041e1d682d5076103a608886f6814b05e40b082af0a46133c0d1406784a6019c074810705320294313859b0c0a05c40ef8351035606940d383c7032206fc14581f30f820d34232845f075107ce0b88e5505520f9c11a82d106ee0c040e7831103e602b43ad846d000e0014039428b837e0f1c0d2817105320a2c18284790f820f5403c81ed83da02b21eac13b075211a41e4428b837e05c40d38e55034a0aa41f3823505a20ddc18081cf09920c440f980ad00f211a423788010fe21ff436784e305150f1e1e38a3303fe2a8a1bbc2fd1cb10d460c780f5078e2a8a16ac45d0791077e0ef834906960f240f98305064e0ea20f9c3e707be09cc445888910da38cc43c41df809a17ca0b8c3d706260c0a052c29905d20b9c19a830706060c041f3836507aa0b541a8821d014a2b247328abe814b0c1c1e3843b03a202940f981710a12031400181df01f200c4258895086a32b2c7328ac082e30f1c21d81d1014a07cc0b88509018a00240ef80310016254215fc28500f10a661f28303060a13342688521051f13bc0d2410794da21c45108a6b020e29bc530820309d2299c73283510c4e0f9c3028e211475055e1798594825f130454a406784a603a4097815700ce28cc2548abe80cf055c129806701d1077e0fb86930c06138c7344067825e0f1c03384f903be126c55984c11581077e54d84c1154907460c7817d83be17a20b8c007000a07cc21d80c703a21a4a033c3c700ce0cd41748de10c4e188c0d586050cca069c284850704261544294817d069a119422f83a90a3e151c0b8417d89fa0e2c26d4171878e10ec0fb84ed1541019e71e81b9078e019c003804b0532142c1e38213045a08bc0b8828f0aea029428485070aa214a429083d909f6151c2bf853708620de416683a108721fc437b877f10060ddc22b840102f9029633e867f0c4a1814052429185220afc2a443798ad236942a4428f82e2084c1e3820f06f20ebc1d88025080609c41e4846708d20a3c149437989aa113425184ad095e117408983750fe20eb437b877f0fea04e41bc848302f61ffa13dc4610ac9019e1e3806704f60a660d381ab099e063c6f085250bc60fa454582d5003e000213dce3d042609ec00483af0762002c20183c9095e11a40568079051f0a64512427b878e00140f9843b0532031c0a0807a83e716fc2e086230c06029617481f707a9019e71e81b9078e09ec004800b00ce15d4381849d045a09c42ba81f30a920afc14280a483e70a3c14880a580f207cc0528d9880cf0f1c13d8e3d0372019c0d381a90356133c2c585250a460e842778a8b05da1fd2033c3c7045a08bc033843b9462289c24d8a2c80cf084c004800b078e019c15f843b04e221fc442849b10f110ee1428079041e02b40f980a5086612d427883c90a8a0eb2033c06704e236b42598187030a04d4225406780ce10ec0a681790269019e14c806700f2118c26ac44b094a121c75340678016019c0568293095e159214cc1bf1bce2a1a13dc0b501660e9c1d287f10ff20f5416a84d5042608b40fb81710c061dfc2e08625019e0b9c06282ef1455055e549825301d204bc02683c704f613e40ab8299087a1edc199833509de37d46f0427b84f62a440abc3c702ae0cd417486230cca14242768553146d055e0438157085e083c2b28a87152e29542a986ca89f32ad42608aca89db1ac454b412f94ca13045378a6b020f29845368a210406041c5338e650c4e188c302866503ee142428382130aa614a42388a70820f2884536820304f629c42a985090cfa19fc3128605020e07e421f826114a103a6129812f01d22a3a274c04d04a1137e2cd860507b90ffe2128df9073a0c1c43140e984220ffc55f80e9146612a655181ff1592126e732833b0c4e12a46f043ff842203a41e283c707fe126c31386230b3618146c08665031e141c0d581a704260e6c0fb850f1482134c552449b878e0ba417383d505aa0c1c18f84d3044a0c0c29a83cb0ffe026c5188acb0a22375a1ffc3c707fe189c311859b0c0a3604332818f03220e6c28481ab037e0f2c0d38303042613240fb82c715410ffe24d820505d20b9c183830307960e6c32085bb07fe031400581bb1d25137610083dc87ff16ec10280c507fe03ec4a844d9845e13560d384cf0a4912a63028346825f04bc54744718aea148a1f8c42506450fbe2f5860307bb0d1c0c743098c46360441a42db866a) (ReplayFast.packedGroup 6 0x4ec044806b068f180c2f58c2f03fe333c1a38eaa89c708640fd44e187a20e1e00f8dc2851b0db414642ef99a2127c669416984c21d72044c06b161d021e0ae808880ff006c2cc406b870e01ac1db801b02d101ae27082ef010e105c1c3801b00fe131426085990c960e741da806b15b62d3c2638b0889c30f441778087082e0e1c00d8dc289b72b540588ae289ab0ed472844cf876e3942177c2ef070d131e0dd8076895f2b440588adc891713141e88afb076a0e6c6c086430c4636ac170830706160014575895b0376069c2588213085703e406f42ef803610ac177445783fe0dac0fb81ab1d162dda177c3350036115c1778e4288af0cd433c83c7876a2c62044c5af1b5602221c2c385178d02260448e0301c10e1e038836d051a0e1a1d2c3b506a10e1e262835106ba39fa1c2c0b116d10b2e00a807a851b07747368dea83df007c4b8415598920ef4577412b81f6115a07ac15500e1026e1da809a80e3015c01a8a8880d700140038087065e01c41c480ad03de0b2c095806a80ef08bc0d34071800a001c07a807700ea0a340384155800e2142071c1bb1d15027600380e3013a029c07a8155008d0dae1db81ff1bc10c6610283b90915055600383270262023a07ac005000e021c0958074813b015c18c80e3016a02c402b82d5006a055454c8aad1452290c1dc83d1106a375c6c18219013a29da071c05701c603d418cc035154d038e00380a7070e038c05b84a903120c64199836b0f5a0aca18cc327070903d6257805705aa02cc07a803514510b5602b8035155103d60aa83c7041a015c05b80351532290c00f8a5710f62ab455580f507660e9418c83a905aa13045574319955621ec5568437087a0c9c1598ab104f60c642a987ef05da1fda1d2c007010e1edc20b8ab104c2043c0fc81618c0a1a6207aca5714860014263834b074a133c1d183c903e6102c2078173008a05840d581f71aea03d2267c7410ff50e965558aad087a0e92263caab155a001c04387b7074b0e94558827b0aa62002257c057072a02dc0718035072a02dc0718a88821b16643a0864b0739038e00380a7070e12a40c480e3021a023c1b582b2895300147574387814e00140038087070e1eca24ecded1d55122e06287051d55120e01480c488fb0c2c3e7430995ea2db44c78309189911be00f83d105fd0c2618583b706120b9a230c01f0b31042e05380050215115e1858824889b0ed4224c425038910c621283b9038910ae1db81698b320fca085c1690216010a0f5c0a7000a001c0f5850287fb08141de80c507c3207c17443d5877a39421c2c00707090e4e00f8d5e870f118c03a4385814e0abc246808e855f001c157437b835637aa1bcc3b9010e105c1ce86410b76178c0eac005000e08140ea4377876a0edc59f43759b8e028a157c0a71ac6023c0bac2af02e90d761db835086b70db41a8c00704f1055602b803514c501c60aa807106a101ae0aa806b06a3118c043431188060f0216ec07300ee11b40aa42ad89123a6a152cdf106090a6e0e781bb034a069c09c8376853318946c182919ce20b9a145c3e706050a161e5847884eb0cec6b6425386660cbc243845f089106e60028317008906d60c3818b00e5054e20183c88277007c2ca410f8aa6150205cc19109ce198c2f340a59afa0e6a01ac20d0069019e2628a64806b094c01a8066813b0f1c2f58603068e0d4203dc30b1c8501062cc8e430c760bb4190403589020ecc12d8035053205c418881b500820c0c18287c108f20ea41d6813b015a1224003800505ba01d2020c03504b60a640b88311036a0f7c72b804104b60ecc1ea831105360f1c21584811c560ebc13980ad0eb6118c03c81bf0d26087451f404184b600d414c83df1cae0a6c0b88311036a0f1c2408007000a02d41d380410f8638ac13980ad00f602740398285055901ee0a9846d03923a1a01ac10f05360dec1ea83c704b60ecc01a83af075a121c240807b095e10cc230843108c60dd402081b9041e38f41458271052606fc0c885e90c0207e41308a9680f70f541d9825b006a0eb41f483d9078e0ebc243848104e601ec1948e95054a0444545856506160fa424381b91c7a13f405c80a5034e133c26886f50efa1fb43ec87ef019a13fc52640b9842608b428f869304e213c40df814d0cb20e2403c407b8766096c01a83ad075e0f5424083d9090e09cc22583c7093e084c28f813903ee17ec2f18351035613f4278838709b500d61bd825b016a01041ea83c701660014003848107660f840b98035095e0dd405c83a908c6117c03d81ef037e06ec7458692817302d41d3827501710a2628f854f0a8e0a246d24275837238f4145857504e2158c2a340b98372083c04e8e3d0516054c1384041943e0ef452d40358766096c05a848107c20014003835d006a0ea422581b91c7a13f46cd85751b320de432c8389052201d201ac25b074e02d427e80350aea15dc2a78547051209a201ac4fd1c7a096c1d380b3037212d408983c7016a00142408a8b0aca083c01a8335070a0e341c5828b09e20104138851f0a320a9413a81a7061606ac3f587ed0fde1f643f0844f07fa0904270853d017100d627e83d5078e0014003835b034e06a40d584cf09a206ec0c78523054a1794277830b002a169c01a839286b7084c28f869309e206fc1ad43e187c2))) (q (ReplayFast.packedGroup 6 0xcc1a780e5077a1fc41a28a0681cb00cc58940e3806603940718bcd17a62b741de82031cca189c31186050cca07dc28485070982084c2a9852917aa11c45eb40e381ca015c01980b501620bb417783bd0406038c73286270c46170c33280c5018e142428384c108b60a0c1ba814881c731841848b6d07a21bac6eb80e318410bbe0198af5095e2bdc19d801f09150bb605880b501ca00cc6358afb18c60cec47a83d116cd0396176805705de006c0108015003e00d45aa897d17b2029c0dd81a701ca12a2177c03301122fa20f7c033181e02240f280b3182607bc57042ed816a02c40aa82ed0a720ed412742ed840200cc2ca80890c060fbc0fb8b87043231fa0aac0b10066079467180898b32010e313863b06760c8417682e4806700cc0218c3f02aa00cc04480b30086007c5b54155811216543018033016602d40218c5315e22f245b5820303ee07e41098219043a09841778c1c806713dc04480b3008600cc4fb8b69003e311c0aa851e89ef0224059804309ee006c0108015003e28ec5b2896b0a7706ec6f544f7811214ec00085bb016a010c29e8bd115f231c41de84f68a7b14ec2cc862700860d14174853d077a2bb229ec043187114ee021803313e914e600f8b888113010c0448c348a6b2bdc5b783bd003e39421a3c0b3173907f65dc80b1182103065dd80b11825010e021834701662e041a380b303fa010c29a80c10a5a2e0c10083bd1716070c1a282f31b9914d61a380b300862e32296c0b315a503061a380b300661654060434781120d1c65e450d973202c45fc434783fa022401983470402332c67481cb078a083458a81c3077a1ee21a3c08919d507f6021803303fa02cc4f741fd811200cc50440618a1a2c32021c01f008607f40308b1f0002340468185e30a1907f6021801f006601841a38b3503fe34d4031c1c31ab901860fe8043803e018c29a852d0b2a17ac29c853b164e00046b285910b5a00141a281c31c86202c030818d060e010c4af45398bd614e405a8ae30a1a2fea29cc0890b2a17ac29c453b877a027a29ccb250a1a346a29ac52d00662802298c9f1016a2842296c06300660d1e09d82818402180c16c834680c70a0400f852d0112347405a8bfd165234840a183450386018a296c281003e2c640ff8d5d038633c2140c033141902261408395011232da295c2051a4113b61db83b516510a061ca8089050200cc276851a813f081404f452797f602c45cd4523973a02c45fe451f868a3942140c2810a3b0edc28dc3f3049e1662286c1c31b750a065948b27076a0d14140450b8b7617ea127c2f905e62192118c24f04610f1e1db83c689ef080c6bc44ed876e0ed44f64089811230bc0448033186e27d41a284e590520a06140867888af001c7288599066a192c73a833085030be472841fd8066280a0f3c1ff13d903062628347040207f46678a0d19e203040f2c01f1719030633685eb098a166400086270b56070c1a2818d09ca0b94405806103ca079c0d985f50ced02260608117011202da095c20103fe2c62044c033098a13041408201068e139c0958a89011231ea1a3c5eb07de064464181c313f90a066428cf709da1f44549412b876a0a02060c3c5041a03040958be503df13141db828109d62f62095c1ff0066001c058812b066204c40f781ff098a0edc1f982810efe170c30284eb018a07dc0668b76825707fc0198335025607be66781cb140633341dc81c30f7104ae26283b711ea0fcc1e8860508ad030606080f581622b82060cb0f15a62c5c58c83d1013501ae1db83f2806700cc0358cb680f704942ed860280d700cc0358073999e332c0598b83161e01c600f8595185e180c1a382d918f500ce0398071016600cc175809d01ea07bc19a80c107aa01ec4de40c180f6257a039c01b00662c3466083bd09ce39442c985eb066a16fc0ea8c2c80e300cc0358cbc80670bac03980f5013a0cd403880b3006603045b38aed1316080c09540c1840203041de82e90c4e18946b283ef0002207400a8998818308044ae880b0c4e189430283ef0a3900ce060803300f6264a060c015003e25da019c005000e2c645c689b103fe00ca038c2eb00e603d419a809d00e201ac06084f7098a0a3461144f78402142c313862507de13dc2cc40c18596275a039c0c100e602cc28680b50036001c5e28aed09ce0ef410186031ca207e419a82610f6e30f2286c51b0036139c2c985eb0c0616fc286851d95fe0b64569451b8402006c28cc59507dd01ce0608c39016613b458c8b8d190a07fc03944ed89da2c62258c2d9171103060358b150182131464040c189ce13ac61a4097860e12c2039c21909ce384a019c01f061603ec405861f0c4e169c2e1859b006603040c88097028206fc039450d877a1404728450b85d2202c1de89628a030cd40ea44ff9ca2164c2f583350b7e075227ec67f0d6113ee221833289f307fc0c744f7804200544ce44ed89ce13aa0f7c01503dd010e0d58097008502263e88cd080d701ac0448b0f0982131405884ed18a234d41dc82051806340464b8d37053a128469c44ed8162083466783b909da31545e48c3f183a080c250829d18ad13b61dc8395078a0de4102834b09da33442508c7a89db1594400855319a502260358089170513ae0ff83ee89cf006c2ca4089898a01ac63d806b196e) (q (ReplayFast.packedGroup 6 0x354a2c1c35b08ae0d461b2835088af0edc1da809b16950d6e22b835b0066026c69f435b8b06026c019835b1569115e04d80331a7e160c22b45a18432327a2c1c3b5013600cc6a34561837225f204dc583067615841db809b0066391c65c458d840a3aac06281ab01f203ec0dc89aa8b07163404d8583153a1584019859f9a12165e1db85648b1b16342b083b70acd163600b85830ac20edc0198e7718b200041fa8d408b1300444a14587806a27822c1c50d013615f60198cb88aef007472843f1876e14fc33e86b085c30cec21283f10c6218dc6b28d811d3e0b8212dc0070ab108861ca8007076a096c45382208ae70cec7234545867615120f7c1ef021515862b9833b013615847398b2885370a6c23c4573813615742b8c50d164515be01a89e28adb20bc1b28b228ad7234c1288c428ad3005c72145679c9e0d722b0c0331641026e04d833b0ac20edc24f81ff040600cc7238c5e8acb0dc4417403b9b8a0dc40ee88171bd61e1401d83008ac703b452d45618aba026c19d8e73163115760198b1081b3049406c81fa8a97176409241d383a61c2a2a3cdf900220c5c4d0454587e237e431883071c91127e47a82e90c4e170c30280d4862b0574472409b862a00cc2a382030a8a33542aa86030cfa07dc7428213043a08642a9809b1842319c24f8c648a8b0ed41a883650a95026e1da809b079615122a5c3b506a2152c10183b500660fd42ad85fb05b231f22adc53f07dd14f6064853c8ab3058c11045578b320d76325862705210c5618a835d19c515561db82988a9700cc2a5836d14c9152e1db845686bb152c2aa836506b915560198c5e8a970edc01981ff0a7e17ac30184eb032207dc0e1821913fa31f447384e88a8f151c25ac4b515e9115e00b8456896b00cc00384b48a8f0ed4019809b07960f4c2a286250a7e0b9c18383031675151610086030cfa0fbc16c81f70a0e084c2948525190d14fe00386251b06078617481e1073914f608b80b681db001c6e281dd102e0dc407680948a73098466f452d8066317c00388db04a11436002800706ca094419784b3097a20e41aa45018992366225acaf311220942245c3cb1b850c5618a8b428863302c1edc8cd04a10c560038033167e229c12840998386026211cc3db0629088642b8367047107be25684b5069a1eca044c4251ad1010662280b316d100ce01980890082311a019c089044200cc0208b9b0166346a019c08904420104680843100822e6c0588bfb1a4201040198d15076e07ba110c0890442010468042218442007c0448431008234841de8d1b016a2fec04f85930002394450985bf0bc61402218c041164d0886044822085f30ed41db8b4a8443010469082211a010bde1dc839c85770cec15d4089808200cc245808919fa14b42868b93016633fc58f843105f20bdc6fb452d8082122c0448d028a1b2e4c0588bf4811314b429e833b01120aec0208539170102260208089049f143405a80b316ad02261da824f011114f6019852d00822e5c0598d130a370ed428d4539816632f21a3c3471a3914d659280b315a914b60208cc08917010465b848b008200cc65d450387a2161a27bcb25016a2b8a245c01f0111116e68e80b517f9115622a80b501662d4a22acbcf01622dba038cc4f01662daa020c071008230ba039cb6b01622f22038c07100823332038c04100e201ca178cad301662c5213ec359064905262628b7681eb03d45694071808201c424540a381622f92038c45b008200cc0388b0f077213ac6c1839d084a3322038c45b072a0804038804109ee0ee4275820d078a17046c180c710960e6c1ce845501461fa41788594814713ac2e080c7018a133426887ff034e028c10986851bce09f42ee81c3029113de57280b115ad13965c680b319d512de5c180b3199512be2628c828917131463d41f59c3e07d2238cb07016a2b7a038c45b008201c40208b0e88b7010466743e18c5a193a1bacb6d01622f321a7c34f016a02cc5ae434f981a02c45d9430993e626142818a5885e7355c05a8c1485df303c05a8d4c83fb2b440598af683cb2d1c05a8ae681c733a40598b8a812f07f405a80b316bd010604b80e30082079463883bd05de0bcc63480b316e10bce101801f0b3204ec000867f0c0616ec284850703ee07e406380c5043a09840518dcf02c90bbe63480b517a1079604b80e3008233c41de8ce901662e2c00f80011ca204ec2dd85e3066a07541404097812e038c1db804103ca30dc1778b8b01622fb421882830042360c2758c8285df080c375883519060bb66c183ee83df093c21841e5808233c2071cb170083025c19d80e30082008400f81ef05da02cc0f28b6716ee0ef4101849a85db30d464081ff09360ef467540e381c6025c19d8041003e14b4176842516290bb6191863105e6392215dc4251b3e0a0e1da84b683df0edc1274155868a03961f08d78812f039401980051866080458983bd098a31fc27585c10c4a031423e82e701f2025c4d540e58066338a071c0e301ca2f1401980b50162055419d81ef09ca14d20f7c0b518d600cc05a80b102aa0cec57d88f507a22dca0aac9f918c22bd45b683450575039607180e503de08040aa8ae1077a126c2628bd882ab00cc5f440e580660d3c05a80b102aa08041e2820d01ca0cec3f883b50a720222072c3c50402) (ReplayFast.packedGroup 6 0x2ec07e809b005a03fc52f802d016a001c00b81d302160ef45e28c33119e30b411f82030b2a163c2c983570c06021c2df80d483a700b463840fd8176026c05a802d0216074c1de80fd178a03fc530820302aa169a07fc25b186503f60e9802d0066005c6168203077a39442c98599068216fc30086650c4e03140fb850705ce03f407f80fb043a14bc6ea830e83a700b461c410b805a2bb205dc02d013f00cc618409b805a026c04f80bb184600b404d8c69005a026c085801104e9042e14d899081cb026c0168c348177027c016809b000e235c1288c60813f00b404d803318b5027610283bd01c901162ca84fe807703ec2db82c2805b02ec016803b013a0074022809d003a074c0f5802d050235b419d8b26813b074c0f5809d0076045c01680bb01920014003809f03aa08141de8045002203942b785b913fe266c05382ef066a1ecc03a84a3095a118c23482af02160bf41d440e5867a0392177c3bd040a00141fe8de101f21ae20eac03b03a607ac0168a270b722c0204fc1d303d600b465d800704b621e41284045877a027c1de8205000a16542cc80011ca217ac31385bb066a3aac17380c503aa06ac18380f901f60112140ca2704b62c8a0e9c1eb007600b405d80171c9e189c0e982ef050216bc59342ef800216ec2ca85eb000a08141de809f1d56394417380c5035606c419a830701f20754022c0451275074e01681d316190a060f5802d0ae1074e00b803b000216ec2ca85eb0b1e393c313815d03d600b405d8005040a0ef475582e7018a06ac18380f901f6074c022899a83d700b42be409d8a7a00ee01680bb013600ec00e809d09ed00ee04d802d09ee02ec04e8011006600ec0f280b517b60a6c4bf41e5991a0a6c4dc409d877a08142ca80011aba39442f585bb066a031c0ea805f0a6100ee5fb80b51a1500b605d8411005a02ec04e8c83007608041f785c1002e045c17780ed0b0e0a04512403b840216541f78c82805b02ec20880bb013a0bbc01681e5016a00ec5ef40d187ca371201dc011002e08041f785c10c4a00ec1de80c7018a0ba406883350d3a06fc02f83088077256401d8a1e83cb027404d8ca9017600b404e820101360fbc2e0862503ca0ef406380c505d207ac06883350bf61a742f1805f03aa286210bc59b0c0a1372016c201013616540008d5d0bd6180c33e83ef0b76063c0fc81f71c6611c40f18277042e0ef406285090a0e15fc01642ef80663362140c3bd1af1027605d8411013907be1de8b14813b02ec20380b50ac60d8c04e820101921434179833b1ada365c00883ef050226640f782ee85e70274286820118fe2c4c1f783bd0b821654179858c8ac7027410085cf1bde14342da898305362f72203c09b017608042e8809d080e16d42b145d187de32022b1c09b19c1101e05d8363013a026c12d8a8e86c7005c203809d0b5e005c100809b0ac6165430183ef03f238cc64088e718fe321c13083e506c632222b1c2010ac602d42ca85cf87de2f622b1c2010a3232020f7c31703dd13ae07d80c485df080451183bd02aa00d44ef409d88220bbc100803309d631f41f78b110b8218941de8e6502aa031466a8a0501f602744d444eb80662f9c04d8033016a335a179c5e90c0207aa177c201002e1654177860305b10bbe019859507de31f205dccc105e60bbc05d84ea8863338c12d8a92817710c400e80bb1526096c678827519c502ee00e85990c4e163c6d585910bae10c410c815d01b603841e58303060a0c1c1b282e719c60ecc2d783a91696105c05d812089d713ac2b18cb08b73045c07645b78b7e03122b1c2ef022e10c42b184eb01da2b22275c431190a2c642868ce30676365c27545b58676365a2b1c01702ba00042c785e30ac62d2c27c81ab03a632c22b1c0170002178c2c7815d0b5e158c27c81ab03a6143463f41d3834e069410981d28ac716bc2868b1288b7165427544318066336a1edc36506090bce04d8cea85df026c218856308b6026c179803318160864177833b0b5e2ba452d81ff03ee180c31282e5060e37a2177c0331816026c177800707b5158e04d843105e6158c00e833b006602d46b68d448ac710c404d845b016a026c0198005000e08646a285631bce06fc0e182ef143606d41284563816a026c5a44363860a1f041b18848886310c45f0809b016a32aa218c431013600cc17985b5181616bc2b145b5813602d467545af8676232a218c09b0066001c1778431013600cc00380b51a8a24cc12845ad860e37e22d5c0ed14bd169e01a89f480f701ec0fd45678aaa13aa22bc20303d50be621282f886b710942cc82f98c9618ec700422186ae2fb4093c4251c6e1caa04dc35b05f2088404d8395019202dc22b882f06ba170c3028e470b320cd419e8011024e169c0f581ff0acd07ae06280d103ed049e0028007146227ac4b281eb014e049a2d3c3711541159e1b88a6a86b7026c0198c5d1a1a00cc04d8b3d06ee0be455a8221000a001c0ff849f066a0cf450b835b003a004464f89cd07de029c2e080750282031a17cc567002e026c2cc82f906b9168e1b783048acf026c019801718ba0d6e2ca8603013600cc59e8d0d03fe13ac2d081f686a3110c198422186b6159c11083510b4615921a8c09b157908861a883b70441160e1da85568acf160c2b3835a8b07160c2d1c09b076a))))) (q (q (q (ReplayFast.packedGroup 6 0x109c17980d902ba05a409283cb0bae0d3c2ff84e285e7098445283150c9618140fd821914ba0924540425386ee098445283150c9618140fd8213102e29941248ab6821f0324322864b0d2a18140fd821905e6043c650416580a20d9c129816486c731641248d4081b30ed406c431584c2109c18a416182c2150206cc261084e03644a9434f876a328423c80d913410d2e74581cc869301442ac43478982330a1a0c4c518f10cce2608c3a861f131460c42ed85da1caa184c64b0c4e0ed40f042638022047a0c0c60b04c505fe0bf8181018505ee20185248213130c66e40c7876e080c6eb81091c160f3430185fb0b82189433080c7018a0b9c283845906fa05ea16ac01d04320b5217ec4c116350bce2d08bae85c30b840fd42ef84c23622170c5150a850b560ff8e14814b0f4c1da80a51c65047e1e9821d0b26370c2e3860101c2047c1604217876a085c1ae42c7876e0cbc1998335082e19cc39542af802203ec06f42a5898631fa150c4470049042e00e810a853f17140fb429d83fe07dc302808681d3032401180fb01d10a5e3e5839a852318141ae40fd803a03f2140c26119e903660088e410b26370c2eb860101b109be212826e83af075c4174275884616646e1863b1bfd09be0088dc31c820f2c152426d876a0a42127c3bd1a9909261da829e848b07fc043859b0c0a13e40fb81950b3108fe0098448847716b41da88630505088616284b3059a09b41504127876e049c0ebc42306ae075a108c1b1130d07f62618cc283d70b0400b807c8137189c31d809a83cb2fc42618bd883ab181416c417d82fa13e20cfcb15016a2b820b2c3670609051600b815d028a164a0aac01d043203d20a3c01702ba152c2c9409f86e237ac04f84d7060105162e380e082130edc0844127876e20ba08ec4c319c90426101849e81ff10a419140f584c2397a06ac33b01a9039e1b881ce81c70d9c0e740c188d60d5204fc37103ba13d204dc23b0f6900b619d8e2e8057098461e4029805215740198029005a00ac0588be6812f006428f402d805200b40198097172a24740598d0b076e343c1e2820d1a1a3104020820507ea34240aa8641074a0fc429f8a0f0e560e6c68885eb0cfa0de416d8417079636ec284850706920d2c1fe8297037e14a407c8495058e132420a4097805200cc0158cd9016600a4019809703fe027c1db815519b6281404d83f519aa17ec2ad82db03ee31f40ce8e50813f00a40198cd6812f00a404f40458406317a020c42504dd00ae014802d00662e12014c02d005600a426d802b00522c9c015802d005214d459484ed057615b2014c029005600b4293802b005a00a412783b7072a010410683c50a4608141fa8641010e15541cd859b0cfa0f2c6dd8e85060606fc26482c6805300ac02283b7005205944178365197500a602283b7012e02cc08b8041005600b46908205018208341e280870aaa155c2e1859b0cfa031c0628d791b763a142838147028a091401481e3080204242e5869b033e157c3f18537041d029e1f58dc4808b025c05980410056347468d83bd040a0c7c10683c502aa284402280a7191a0794112829b120204542f586f700523aaa053c0b30032004c16a80a7137103060208eab016f166c0434045877a011204bc02b005a2e6c015802d116a001c04b8041005600b408b80b7072a0d1c10283bd067609d41fe8de101f200a40d581b912e1025e1288b96808301040158aee808300ac0168385005a00ac02083b7105e0d5c04b81271885025e016802b04220102015c02d005603d401580e303fe025c1db80870aaa170c2cd80c501f2030405884f9035607fc2e781b10ac1030607181ff012e021c2cd84f9076e170c06280f90ace00b40d58b77037206c44b74097805600b404b802b018202c40598bea8183030407181ff077a00b4073833b093603fc6f0819703d5039e015802d01ce0d3a060c02b005a030405a80b316c1039e003836504a20ccc456843f1171038e015802d01c60edc04385550c0a19f407382031c16141c1098529023a2dc405881d50a222f5208ec0e3076e15cc08e41d587d6149208ec0e3076e20bc015802d06ca0dd2073c02d00562f4c0588b7281c700ac01684548057075401580e301ce080408e8425076a3a842ab85eb0c060fbc0c781f7032a2bfa08ec02b005a0bc2073c0e30056075407382bb15f1039e015802d03f9038e01581d501c615145a540e3805a039a015c1d5005a00ac0ea811701c604740598d57076e0884417411d81c600b45de40e383aa059401684e48057026c01580e28137080c1de833b013639947338627023a20620b2c3b705c100ae2aa867d010e18142e183b7005a080c7428507053a043406280c703f20924200811d02ca1cac34f86410b9a3594015810884230edc10841eb990202cc5bb41d58a1a2c4c01681d503d631fc2b38c3283d7021c30283b7017610c41018e0b033a04320eacb87016633820e9cd8b05c9039e5a480b315b5039612b81fa817700642cc40a7814e11e407384a8810f0edc1ae402d817600b461b80e503a6021c19d802d016a232c2d58c1883a711d401684b5005a00740e9821903aa14b463141d580fa382a0e9c0070ad5042e10c8e1481ff0ef470585ed1cc903f610c8e5e81ab0f94717409b877a080c7308e64810f021c0168c18810f) (ReplayFast.packedGroup 6 0x20625c84bd05d60202013c02711e5020618d85ee80df0cd47214055859a0b1421e802504d20e941b14027804e0dd4037402f809e0d8a013c3a900de081c0598185031201540018093072603bc1f48213004e0234467837703fe385400d887f10f62214240849a804f084c25c84bd087e00bc02b800b059e0c6c3018157004d00be21e843f0426000c1ca82cf0c06176c2ca801b005e105c362884110d60bbc4464055875201bc05984ab030a0b3425982c5031208cc02a80f101de0fa41098009064609ac04084ab059a12cc46e8821089508ce03780b305a6062c0c282c5031203bc01f80f10376246202ac06f075210f405982d3030a0b140c48703079a17dc07782130466002402a81dd05a60b3416b82c5034a06ac467817d1131015603783a9088210f402a43cd80de0ea405981850312248c07843c3839201e21d4c06f01660ebc25c84b307910e9616682c500a609a20bec1ff02f90e4e03780b305a6061416281890126246407742cf83ee07ec12b8025087a07140ff88ab04c2223a0e2c2d3059a0b5c16288e304c22302040c0810b2a180c0fb837703fe13044704081802a006c415406f810201bc0e282cf0db90d9e0d88d60810301bc019806f06ce02040e28185031203bc11784c5112503966e18595082e180c072802486cf071403786fd059f06140c4822f006603ba0e2c06f05d600cc25c84ab030a0624740411987961fca037c90b097212cc1e1806f1142071444788a7059a0b4c1058891040204641da889c838b229c05882cf1122085c44e406f80de0e4c058890b030a06240e280ef01e2084c1e581f70c06360c1cd83b7124907160588081830a0624077858501e101be16682d3041612cc25c83c31216062c0c28367118e233410183b90d9e1dfc16682c500de09a40b1802510de105c04081c486cf242c1b38393840607fc46d4351882e0d421b3c2cd05a6082c25984b9078604641db83b9124904660c281870e861dfc08d81191b0908861108185030e0b34162836704d6014c09a4221895608821c2c33d07a90cfe19f8e1086f324c445183d512410dde26088a886eb081c47f436789560b3425982c504d61114012406f89560b3425982c500dd0d8e0c28187059a0b1405a84bb0f8902f625584b3089602f2150c1bb007d01be13482a080cb01bc03240d98026036205ec0bd0049072616682d7039102360c5818503ba02321a8c2690049088e111852e869f102420783ac8697100c23382728647012c026844a82e70aac07981728623185c32b842c85e700642ca422b9b56036a0edc1db04550a0e1418425084e34ba141cd33085234a212ac25517ae2f3c2118bcc84ab36a4214842718c1052e12a8282817f02fc0a542d19b460382148c291192a32641dc8b0285230a4473f8b0685230ef41db8caa806f16940d886f1006d0a0e20182d084df11741d0831084c71174201848704e5097e7038c8284bb0cf41914259818e31f2129c3b510c9091e244827284770e4c0c741ef876e2bfa0f0c3b503dd06de1b68278806b015c01a414b8afe052a0b4c05306a1048602984fa823f014c5ec40e38982319206bc46f003e0f446e1842719cd031e2608c86814b02941e381e8814b035c06380a50536098c10e83d31362375c4ae40d7814a035c07180a5018e035c064811f02d200444d9812114de085c566416999ee11346724121839e0c5c0dd81a50876022c15481b70469047e06b80a504be0d2456682f312a9038e727835d010e0ed45a740a581c60f4c10e8145023e00444d480c7037604840528c30824337ac55b40e381ae337206ccd5f1c59031e07180d9076a035c1ff80c7054a05a465340c7876a031c1e9821d0cf2051419a8857024229ca0b4c01d08923392063cc870432031c58d40e381ae33740908c7c81b3035c07180d88243007408f40e399ee038c090811e81c70f4c10e814504c626c40718a92824300741298ca481b3035c6a584c31941035e06b80d9024209bc14d8169057626ba0b4c54513b1048606c81690242317415d8c5e82d300440b4412181ae03644d481bb034e084c66d87cd0505035e06c81e101ae08ec61c40d7884a09641da82830402112432286410c96361432485d70b76178c6b286610c0a09740c7819105d2141c22b81f7048e078c19e80d70cb6048212cc35b04a700742a341e181b2078466d83b50892007460f41e1884a07841da8283040211243208d85021600442f1866104ba096447488eb031e0644283824703c6184a0f0cca1003a05a61bb844881b303640b481e10522094c14d8c63131e0bce1da80110aad094e129808716250a4614882db842e338a15ec4df06b90a4667183b505220b6463f4253883631fa0f0c0d919aa05a60b483651b32132418041698aea336c1da816900a230c41da81e082d3336c618820102d2095c2a78549082e154432441e18402336454580170a3e394416d8a0482d308046c282bd1ae50596325862703c1036606c8ce719be05941da8cf882cb0e5408b8165021e192c7278a96821f0d941cd83cb0609036606c836305e605a206cc10f06ca0364180830509a20f2c1a5410f84c2109c129810f06ee2292179c2f3062b0edc1da8b4285e7098445283150c9618140fd8213102e2a320b4c26102d20ed407e8ca482d3159417940d9839e0e5408b816504c2)) (q (ReplayFast.packedGroup 6 0xb4e20582d282ff05fc48443d9843a326a1e6c00703ba0252084c4c502110b1624782c484e30f341dc83bd19fd098e1b6812083cf098c0f3827113ed06060c0860e808b01140ff8201167d01160228af287ab07fc58a43d394fa294c53a8a3d014a29da17dc20103861a446b9422d8b3218ac31d82fb07e5089e1168227019d098e0f3820304022792066c33b019905d623e8dc91d55023e0478175012107860f0826319d50f365928b29076a2c7a1e1caf71692080459241e793f6079c50a40ad815a022c0f881a483170cb40c58304874b01440c443898aa60e92143c5c701b90566143815886df080470a417f82fe23da156c36f05590a5e029816281170e24045417f912a0a5c47e817f0b8601aa14bc297112a0edc0bf85bf0c46108214bc3cb112a0edc14b817f876e05fa1e0c3eb07b50ea66d5842a874b05743cb4397898233b21c9ccd919aa335c5f38cdb0576331a1c3c48d1d310e060ad83cb01ed0bee17d839706490de61f2832286ef0f9408343758a26141a1b1c04d031105ee206817a86c310343dd4351898a33621a6c1f70a1613aa02acdef00a907b61d783ad085e0f64072408b811607b21a5c5eb031d02e61a281c3017105e609b817902790cfe27a82b109e1052e21f814b07610c9e1938bb707ce350a193c3e507d22eb20a5c43f00a6052c1d7432381260ec218dc43d075d0bbe2ba84f285630ac42bd42d7898a3022153c21b1c2905e6153817885a711941c580e4857f0a1c15f42cf986233640e18a04859b38ac0b880e507be168a162c49109e10ace5cf8b7504022f0a156c36101c905ce0b981768543080c57642739052313c63583bd15ed09c610289e884d332dc669826117c907860f08ccb07722c3a131c3c7199d094612881ff0a55094659382011695091e595820116a108ce18b80a081b7007406d422b9a020cf468a405b81e203dc207805a840f13ac00880fb045616f20e4cdbf02ce0f9c094831f091207243e0843301c907261d682ad0761071e63684c3184506f61998c30836b13bc1fc400380060d2a0a5c0030295062e00182628313000c1c0418780060aca0c2c00309d1058e001825082af000c39d4129800604a20a1c003097d03be001843881cb000c13940cf800609c2066c3b51b41032e2628c308127000c24c8304811b0fa426c404780a2011a040c00b1b5d01e6001845d07820f943e082470609017e0b5876d00bb03c402dc24d022901664ab81cf1575015630182c0805f0f94744402786b20c82012c63301c1000e103802f01260154013802f00060b34162826906020c9c0124055805e000c013816311f20cd4183831700aa390a02bc7351c060512013c02f000623e40e48335004e12f4259835500ae01340ab81b500b2007c0408e51105a0ef441e4059914220ec46a88f900060cd401380fb01020ff4496405585de009a017c4bd09660d34001c8f9004e0b3416b805900ae0174001815d038e016a001c02f00060154017800302d2009c02e801705a60b3416b82c511921664325805f111e0edc1cd405f804e0f2c1e883db118d0176017800302d2009c16982cd05ae0b1402e886f00a2058c3cf87b7118e105c27088c880bb00bc001802700be014402a805d1101017e01780030f6e017c105888080bf000c19783650006009c02f83d1041621f202fc0030662105c013838711fd0176052887880b300bc0018059059e009c16982cd05ae0b14727864b00ba105c21e885f0e56210a02ec025074a0cc202cc18b030e0f0a001c18b030e000c02c805d0786211a02ec05909720b4c0c58187059a12cc16b82c5039201e442d884300ba217c1e081bd10c2009c0c28189067639dc38380cb0f39017601784b909660f2474a405980b20cf44814059800600bc013805f0392016402d80cb019e03342cc863b118606140c3804f0976017407288f280bb1b9c1ab8321125d016e02e805a80b3061c0c480590dbd017e44b802f000621d44618903121e009c00b85990c4e399473b833f1c860ecc1ab8359060e3a54180892880b3062c0c486ef00b21aca02ec18b030a061c02e871700b21b1a02ec18b030a061c02f805d0d69000e0e482330006023425c84b30792062c0c388a312620de40a183bd01de1aea046c5990c76045c16682c506a2097203ac41704b900fe19e8e508007009c00e88e7007e023401380111066000c0c58189054100fe013801710fe01d44428027002e004441581890316000c01f81ab10e2007c43e887f063608ca03ac027002e00444158075108221c4444809d10d50c6e0e1870901350bbe008801710550b3e10588408467062c0c383c3109d051e21481468443005c728420b80a2214202dc18b030a061c3ba870d00b61b020e2c599061102f61ab8d70805f12e41698187059a12cc16b82c504d623cc1e4802f017a23e448b88c31132244c1308143077a1d3a05ec8f9005e12e425983c911e6225c05e82cd05a6082c01382c504d6062c0c3884f009a01e40ab81bf038a37bc41941c58bd6244c10183bd1b7607143f1402f89660b341038221058a09ac01284ab030a061c0174207805223e2017c135012600bc191884f004a105c01388f9120621d419e8e4f08a5055e0058838812706140c38053012604da077c05d0e61009e01388b080eb062c0c3800b00e9024e21f84430441) (q (ReplayFast.packedGroup 6 0x1642b48a5480b30d24070836501ca1434196833506020c1c0c3808305ca15a472186270022181402c826105822a5202cc2eb00b1061e2b48a8681cb0d946df860d01c20c1418083d7060e046c0f5832d066a2d5417286270c0a2e045c8826103f22e341018ad281930324665818706ca0394180811b894e03841b2838f09ea13c418283e5056103960c583651b7e18345ac80e1175614341a483ab065a0f7c1eb87c3041e09a45d380e5174a154c236846b0f2e1d6408d881483d710dc1fa418b86ca10dc21780e507ae0c120c3c36506020f6c1ef83a105a60cb2064cccb01c20d94064832f065a013421b842f06020f6c20283e504820e3c19f40c987b60d9418083df07ae061c1f280c906920d9430687c301c20e2c1aa846b04d2334c0c58aab1a6e07ac680418b9512083c667838917c906162618d30821f087c0a240e186920d942868121030a062c18d81cf03c2043c6678ccb161e2f9454489a7196e080c070410f8a1a06140c5831b03c20d241b283db060210147158241086a0cb419a81cf07960c1c17186790c4e188c5478d81021d09060728355090e0cb204cc9ad19d22a3c5048099186908f60d8818e821f043c70d89ac83170d94715818b08ca0d5211bc365058a0c12118c4251be60e62116cc43179a31840528b6c8447001419141e380a602d40c441c1800a0de20dfc441010506e614a8241044506d60d483371166185c2ce869b036a14bc15c82430abe14220dac5070a0a09fc2af41a98afe16042824113845a0b7c1f940b7816e13e2005c00b1ba1043600281038b22166430e81018c4e3a3204ac04f012903b60ae80fb050e0b0a070c00f021901ce1b480e480e301cc00e807080e701cc51e8013127d01ce00c801700e5028e0518d1f0852344a051c425084e3462045c00f0a3101ce007896c80e3005c00889448047003c22d4007843a0512002c005016600a40898b82800b00a4665807300e200140d38029000e008c0b18c7b1992078400c844880e700a408980a2800b040c0148033198e00a4039808b000a2e0a045c0b101d901ce070810300e600140804073804601cc1ca8029035206d404583c50772081426181b90162040c10680051bd20c5c268897303621eba0dccc071bd2029c18b8b59007626020dac029180a02c40898ba6835306a401484c31bf20be418b8e7b138e106c05389728367127417b407380e606a4014803318960be46fc8e7b062e26320d4c02304b600a40d980b1035233f20d9c02304b600a408180ed1926130c69680a7035300145d041a780522a220afce3705ed04660428d9b0f76099c1184103805232da038c0290066001c08181170232312c14d816301da26346268a63001e166417c8c4f00e206a461f41198206022c0148119196e008c003816303fe137c3258029199e332421282f682330404089c029000a32da081c08b005200cc0398103000a044c05a8d0319f609c4102829b007626da089c02917e9040e01480a3814600a45c14073805201cc0028c3e820300a425b40df884635c2069c4cd0f75022e0148b0e804700a40198cc6800b00a40198cc7023206a40148023099a134418b80df000a0f2c1f281130402269c0088e14800b00a408c81a900460c5c2668313019204441068101000a271469d8b35022607fc07d850f0df500160808029023206a40118317099a134406f8313019204441068201000a08dc37987dd01a63852002c0290232008c26684d101be06a418b869d037e040418280b50192001400381a7034a0aa4045823505920b74501802903863332080c305005204640d48023062e133426880df06260324088820d0a420a3c01480e10202271459a80fb036216ca080c201005207440d889a681c300a463d40df8426086410e81a71b26326a011c11900520c0c1f28023043a3342011c119035200a418183cb07ca008c089820107460e9c10680b5072a389c2fe8dab03662ccc4b08ae5113e226c00880df01c21a740e88101020600c40af81e3038218443f587e90c9a113c1df41b39c4e17f46d58029055e269a089c9c51a762cd400880fb043a07fc337402382320c0c1d183a707ca0f5c0d4820d072a0324014829b046e06cc1d48023005200cc10087db0fbe1f6408983fb089e0efc1f0830c836708641ec41138402008c18183cb019200a40198e2702fa379c3ed87d90bfa06ac0f183bb1b5606e418680f9022618bc06f823d0bea00740d941a9805200cc6258c5315e206a460e82191c16180c0da830307ca0d362618c54836b0c5c6f7898c835300a46298af1040600cc625829b131a00440d4830309a2069c1098e14835303ec00883cb07ca315410e866b1c150466014834d0232084c10c8c1d035200cc62581a709a20c0410e81b518a90d3608c8219042600a41a6843b18f50d3608c8219042600a4667802918f608040d381ab031e00a42f58def134d04660148ccb069a00a40198118875300a40198d25166a0a6c23c81ff02fa32641e581f7035600742fe83a90371046608c8ccf1c4e180c2e08b0f04020ee427589a6823304ac66381e1023211e21a6c029189e0fe44c68c5315e209cc101834c87f300a46298033189611e41e58dd715e10fd621780e481d70aac07543f1845e03da02fc0b100bd00de0098036839302cc0e44129816604a20a5c0b50295) (ReplayFast.packedGroup 6 0x130c5d88ba901362efa0b3c0190b26180405d81170392059c108819483e72b641208bb6821f1314087416787d217dc08381f3069e03c2087c0830112013458981ff021e08e41e5826300f2059a131c10b175908e623c8cd4821f072466a4083898a043a03cc08307ca08e403c83ac821f0224026810e83c3006467d818d82063432087c0190b32078465c81c908f20f2c1f2810f01c20632087ccf3021e2e2a108c0e1198d078668481c908f20f2c1f28b97021e345a0b3cb87021e3392044c4c502ce022454741678112335c00c8cbd0b2a180c10880d3096233aa044c089009a2a345448a9105762a4a044c04d0112059c0f04217840205cc4d341e1809a00642c98d8100023594664826d19c5022666a80190b3218ec66c8089198d06566a4847f1a8d059e00c835a82af130c5604097832a07da02cc1ff0551013602c8169000a025c02c818900a601340ab8296812f13140028096824308640a24097809a30c402c843d009a025c1d8808314be059c1e5810f1875016604b804d00b2131462d404d809a098c0904169800a0e920b1c00506c5055e04b80588243025c0b1804d02d2110c0908157151e32f45c482f30c060b646754157816a055a026c4c5009906ee10d836e82c7131404b804d0162110c090816902ae06ea026c04d012e01645f34097898a0b140b18263012d058e2628097058e0d2460082171815025e262809700de331a04bc2c7012e014c164409785a605a419a81e102c626a404b8cda83c30b5c0f08a25050b0a1447a41e1872a00640f08e5085af2a2c5888019099d0b4e163816317cd0b260378be6858f131402682c580de30c2153c01912850a060378a6484ef06c47558d3a848307fc153404d898a0132108ccbd19da11fc67541b7802600644a541a9898633420c6ccd1021e2e0a026c06f009903661008172812f004c0b9859904020c2467d404d81b2025c66d8cc7031a01340db418d998e013401483090b32004c10840d9812e0b3c06c818d198d036616780d919b6331c0d48a04842f01440dbc3b5036d063602882170612166c2cc81990319085e028836d058e2cfa0d4c3b5042e192c313867f0d120e7417482090352107c20c8343068a0fdc4958e0c842f166400c8a8a84230064005894c812f025c0ddc06f19ad025e0378005074a2a2c002836306360ecc66c8a05012e331a0c0c2770301000e5f282810006085c0ea81bb0fa207741628777003e08420ddc1bb04820b120ddc07703760b1400a801b12810b162cc83f3076a2fba140c003042e07545f48be709a62d5404f8a55002e16646b6808706762b9a10bc281042d0ae617a8e9c850313045f84217978a2f9c10b8be4811708040454217800607545f1821717dd000e0018bea84cf0cec4624211802a25a2001c00304222f92120c01f003628e2108c1d517d2024c046800517da2f9c5aa801f020507d626582ee8287005c08140ef8bd6180c0fa818e80072f940018bc517d22f8c5f98bed17de154c10081e5077a2b8202ac2e704ce0c92001cbf1000613045f34003978a07545f48beb17e22f9414d817102522f8c5f782011c560b34002822307de050c07784a30c4a18e4001854d0502095c5af80551309079673285d50a1107560668bd882e7004c1b340cd819a2f9206ac1cf048211e2066c0d503aa07945e28be902e6084421182c90572033416242c98ec202841ab8307014e0c94318863b1aca082405d8a5a84232ffc60b820102162d8c1f58479042209fa162c24317f603f45af42c38c8e36e214fc1ff03ed07565f281e501aa0a7c0b981e503aa2fa215ccc1508ea2d820eacbed17c62fbc19d80d3076a0ba45aa81d50c4d0ac61548199033a0742154cd61032e385214fcbc917d20a5c5e8833b01a62f4c5a983b50aed035606a8bea81a70fac06980a081ab07945f480d505520b5c14f8be9098a0cec0028c0b17ee0804072810b16b50aa60e081e481270f940148093010503565e48bd101aa0a5a14fc4c518010a5e2628bca852b07fc1b3428f80520382143c33b004d0a060148e8c81e703cc0d5847684ff0ed41008299069509c60d8821903a1099e1d9825b882e0932060c3310e920302126c3e701660eaa0b9c4c517cd03c60b980f0848732fc1408bec84830f2c1ab87d682cf30d45b38167186104561f380b300b9044608a8111049a03da0f6c1ed086e0eba039c32d06be01ca0b7c26103f1016e05983e302de016a07bc0b31b1d017602e80f6846f274c07d8b4483e302cc02d40af88be11941d5403983e20e340348039015d074e65c853917cd062e5da89d101f62d0a080c2af03fe0a7a072c5f707d20ecc73583b081c318ec080406f86ca01bc18083c109920392064ca91001e26ba037c29701920164070836506920f6c1e58301060e062c11b832d066a01bc00b8a9714aa074c47d406f86ca016406483db06020c1c0c58349046e01bc19642378796105c6e1801714aa0294543418b86ca038402c80c907b60c0418383cb16aa2e4421387011719061e00b8011128d03265c183491512005c02c80e119a60a5c5f2842709160f6a04cc39f0c6a0aba02cc163019201641b2804d0692073c04c8ce9068a282208dc4c3158d0396070836509ea13c411b82b080b301641b2830506020f5c08d81ea80b303941b2860d06920cb419a8301060e)))) (q (q (ReplayFast.packedGroup 6 0x11e400680f11916266c0078d710002096a078c0db07ce0c141ab8479001a0c740788003022a32740168cb4822b10a413087ab1ae218dc0078601131235cc4d040f187ce0c7c18282ad086609341d98c89183231ec6418c85025603762a981e481b70034539800d1912003418e80db07ca11e403880dd000610a41f28dfb1ae1037605a837881b7003406d8b77190e306400b821d1c2a080464240db801a31e2000c0011aca0ecc7328c8e801b0c7406d800d000502be727828e801b036c00680af185a00ac61e8a5f028e2d9a057c0db015e069c1ca80dd0052334a06ec029096e09a40a340af86f202bc54b8a95150e28fc13082c10c060a6c6f78946815f036c14d80af01ba26d4662808b19f1037606e8e4f028e026c12140db80120a6c166808301b603c46178b67187227d45768017070903c605780dd002e03c4088c12b0a3103c65868cc1070a280206ecb8112de022c5c640db951228fc4a38a9313c228940088384815f32dc4d380ad8116333a004c3e7001102760ff8246801b0f9c23c81710166168c0ed80f102ee0442004c47907ce1f046df80ad044a0f9c0b880b31c7a0ab40ed8433015e033c126820d022a0544233809d001a072c00481330525027602582bf027902260448949002e25c2044c00f00222902041c04b016a128c0a7843302f101060ce8cb6806f130c5cf402f800a131404180db011200dc0208083013a3a2474a8403076611041ca80dd023a06fc0948dbd07be04ac0ef800d0306056c261802f171e0864103411d8362331c58881ff1bc20cec66c40dd935206fc26189b281b700dc044808101ce00dc020809d01ba331a04ec39501b5020e0208395009a0472020c0410106027404bc173012e06c400983c31ac105ce0878962813b32f4041c041010602742628089134e025c59684c3166e0dc42808de8813b010404189b7002606c458f85950bd63aac6814083898a0104041809d021e25740d8827f163102764d48b11012f004c02c4083810601044d28b0d03620edc65f833b1bc208146604041898a022402080e719ad01060418089012e0224020809d021f059c02c409d86fe280204bc097196e331c58781ff062e042c5c180a10351025e19e809d076e394417486210c4e1874302810f03fe025c1b5410f997219ec0e7409d81ce2c42041c037009a14dc08b817f199232ec6708905021e2c4a020c37f13cd00de262818d006e0c8c1f28129013a06640d48041002605cc0818250808325bc00e8082806f063404e80411996022402089ad002637a4183800102e600dc1e1418d813a06640c68cc713523364009810c831b010466b409d8112039c66380890332027407380410112335c1bf80dd99b2336c16780e10402372a04ec08901ce01340018199008202240c6801d06fe281406e809d19b506360c68d0a833b166431d833d1ca609720ccc04d0082047666a811d19c1055e6e283271766029c6a7411d86460f9408e40d999ee03644d94041898a055c020804d000602240cc8cc7199e039c10b4199833a37140738de907960c1c17f8253033106761ca83928333004c4d84157898a01340448cc919aa37146f483cb060e0c544324041898a01340018089033a10940208cfb163e0dc40e78d0302ae26da020c42509da01043e3833d033208fc4dd419986fe27a450783b703310676591859f19f90646009819083330c5c23c83cb0461064600e897482af06c40d9408982ae01340228003011202c4014819114520b54521419180522a620c5cb0f05aa2e0a0c0c1971ac1059e0ce819902f902260b38157151202242628181003a2a2c5478129147d060654781031521022604484c515160914512416782ae0134546415782ae0222017cb15163600bc5884157803204ac154410f83fe0edc08785eb0c0613e40c881af035a055a087c6251b060ba4173839b021e0e720abc1f703f208540c0410f88e611441fb837d062103765888b1503922b4a044c4c5150e013402280030112036e65c8cbd1d120f940fe4089811232fc00c8cc1196e0cec26a40bb867206d2044c04d197501e605e81ce808b00142628089009a011403c80bb0362004c0e480db0b2a17ac06e810f09f22a62087c5950bd6040c27c8aa081bb28a40818a3081b728b45238a9d03fe09c205dca2b0362004c2ca85eb1d562ada03cc0450112013403c894d0326253c0e4894b12a201c40814079808a02240268079154e28a454c81ff02160724521407980f20114044804d15160724548809b083628fa03cc04501120134559807902ad020e4d38103135d011626280830032022402680bb0b26165430085eb01b601140e484c303c2043c0b3810305b234ea022c019008a05cc4e081031399036e00c85950bd6164c30085c701ba07240f081f302ba086416c818b01b5037659d89cb03623aac6a040bb8106022402680bb01ba00642ca85eb0112020c26181e1021e040c59b8277138d043e0878cf083c30f941bb83610759043e5a6810f13b506562068520821f06c475540dd809a022404181e10177342400c84c3017605742c985c706460f2c1f2823701b902ee0e48ad912ea05cc1028bb48107043c0418089009a02ea0b3cbbf02062ea205dc4c50032164c3008167017601e45c282d919b502ee00c85930c0202ec09082d9079611e466d40bb8176) (q (ReplayFast.packedGroup 6 0xb545d5407d8002313c598847903fe0fac0858ba280f701e4016807b00fa020e06a8c5680fb01ec2618d3d166e073c2118167017901ee000818480f300b40178c2e805b00b4014829b007e020402289fd15fe0cf414240458002320201fc009000500b614d8c7a804b0cf400b8e47076e2bf2008c3c70021005e211833d00fa39bc722400d951e005c5c44009801a002465d400d80120034012802d098631940048117000208cc116402d801a00246264025801a002414d8c20801b00240068025005e00b4673824919c500b60048cc8804b002414d8c7e801b00040048d130536328c6308001005e35442618d4f02aa08cc5d9400981ce0004006800901460a6c2498001191a01e454f4009808a003414d8493022e00040168255184629a4637802500322dbc004803f18d900b603d80830852098405c876101420fac1ab8307005a0c9403e86310c6e35942ec86010d2e0b9c091816f1ae602fc2a040b984c2000405c8a7d01fa292205cc4290002051c5be8079803201e2041c00119dd01ee000807b0106046c53e408384c210a400081cf06ae0c946b886370032180434b82e1195901ee0008caf09863562022c001001a0a0c14d8493000234cc5548cff192a00642618d31004a2e8c01fc0bd0ec1009610c803e801b124c03d800108f2073c1e583eb06ae0a6c0068045188a29a46348b6f18460cec0ae80170432009419040458002003408b804519522df42d783d280f7124c000807b0536071a03dc001008a0a6c640401182560af2006cc95005e313a000c00107ce088a000c00101a2003400880b91a2e2e7c0618c91003a020c6914011818600342618c78801b02e4000839505d637a40738307001a004403d8157175225e40098e25177d01ee008800d000237a418380b9003a33946688e2519e50046261800d800237a418380e70172030c0068b7f194e326c4d180110b32189c7038cb2801b030c5bb80c3000237a418380b918fe31ec0068c8480ab01540ff807a8187027c00040b986920002056c23502da04fa03ec33d1ad60972004c26100f900060008009011301bc65d4009800201bc546806f000202e40618b6d01660de463280ad00120222056c00100de02cc1bc8c65011201bc000812918ce000c13083e718c60c0c1838dbf189a02b407b821303f6180c31287cf15e9030e06180b506f200040378ce50002032403782a48193030c00080b9001201bc5c340c3817201bc00080030186098406480cd07ce02cc1818379060e03646538d5500320e0a06cc0d900fa32946b986030c4a1f3c582407d803201f46bb40d99a56324c00c81ba819b2dec00c85950c0607e40ff8ad8819301bc00180c304c202e4037800119922e1c1f38303060e338c10080ef0c4a1f3c58940c3817200040378b870252339a05cc001017201bc61940b9802e01bc00080c3043202e470a40c3800201bc63f801700de16542f5860307ba02e60ff8b12815f08042a980b8813707fc0b7409394f600bc53340898986308203dc203184d01567148aea807f057401bc261085201ea000c037000200bc01f84c3038229ba01fc037000200bc0e0834d006e000400c8129005e0154000803702520c7400c8005005e088c1e580930006022401f40939c9e04840708c46811300640864055821a2dc201bc0af063a015401b81c901262e4a01bc055015e000401b828b1b7e0c1c1ab84c31a46359c6824055815e00040c9831d00aa0f9423c81c900e20de418280b506ae000c04485991782026c5d54055815e000402a821b0186032453740c38002015410d80af0186000402a8213019a36fc07b835702b600640cd85b0819b000400c8055043602bc159818080ab02bc02a80010722000426180c9949e2b3456583e70516080423c830712aa2abc7038dc90479015600080af00aa130c061cb7518e60a2c6df830706ae359c62a40558002130c00080af003238542cc82b3040218ec31380551a7502be0e08001015e086410f8cc2815f030c00080af152a11e41e581cf06ae00740c9831d028a033405a8081198638542cc81e70c7619a41288c72818700042618cc301b230ea057c4c3000102b624b81db02ed020e0868d04807f3a5404183b3007e282a041ce950106054a044c4290f56098431b86010d2e0ada02ac3e7060636fc183835700a9012e1ab87aa8003000405780ad0096030c09480891725030e0948b9a809702b40258cb7011300a4081829b02520222025c0ad1a0202b455080ad05360c7409480170b2635b42df833d0096000c4dd82230796036c593404b9d2a110405a8e8907660f7c4dd8a1300962c9c0bc80fb0282030a056c29b025202b40648a3b12d62dc45b5800f021903260568129170604a414d8b8b0b6a00a407085eb0c060f741008a3f0252386c4bb40ad853602b461b8c2f067600a40708d6d1c9e1622056c0c9053603b44d380ad151103b614d833b030e35b2064c29b04a2032428c40af800204a405780f116f102be000812901da2d946128c1d015e2972078cc8318f602bc53940ed863a000409480ed03aa00145bb81e1000a03c464d8cb302862a0a078c21d01e205141e5822281e32a0453f8a77006a1a740e189de81db3a541d98c8318f62ddc539833b0441036e00780ec801b306471986030c4a097a000c00d14e6036c1f3830506ae) (ReplayFast.packedGroup 6 0x6c2cc863b0086009c68a40438b32010c65d4055997a32dc014800b197e006c50084ed0a3d009e1ac8113004d013e1e586288097330465f8061140101060d184671cb500d61858034802b00545438015134a003c65b8cc1061601fc31387cf161900d67118208802b003c0118947152600541008a89006a27840318a908047003c00d8110802f05846b9401184c2109c47d81fb00fa0492007c01119720044543806f004a26940078cb7000232f42c18cc0802300140088c3114be000461a8c2f058a005c4c5800f0b32192c313826d1871004602080111622335466381ff0046335c66c84df01c1008e0ff83b709363362008c00100be005c0118011161d008e2b3804b00462a22020c06f1516331c58881ff19b60ef426f862705d2022c4d4800b00822812025c001134e159c4d64041868a336201bc005006e012c6f581ab008228041bf89a5161a32dc0ba8cc0808300e401f808d006e2e0400f828d008232ea025cc2d006f00fc01b81dd03ea37aa01bc0390096015405a80b3102e37ac14682130356000c0358037009d01ae58e8b9103fe08ea02acdeb0356205c1098039007e02340258055003e01ac01c817d161e040c58b406b809637ac0d5881704260a34027404b80720a34025806b016a000c61e8037902e084c01b406b83ba1ddc01f8c2f186e1f4403c804b020600e2025c28d186500fe01f8039000232e41a3803f807200040258deb0356205c1098097007d012e6f581ab00d600fe01c8001037900e604f8005007200fc65e4039807e00e465c8cbb197e330465b833b0a0613045c087d1198500fe01f8deb0356205c1098097186100fe025803f03ba37ac0fa8deb035601ae40b821302fa0bf2025c03f1bd6077426081f5187500fe04f806b007e205c6f58213035630d466b8cef197a05f4178819f003e03d201bc26103f600dc301815b0c72012c1e6406b813e01ac01f80290122331c01f8029199232dc669809904d202545874099805202c45878b8307a23a7432588170c0a084c14f409782fa2c4204ac42303fe07e430186391b06165415c8324812330c404b806b807e077440b804706da04b409887d501d5017e65e802d19c101760568c44807f027c01f8cd7007e00e46188cdf1622335465c8423198e07fc176403f807200fc02f800300ba30d458a8cef197a026c301813b0fa22e2202ec03f0072017c001806b102e37ac3e882130356035c02e406b987a30b440b87d104260ad45b3405f872e14ec02f8817042613044d98b1b002a1654301829f1985017e01f8bc5187630f440b83cf04260734616404f962605f465d403f8a76026401c81dd102e37ac10981ab007e1f440278b1502fa32f2027c04f00ba0f4402f806b161a2c7421180911afe056c12b8095027e04d41b980aa80d70f4405c84231d3a01ac32589a50c0a0a7a05cc17d1989017e58989ab020232ea02ecb8100ab05f4569403f83ba392c40b804f007200fc0b5804f0072017402f86a7017204dc0a68054813330d401c8097987a30cc2118aed102e084c0ee8777131601ac5b387d1066501ae1e88098807f025c11a81a106e60aac01f403980722082028c1ff09be01aa01cc05106da077401c820a812f092c04a4091803e0f441684039812200e40d2405f812e1114252805e817305ac02786a702b204da02ec4a3095a0fb402e40b7816e0a9a040c0b3010102de007801314b902b60168c6080f72bac1db8c1c807f00fc03d40ab88c61112051c229019d025e2438445095a0fb2041c3e9015602041c383f080ef08bc079807681030fa41d8407d84260e0203cc015003e25aa02ac2a304d500c60078e171c2a38c433e8374801b00c401684c300aa043c006801304ea130c009802f1ada0cec6ad400d863a00344b340558062130c017802d063a00344e38d3d002609d2018c07d0102020c016803100f22c2a018c001063a003401683c50522015410682990bd6180c0c781f70a22145c3ff8865082600c437b4083863a00344cc408198f601f603e8011005901f603e802d063a00340008ccf0402137c325867f05f2000c1e2820d161e0ee471c85070796143c181831301d2022c5d4805f155d01f618e800d134d01ee02786a7015901e60ff83b7016e021c2e184830b3100fe2228463026900b60008c35000200b46408001063a003404b402d83260c740008025190200b40008c35135a000470b85eb0c060f541ee402d813e2a3a012c017197600260028017004a0024001802d007e11e40e783cb06ae01e403d85df15dd01ee01785df0fae2caa03ccc3f005e1f5c683403f81022802016c0011979009600b829b18f1005e0068c33001a005c012802d098601e401f847904320fac5c34079848a2d1201fc29d162500b60068017004a00b46968b2f08f20f2c1f58ba10432375c695402d8986005a012c00118c22d042618d4f08f20fac16a8bb2802f005c0068cc918fe30cc00682da802f0034000829b194500360068079007e01ec01680290102005c087802513e9005e58e801713cd00360008079005200fc040802d14120c5c0e7833d06ae0c84261861d19da039c050800d0b2101ee016807900f600bc0738a5e80f7006403e802f0b3235b41ae833b00f501f6000802f186901ee1db8af880f301e4016807b00fa020c23c81cf07960fac1ab87d71672))) (q (ReplayFast.packedGroup 6 0x31f400d8c8304ce31fa007c003000b000400780cb001e13140008cc700020014502800f00a6007466d80af19710076007800106a1003e002800b802a00040058c7c800b00140008109000a005402f4005841a003c023843f000a083c217804908f6022c020857903d605ec13d843706da082c044806500a201a4036808f0526028a007c07d001e013c1f48d9b003a1eea007c00700ee003c65b401580560054014400b98f6002c4fe401d827214cc03f4015800202340038cb8802310fc0e9400b898a002c03c400f803a32fc02b8cba8017001c262800b005632246418345001e006c539801500cd003e72880310766021463f400b801600ac257400b80e613140158c19015e3212003c0070056009c0008cc70002002c66a8011140a001c0078b1106f607fc19e84f91bc217ac1d9863900ea012a008c001000e003c00e807d198e26a458881ff002213ac2df85e906f613e2008c001077a336a005c055000f00740008011000e002c01380390002086466d80011c4e17ec01f8661198e1ac466c400b898a001e008801d001630644fe8007190632140578c7a800f0c740338c8914e6013403d811f0796001c0028c868017007c0058010803f266400f8063000632142608c7b00ba2bfa031c9990022007c1058335059631ea00fc00118f9004600f800118fa33540318011198d018e0008c31003a336c16c82010c0609c44d4807d1c9a2a2a00fc01d00c6131400f859919060a3c63d406798fe05a4644401d80ce00045c24015802a031a008c00118fa2e14502801d006100160028010811700140f64089800a3742042c005063501960028064810700141a9407f800a041a03ec00506fd01ee0028808809700141d74031800a0672005c005001500860188020806b000401a40338066012a03cc02b18f101de0008cb880e700ac1a0406b9a2607fc5a0406780560522031c4c518fd018663d81ef0ae5017e000825880bb0ef4100847d0c4e188c2e186050cca13ac06281f903ee141c08281b880b700bc0014055851a003a021c3b7049d00e60298c7c802701bc0098039004a265a01cc04300de009401c4043802601bc01289d5008626fc053800c80a730c40178cde80a30764054404f8bee0fa4040805b03e205ac74d404d800a0622018c013032200c405389d28097130c2628d2680330064009893c8087004c00e897a808309bc0ca83c8807f01bc58840398032004c4ab4037811232e2010c0210026272a01ac06f1a5100ce261806f1a5900c600c8013129d00ae01b800e805300fc0074009863a0022011c039001d005605980e48007000c0078a5d002a29a40008066802b003c0018a5d00ce00540018a63001e2974026809314da0ed401280b71cfa29aa00ac2eb0006003c52e8a7114c6288414083b714ce36e43258e7b004a250a001c023002a000c62d806f00b9000e00a800f00062bac014807b183e01bc6138c1b004a080c4c48031007630a40698b648053003c0018015183e01bc6108c2b08462bac61383b905ee057c32083571aca0c041958c1c800700546188029009a000c6318c4d0032160a001c029009a14dc00c8023001e09cc22482f30b32000c33e864b073a0e6c20b83cb00660d3401585990c4e3994325839d083a0e6c10482e907ee130c46f80ba8067034c08c402b898631d2014c0290032008c13982c3187900a600a82c51865009e0008c30804700046188015801e0c3a008c43d0081003e00780151859003e00a8a5f002a00440078c2f003630cc2cc863b050e30da008c0110296003c00a8023178a139c301802b03f20a8461c4011809600540078011186a009c6194011801e00540258023186a006c01983330022014c0148b6704e6131c0b28279131616a41ab830b009e01da008c0290036166427385930c96180c2ec851b17a62dcc0088c76806709cc0f44023801e00540118035009600cc00d85990c76010c020841704fa30ca021c01b01c6040c2608c72808315d402083ae806b003c00a8023185e00cc404831b08060ecc21e801b1ca20cd4039846703460cca011c035001e00540118c61189e006c2cc863b050e31a201ac04b001e00540118055000600d421d8e3d00a2131c1138043082e146c2708b7280ab012c0078015004602940288035098e009c5b640358036009c4c7803518c5014601380e2809700546174023985e30d402580530046006c26081c518e9012e025851b17a5012e014801b014a0144025800b13ea09cc28f8c368097130402540518942146c5b9404b932a00d463a40238886014c24280c1034500560118a87009601440118015001e017c5448061016a0ca4546805513c2007c0ce406180062a3454b80551522118419d863b01fd017e007801500460144025814b0066002c52a8a971522278413082fb1525012e00a805100be0184046804b0046003c5468a9100ae28fa030c00503c610f440482890875017e011812f001d015e00f810c80a3008c543804b0046003c5478051144901562608a3f098e2a52025c0231511010e1328084804f0d6400d859902262342011c023004e003c00d80150086012c68a83591c2235c4115841714260ca4001803307620f2c26080571a46020c5cd404b8036166431d8cb7050e32ea021c0430066002a021c4e70bd6012a013c023002a003c65e8055196e) (q (ReplayFast.packedGroup 4 0x3c01683c7000e002c006800f005a00242b280710552001c005800f005e00b40eb809c801b0ac41008011001e00343b08357005e002401680a70032037c5a84011801e00340508307005a07fc1db85550b16180c008400f801e130c037802500420164589400f801e01bc01284c3131e000c57a8c651b8a029c04383cb16da172410c82ae8023065c14f400f80de00042618c611a9e00945a0806b139e06c413881d11766084c0508083078a0834021803d0f5d002e005802d0069002e003800b00de00cc5978025138631340ff81b104e207445d08213010634ac07c83188017001c617800b001200bc4e48b3900260a52005c009185e0034211818b0ec2029c1ab81b71ae1001e63d8001001e32240038aff19020edc00581d718fd003e57f800718f6003c005802518fe00442b9899f184a07fc006803b01a62dda008c00f000e002c63f81ef00c2325a007c045000d002e037800798fa001600084c5000a320457f851d18f5001601180018016131403b8001198e00040078b1103fe336c003801d0bee0ecc0408417002a000401c801b000a002c02d800f0aa6037400b801119a9007600081090015006e0008cd9098a002e00a801d190a002c0b18c89000a29cc0008c7d003631ec641800f15fe166427e401d802a31ec0028a730002) (ReplayFast.packedGroup 2 0x48c2d0002008c006800f000a000c000800b0046001c0178cb7198a049c01b400f8002008c0018b0c801b000401180031979001e0038c78801732e4004c0010046000e0028003162200240ff80090562001a004c0051862000e003800b00122bb4001800f0b2e00b2004c0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22568 : (runProg 6 (evenMask 217) (s22568,get4 s22568 0) p22568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h114 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s22568 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5636,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1316,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1316,Z1316⟩,⟨(R u48 Z2261 48),(R Z7444 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3559⟩,⟨⟨Z305,Z6142,Z305,Z305⟩,⟨(R u32 Z1533 32),(R Z7104 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3854⟩,⟨⟨Z573,(R (R Z6460 u21 21) u85 85),Z573,Z573⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7216 u74 74) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2959,(R (R (R Z7692 u89 89) u98 98) u118 118),Z2959,Z2959⟩,Z5014⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6783 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2048 48),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5241⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1383,(R (R Z7039 u74 74) u82 82),Z1383,Z1383⟩,⟨Z2311,(R Z7493 u82 82),Z2311,Z2311⟩,Z3635⟩,⟨⟨Z377,(R Z6198 u74 74),Z377,Z377⟩,⟨(R u32 Z1582 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7602 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3878⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6538 u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7239 u74 74) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7724 u89 89) u118 118) u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5069⟩,⟨⟨Z967,(R Z6815 u122 122),Z967,Z967⟩,⟨Z2110,(R Z7354 u98 98),Z2110,Z2110⟩,Z3337,Z5287⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6030,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1420 32),(R Z7057 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2340,(R (R Z7513 u82 82) u89 89),Z2340,Z2340⟩,Z3697⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6294 u82 82),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1644 96),Z7150,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R (R Z7640 u21 21) u85 85) u89 89) u122 122),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z4769⟩,⟨⟨Z671,Z6733,Z671,Z671⟩,⟨Z1936,(R Z7265 u74 74),Z1936,Z1936⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7773 u122 122),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5117⟩,⟨⟨Z1113,(R Z6839 u98 98),Z1113,Z1113⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7391 u118 118),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3418,Z5460⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6082 u118 118),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1485,(R (R Z7084 u82 82) u89 89),Z1485,Z1485⟩,⟨(R u112 Z2377 112),(R Z7539 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3760⟩,⟨⟨(R Z538 u9 9),(R Z6394 u82 82),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2750,(R (R Z7660 u21 21) u85 85),Z2750,Z2750⟩,Z4916⟩,⟨⟨Z737,(R (R Z6754 u74 74) u98 98),Z737,Z737⟩,⟨(R u119 Z2009 119),(R Z7304 u122 122),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3184,Z5160⟩,⟨⟨(R u32 Z1209 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2227,(R Z7420 u122 122),Z2227,Z2227⟩,Z3467,Z5598⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5720,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z6975 u21 21) u85 85),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2275 112),(R Z7456 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3579⟩,⟨⟨(R Z326 u5 5),(R Z6158 u122 122),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1549 96),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3861⟩,⟨⟨Z590,(R (R Z6465 u21 21) u85 85),Z590,Z590⟩,⟨Z1819,(R (R Z7224 u74 74) u122 122),Z1819,Z1819⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7697 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5025⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6793 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2065 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5258⟩⟩,⟨⟨⟨Z149,Z5954,Z149,Z149⟩,⟨Z1396,(R (R Z7043 u74 74) u98 98),Z1396,Z1396⟩,⟨Z2315,(R Z7499 u82 82),Z2315,Z2315⟩,Z3642⟩,⟨⟨Z382,(R Z6226 u74 74),Z382,Z382⟩,⟨(R u96 Z1603 96),(R Z7130 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R Z7613 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3883⟩,⟨⟨Z650,Z6574,Z650,Z650⟩,⟨Z1901,(R (R (R Z7245 u74 74) u89 89) u122 122),Z1901,Z1901⟩,⟨Z3052,(R Z7741 u98 98),Z3052,Z3052⟩,Z5077⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6820 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7360 u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3359,Z5305⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6046 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1432 32),Z7061,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2344,(R (R (R Z7519 u82 82) u89 89) u122 122),Z2344,Z2344⟩,Z3704⟩,⟨⟨Z512,Z6322,Z512,Z512⟩,⟨(R u96 Z1648 96),(R (R Z7164 u118 118) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u114 Z2666 114) 116),(R (R (R Z7644 u21 21) u85 85) u98 98),(R u116 (R u114 Z2666 114) 116),(R u116 (R u114 Z2666 114) 116)⟩,Z4779⟩,⟨⟨Z695,(R Z6737 u89 89),Z695,Z695⟩,⟨Z1954,(R (R Z7275 u74 74) u122 122),Z1954,Z1954⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7789 u118 118),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5128⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6847 u98 98),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R Z7401 u82 82) u98 98),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3430,Z5479⟩⟩,⟨⟨⟨Z286,Z6100,Z286,Z286⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7088 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2387 112),(R (R Z7547 u82 82) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3764⟩,⟨⟨Z548,Z6413,Z548,Z548⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7199 u74 74) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u119 Z2821 119),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4932⟩,⟨⟨Z747,Z6764,Z747,Z747⟩,⟨(R u119 Z2017 119),(R (R Z7309 u82 82) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R (R Z3210 u118 118) u122 122),Z5184⟩,⟨⟨(R u32 Z1221 32),(R (R Z6906 u74 74) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2231,(R (R Z7426 u21 21) u85 85),Z2231,Z2231⟩,Z3493,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5743,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6985 u89 89),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2286 112),(R Z7469 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3615⟩,⟨⟨(R Z349 u67 67),(R (R Z6178 u74 74) u82 82),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1561 96),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z7586 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3866⟩,⟨⟨(R Z613 u74 74),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u116 Z1850 116),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u51 Z3008 51),(R Z7704 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z5060⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6799 u82 82),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2076 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3321,Z5263⟩⟩,⟨⟨⟨Z161,(R Z5974 u82 82),Z161,Z161⟩,⟨(R Z1407 u89 89),(R (R Z7048 u74 74) u118 118),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2327,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2327,Z2327⟩,Z3661⟩,⟨⟨(R u65 Z443 65),(R (R Z6246 u21 21) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1607 96),(R Z7136 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R (R Z7624 u118 118) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4741⟩,⟨⟨Z657,(R Z6618 u122 122),Z657,Z657⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7250 u74 74) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z3078 u52 52),(R Z7752 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5095⟩,⟨⟨Z992,(R (R (R Z6826 u21 21) u85 85) u122 122),Z992,Z992⟩,⟨(R (R Z2135 u97 97) u121 121),Z7368,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3385,Z5368⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6056 u21 21) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1450 96),(R Z7068 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3716⟩,⟨⟨Z520,(R (R (R Z6356 u21 21) u82 82) u85 85),Z520,Z520⟩,⟨(R u96 Z1652 96),(R (R Z7174 u74 74) u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u114 Z2670 114) 116),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u116 (R u114 Z2670 114) 116),(R u116 (R u114 Z2670 114) 116)⟩,Z4854⟩,⟨⟨Z707,(R Z6743 u118 118),Z707,Z707⟩,⟨(R Z1974 u118 118),(R (R Z7291 u74 74) u122 122),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3158,Z7802,Z3158,Z3158⟩,Z5142⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6860 u122 122),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2204,(R (R Z7406 u82 82) u118 118),Z2204,Z2204⟩,Z3437,Z5511⟩⟩,⟨⟨⟨Z293,(R Z6114 u82 82),Z293,Z293⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7094 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2401,(R (R (R Z7558 u82 82) u118 118) u122 122),Z2401,Z2401⟩,Z3829⟩,⟨⟨(R Z560 u67 67),Z6446,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1774,(R (R (R Z7205 u74 74) u82 82) u98 98),Z1774,Z1774⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4969⟩,⟨⟨Z771,(R Z6768 u89 89),Z771,Z771⟩,⟨(R u119 Z2022 119),(R (R Z7315 u82 82) u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3235 u55 55),Z5203⟩,⟨⟨(R u96 Z1244 96),(R Z6935 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2239,(R (R Z7432 u21 21) u85 85),Z2239,Z2239⟩,Z3505,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5757,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,(R Z7017 u118 118),Z1374,Z1374⟩,⟨Z2302,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2302,Z2302⟩,Z3619⟩,⟨⟨Z354,(R (R (R Z6188 u21 21) u74 74) u85 85),Z354,Z354⟩,⟨(R u32 Z1575 32),(R (R Z7118 u89 89) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R (R Z7594 u98 98) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3872⟩,⟨⟨Z621,(R (R Z6492 u21 21) u85 85),Z621,Z621⟩,⟨(R u116 Z1864 116),(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3031,(R Z7711 u89 89),Z3031,Z3031⟩,Z5065⟩,⟨⟨(R u51 Z946 51),(R (R Z6806 u21 21) u85 85),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7346 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3327,Z5267⟩⟩,⟨⟨⟨Z179,(R Z5990 u98 98),Z179,Z179⟩,⟨Z1411,Z7053,Z1411,Z1411⟩,⟨Z2333,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z2333,Z2333⟩,Z3668⟩,⟨⟨Z471,Z6266,Z471,Z471⟩,⟨(R u32 Z1632 32),Z7143,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4758⟩,⟨⟨Z667,(R Z6688 u118 118),Z667,Z667⟩,⟨Z1929,(R (R Z7256 u74 74) u98 98),Z1929,Z1929⟩,⟨Z3108,(R (R Z7762 u98 98) u118 118),Z3108,Z3108⟩,Z5104⟩,⟨⟨(R u116 Z1024 116),(R Z6832 u89 89),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2146,(R Z7378 u118 118),Z2146,Z2146⟩,Z3399,Z5436⟩⟩,⟨⟨⟨Z261,Z6066,Z261,Z261⟩,⟨Z1472,(R Z7077 u118 118),Z1472,Z1472⟩,⟨(R u48 Z2363 48),(R Z7531 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3741⟩,⟨⟨Z531,(R (R Z6384 u82 82) u118 118),Z531,Z531⟩,⟨(R u96 Z1656 96),(R Z7180 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2674 116),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4904⟩,⟨⟨(R Z723 u74 74),(R Z6749 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1990,(R Z7297 u98 98),Z1990,Z1990⟩,⟨Z3175,Z7832,Z3175,Z3175⟩,Z5146⟩,⟨⟨(R u119 Z1184 119),(R (R Z6875 u118 118) u122 122),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2218,(R (R Z7411 u21 21) u85 85),Z2218,Z2218⟩,Z3446,Z5588⟩⟩,⟨⟨⟨Z297,(R Z6126 u89 89),Z297,Z297⟩,⟨(R u32 Z1522 32),Z7098,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3842⟩,⟨⟨Z565,(R (R (R Z6454 u21 21) u85 85) u98 98),Z565,Z565⟩,⟨(R u51 Z1785 51),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z7686 u21 21) u85 85) u122 122),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4985⟩,⟨⟨Z775,Z6777,Z775,Z775⟩,⟨(R u48 Z2032 48),(R Z7321 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 Z3255 119),Z5230⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6951 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7437 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3536,Z5632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1317,Z1317⟩,⟨(R u112 Z2269 112),(R (R Z7448 u98 98) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3560⟩,⟨⟨Z308,(R Z6149 u118 118),Z308,Z308⟩,⟨(R u32 Z1535 32),Z7105,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3858⟩,⟨⟨Z574,(R (R Z6462 u21 21) u85 85),Z574,Z574⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7217 u74 74) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2962,(R (R (R Z7694 u89 89) u98 98) u122 122),Z2962,Z2962⟩,Z5015⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6785,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2050 48),(R (R (R Z7333 u21 21) u85 85) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5242⟩⟩,⟨⟨⟨Z141,Z5841,Z141,Z141⟩,⟨Z1385,(R Z7040 u74 74),Z1385,Z1385⟩,⟨Z2312,(R Z7494 u82 82),Z2312,Z2312⟩,Z3637⟩,⟨⟨Z378,(R Z6202 u74 74),Z378,Z378⟩,⟨(R u96 Z1599 96),(R (R Z7125 u89 89) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),Z7605,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3879⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6552 u98 98) u118 118),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7240 u74 74) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7725 u89 89) u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5070⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6816,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2113,(R Z7355 u98 98),Z2113,Z2113⟩,Z3339,Z5298⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6034 u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1426 32),(R Z7058 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2341,(R (R Z7514 u82 82) u89 89),Z2341,Z2341⟩,Z3699⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6302 u21 21) u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),(R Z7153 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z4773⟩,⟨⟨Z676,(R Z6734 u82 82),Z676,Z676⟩,⟨Z1937,(R (R Z7269 u74 74) u122 122),Z1937,Z1937⟩,⟨(R (R Z3131 u53 53) u57 57),Z7774,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5120⟩,⟨⟨Z1114,(R Z6840 u98 98),Z1114,Z1114⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7395 u122 122),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3420,Z5461⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6084 u118 118),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1490 u21 21),(R (R Z7085 u82 82) u98 98),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2378 112),(R (R Z7543 u82 82) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3761⟩,⟨⟨Z539,(R Z6398 u82 82),Z539,Z539⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7191 u74 74) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2754,(R (R (R Z7664 u21 21) u85 85) u122 122),Z2754,Z2754⟩,Z4924⟩,⟨⟨Z738,(R Z6757 u74 74),Z738,Z738⟩,⟨Z2014,Z7306,Z2014,Z2014⟩,Z3194,Z5167⟩,⟨⟨(R u32 Z1212 32),(R Z6890 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2228,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2228,Z2228⟩,Z3488,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5723,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7458 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3589⟩,⟨⟨Z336,Z6162,Z336,Z336⟩,⟨(R u96 Z1556 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R (R Z7578 u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3862⟩,⟨⟨Z591,(R (R Z6466 u21 21) u85 85),Z591,Z591⟩,⟨Z1822,(R Z7225 u74 74),Z1822,Z1822⟩,⟨Z2999,(R Z7698 u89 89),Z2999,Z2999⟩,Z5027⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2067 112),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5259⟩⟩,⟨⟨⟨Z150,Z5958,Z150,Z150⟩,⟨Z1403,(R Z7044 u74 74),Z1403,Z1403⟩,⟨Z2318,(R Z7500 u82 82),Z2318,Z2318⟩,Z3651⟩,⟨⟨Z403,(R Z6230 u74 74),Z403,Z403⟩,⟨(R u96 Z1604 96),(R (R Z7132 u98 98) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z7615 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3884⟩,⟨⟨Z651,(R Z6581 u118 118),Z651,Z651⟩,⟨Z1912,(R (R Z7247 u74 74) u89 89),Z1912,Z1912⟩,⟨Z3055,(R (R Z7745 u98 98) u122 122),Z3055,Z3055⟩,Z5078⟩,⟨⟨Z989,(R (R Z6821 u21 21) u85 85),Z989,Z989⟩,⟨(R Z2131 u97 97),(R Z7361 u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3372,Z5306⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6048 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1444 96),(R Z7063 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2345,(R (R Z7522 u82 82) u98 98),Z2345,Z2345⟩,Z3706⟩,⟨⟨Z517,Z6324,Z517,Z517⟩,⟨(R u96 Z1649 96),(R Z7165 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u114 Z2667 114) 116),(R (R (R Z7645 u21 21) u85 85) u98 98),(R u116 (R u114 Z2667 114) 116),(R u116 (R u114 Z2667 114) 116)⟩,Z4804⟩,⟨⟨Z697,(R Z6738 u98 98),Z697,Z697⟩,⟨Z1959,(R (R (R Z7284 u74 74) u118 118) u122 122),Z1959,Z1959⟩,⟨(R Z3155 u117 117),(R Z7794 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5133⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6848,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2189,(R Z7402 u82 82),Z2189,Z2189⟩,Z3433,Z5480⟩⟩,⟨⟨⟨Z288,(R Z6102 u74 74),Z288,Z288⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7090 u82 82) u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2388 112),(R (R Z7549 u82 82) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3813⟩,⟨⟨Z550,Z6415,Z550,Z550⟩,⟨Z1765,(R (R Z7202 u74 74) u82 82),Z1765,Z1765⟩,⟨(R u119 Z2822 119),(R (R (R Z7670 u21 21) u85 85) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4939⟩,⟨⟨Z761,(R Z6765 u82 82),Z761,Z761⟩,⟨Z2018,(R (R Z7310 u82 82) u98 98),Z2018,Z2018⟩,Z3211,Z5185⟩,⟨⟨(R u96 Z1229 96),(R (R Z6912 u74 74) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2235,(R (R Z7427 u21 21) u85 85),Z2235,Z2235⟩,Z3495,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5744,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R (R Z6987 u89 89) u118 118),Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R Z7471 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3616⟩,⟨⟨(R Z351 u67 67),(R Z6182 u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1570,(R (R (R Z7115 u21 21) u85 85) u122 122),Z1570,Z1570⟩,⟨(R u112 Z2434 112),(R Z7589 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3868⟩,⟨⟨(R Z614 u74 74),(R (R (R Z6482 u21 21) u85 85) u122 122),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u116 Z1852 116),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3009,(R Z7705 u89 89),Z3009,Z3009⟩,Z5062⟩,⟨⟨Z936,(R (R Z6803 u82 82) u122 122),Z936,Z936⟩,⟨Z2079,(R (R Z7343 u89 89) u98 98),Z2079,Z2079⟩,Z3323,Z5264⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z5982 u21 21) u85 85),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1408 u89 89),(R (R Z7050 u74 74) u122 122),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2328,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2328,Z2328⟩,Z3663⟩,⟨⟨(R u65 Z447 65),(R (R Z6248 u21 21) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1608 96),Z7137,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7625 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4742⟩,⟨⟨Z658,(R Z6642 u122 122),Z658,Z658⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7252 u74 74) u98 98) u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 Z3086 116),(R Z7753 u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5097⟩,⟨⟨(R Z1014 u52 52),(R (R Z6827 u21 21) u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2136,Z7370,Z2136,Z2136⟩,Z3394,Z5386⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6058 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1456 96),Z7069,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7528 u82 82) u98 98) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3719⟩,⟨⟨Z521,(R (R Z6358 u82 82) u89 89),Z521,Z521⟩,⟨(R u96 Z1653 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2671 116),(R (R (R Z7651 u21 21) u85 85) u98 98),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4861⟩,⟨⟨Z717,(R Z6745 u122 122),Z717,Z717⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z7293 u82 82),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z3163,(R (R Z7809 u118 118) u122 122),Z3163,Z3163⟩,Z5143⟩,⟨⟨Z1148,Z6861,Z1148,Z1148⟩,⟨Z2205,(R (R Z7408 u82 82) u122 122),Z2205,Z2205⟩,Z3439,Z5537⟩⟩,⟨⟨⟨Z294,Z6118,Z294,Z294⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7095 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7559 u82 82) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3830⟩,⟨⟨(R Z562 u67 67),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u51 Z1775 51),(R (R Z7206 u74 74) u82 82),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4979⟩,⟨⟨Z772,(R Z6769 u98 98),Z772,Z772⟩,⟨(R u119 Z2023 119),(R (R Z7317 u82 82) u122 122),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3236 u55 55),Z5211⟩,⟨⟨(R u96 Z1247 96),(R Z6941 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2241,(R (R Z7433 u21 21) u85 85),Z2241,Z2241⟩,Z3510,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,(R Z7019 u122 122),Z1375,Z1375⟩,⟨Z2305,(R (R Z7490 u82 82) u89 89),Z2305,Z2305⟩,Z3620⟩,⟨⟨Z372,(R (R Z6193 u74 74) u98 98),Z372,Z372⟩,⟨(R u32 Z1576 32),(R Z7119 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),(R Z7595 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3874⟩,⟨⟨Z622,(R (R Z6494 u89 89) u98 98),Z622,Z622⟩,⟨(R Z1866 u98 98),(R (R (R Z7236 u21 21) u74 74) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z3032,(R (R Z7713 u89 89) u118 118),Z3032,Z3032⟩,Z5066⟩,⟨⟨(R u51 Z954 51),(R Z6807 u89 89),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7348 u89 89) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3328,Z5272⟩⟩,⟨⟨⟨Z186,Z5994,Z186,Z186⟩,⟨(R Z1412 u89 89),(R Z7054 u82 82),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2334,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2334,Z2334⟩,Z3670⟩,⟨⟨Z472,(R Z6274 u118 118),Z472,Z472⟩,⟨(R u32 Z1636 32),Z7144,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4761⟩,⟨⟨Z668,(R Z6720 u89 89),Z668,Z668⟩,⟨Z1930,(R Z7257 u74 74),Z1930,Z1930⟩,⟨Z3109,(R (R Z7766 u98 98) u122 122),Z3109,Z3109⟩,Z5105⟩,⟨⟨(R u116 Z1025 116),(R (R Z6834 u89 89) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2152,(R Z7380 u122 122),Z2152,Z2152⟩,Z3412,Z5455⟩⟩,⟨⟨⟨Z262,Z6070,Z262,Z262⟩,⟨Z1476,(R Z7079 u122 122),Z1476,Z1476⟩,⟨(R u48 Z2364 48),(R Z7532 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3756⟩,⟨⟨(R Z533 u9 9),(R (R Z6390 u82 82) u122 122),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z7185 u74 74) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4910⟩,⟨⟨Z724,(R (R Z6750 u74 74) u82 82),Z724,Z724⟩,⟨(R Z2002 u55 55),Z7298,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3176,(R Z7848 u118 118),Z3176,Z3176⟩,Z5147⟩,⟨⟨(R u119 Z1192 119),(R Z6876 u118 118),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2223,(R Z7412 u89 89),Z2223,Z2223⟩,Z3447,Z5591⟩⟩,⟨⟨⟨Z298,(R Z6130 u98 98),Z298,Z298⟩,⟨(R u32 Z1523 32),Z7099,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3847⟩,⟨⟨Z567,(R (R (R Z6456 u21 21) u85 85) u98 98),Z567,Z567⟩,⟨(R Z1787 u33 33),(R (R (R Z7212 u74 74) u82 82) u122 122),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2866 u52 52),(R (R Z7688 u89 89) u98 98),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4988⟩,⟨⟨Z777,Z6778,Z777,Z777⟩,⟨(R u48 Z2039 48),Z7324,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3260,Z5236⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6956 u82 82) u122 122),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3553,Z5633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,(R (R Z6973 u21 21) u85 85),Z1327,Z1327⟩,⟨(R u112 Z2273 112),(R (R Z7450 u98 98) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3561⟩,⟨⟨Z309,(R Z6150 u118 118),Z309,Z309⟩,⟨(R u96 Z1547 96),Z7106,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3859⟩,⟨⟨Z580,(R (R Z6463 u21 21) u85 85),Z580,Z580⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7219 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7695 u89 89) u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z5016⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6788 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2058 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5247⟩⟩,⟨⟨⟨Z146,Z5871,Z146,Z146⟩,⟨Z1394,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1394,Z1394⟩,⟨Z2313,(R (R Z7496 u82 82) u118 118),Z2313,Z2313⟩,Z3639⟩,⟨⟨Z379,(R (R Z6216 u74 74) u118 118),Z379,Z379⟩,⟨(R u96 Z1600 96),(R Z7126 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7609 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3880⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6558 u98 98) u122 122),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7241 u74 74) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7738 u98 98) u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5071⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2116,(R (R Z7357 u98 98) u118 118),Z2116,Z2116⟩,Z3351,Z5303⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6038,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1430 32),Z7059,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2342,(R (R Z7515 u82 82) u89 89),Z2342,Z2342⟩,Z3701⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6304 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1646 96),(R Z7155 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z4774⟩,⟨⟨Z677,Z6735,Z677,Z677⟩,⟨Z1943,(R Z7270 u74 74),Z1943,Z1943⟩,⟨Z3147,(R Z7779 u122 122),Z3147,Z3147⟩,Z5122⟩,⟨⟨(R Z1119 u21 21),(R (R Z6845 u98 98) u122 122),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,Z3424,Z5462⟩⟩,⟨⟨⟨Z283,(R Z6092 u122 122),Z283,Z283⟩,⟨Z1502,(R Z7086 u82 82),Z1502,Z1502⟩,⟨(R u112 Z2385 112),(R Z7544 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3762⟩,⟨⟨Z541,(R Z6400 u82 82),Z541,Z541⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7192 u74 74) u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7665 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4926⟩,⟨⟨Z739,(R (R Z6759 u74 74) u118 118),Z739,Z739⟩,⟨(R u119 Z2015 119),(R Z7307 u82 82),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R (R Z3205 u118 118) u122 122),Z5178⟩,⟨⟨(R u32 Z1218 32),(R (R Z6903 u74 74) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2229,(R (R (R Z7424 u21 21) u85 85) u98 98),Z2229,Z2229⟩,Z3489,Z5603⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z5727,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R Z6979 u21 21) u85 85) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2280 112),Z7461,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3613⟩,⟨⟨(R Z347 u67 67),Z6166,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R Z7581 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3863⟩,⟨⟨Z600,(R (R Z6468 u21 21) u85 85),Z600,Z600⟩,⟨(R Z1842 u52 52),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u51 Z3004 51),(R (R Z7700 u89 89) u118 118),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z5058⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6796 u82 82) u98 98),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2071 112),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3317,Z5260⟩⟩,⟨⟨⟨Z158,(R Z5962 u74 74),Z158,Z158⟩,⟨Z1404,(R Z7045 u74 74),Z1404,Z1404⟩,⟨Z2319,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z2319,Z2319⟩,Z3656⟩,⟨⟨Z404,Z6234,Z404,Z404⟩,⟨(R u96 Z1605 96),(R (R Z7134 u98 98) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),Z7616,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3885⟩,⟨⟨Z652,(R Z6590 u122 122),Z652,Z652⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7248 u74 74) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3056,(R Z7746 u98 98),Z3056,Z3056⟩,Z5083⟩,⟨⟨Z990,(R (R Z6822 u21 21) u85 85),Z990,Z990⟩,⟨(R (R Z2133 u97 97) u121 121),Z7362,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3375,Z5342⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6050,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1445 96),(R Z7065 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2348,(R (R Z7523 u82 82) u98 98),Z2348,Z2348⟩,Z3708⟩,⟨⟨Z518,(R Z6338 u122 122),Z518,Z518⟩,⟨(R u96 Z1650 96),(R Z7170 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u114 Z2668 114) 116),(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118),(R u116 (R u114 Z2668 114) 116),(R u116 (R u114 Z2668 114) 116)⟩,Z4812⟩,⟨⟨Z705,Z6739,Z705,Z705⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7285 u74 74) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7800 u122 122),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5140⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6851 u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2202,(R Z7403 u82 82),Z2202,Z2202⟩,Z3434,Z5505⟩⟩,⟨⟨⟨Z291,Z6106,Z291,Z291⟩,⟨(R Z1515 u89 89),(R (R Z7092 u82 82) u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2389 112),(R Z7550 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3816⟩,⟨⟨Z557,Z6422,Z557,Z557⟩,⟨(R u51 Z1771 51),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u119 Z2823 119),(R (R Z7671 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4942⟩,⟨⟨Z764,Z6766,Z764,Z764⟩,⟨(R u119 Z2019 119),(R Z7312 u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3233 u55 55),Z5186⟩,⟨⟨(R u96 Z1235 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R (R (R Z7429 u21 21) u85 85) u118 118),Z2236,Z2236⟩,Z3496,Z5614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5745,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,(R (R Z6989 u89 89) u122 122),Z1371,Z1371⟩,⟨Z2292,(R (R Z7480 u118 118) u122 122),Z2292,Z2292⟩,Z3617⟩,⟨⟨(R Z352 u67 67),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1573 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R Z7590 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3869⟩,⟨⟨(R Z617 u74 74),(R (R Z6488 u21 21) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1853,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1853,Z1853⟩,⟨(R u51 Z3017 51),(R (R Z7707 u89 89) u118 118),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z5063⟩,⟨⟨Z944,(R Z6804 u82 82),Z944,Z944⟩,⟨Z2083,(R Z7344 u89 89),Z2083,Z2083⟩,Z3325,Z5265⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z5984 u21 21) u85 85),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R Z1409 u89 89),(R Z7051 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2329,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2329,Z2329⟩,Z3665⟩,⟨⟨(R u65 Z450 65),(R Z6250 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1628 32),(R Z7140 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),(R Z7626 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4751⟩,⟨⟨Z665,(R (R Z6680 u118 118) u122 122),Z665,Z665⟩,⟨Z1924,(R (R (R Z7254 u74 74) u98 98) u122 122),Z1924,Z1924⟩,⟨(R Z3101 u122 122),(R (R (R Z7760 u98 98) u118 118) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z5101⟩,⟨⟨(R u116 Z1022 116),(R (R Z6828 u21 21) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2144,(R Z7374 u122 122),Z2144,Z2144⟩,Z3395,Z5388⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z6062 u98 98),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1458 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R (R Z7529 u82 82) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3724⟩,⟨⟨Z522,(R Z6366 u82 82),Z522,Z522⟩,⟨(R u96 Z1654 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2672 116),(R (R Z7652 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4872⟩,⟨⟨(R Z720 u74 74),Z6746,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7295 u21 21) u85 85),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z3166,(R Z7815 u122 122),Z3166,Z3166⟩,Z5144⟩,⟨⟨(R Z1173 u55 55),Z6862,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2212,(R Z7409 u82 82),Z2212,Z2212⟩,Z3443,Z5540⟩⟩,⟨⟨⟨Z295,(R (R Z6122 u21 21) u85 85),Z295,Z295⟩,⟨Z1519,(R Z7096 u89 89),Z1519,Z1519⟩,⟨(R u48 Z2403 48),(R (R Z7564 u82 82) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3831⟩,⟨⟨(R Z563 u67 67),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1783,(R (R Z7207 u74 74) u82 82),Z1783,Z1783⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4981⟩,⟨⟨Z773,Z6771,Z773,Z773⟩,⟨Z2025,(R Z7318 u82 82),Z2025,Z2025⟩,(R u119 Z3248 119),Z5213⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2242,(R (R Z7434 u89 89) u98 98),Z2242,Z2242⟩,Z3515,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5809,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,(R Z7037 u74 74),Z1376,Z1376⟩,⟨Z2306,(R (R Z7491 u82 82) u98 98),Z2306,Z2306⟩,Z3632⟩,⟨⟨Z374,(R (R Z6194 u74 74) u98 98),Z374,Z374⟩,⟨(R u32 Z1578 32),(R Z7120 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R Z7596 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3875⟩,⟨⟨Z628,(R Z6498 u89 89),Z628,Z628⟩,⟨Z1871,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1871,Z1871⟩,⟨Z3035,(R (R Z7715 u89 89) u122 122),Z3035,Z3035⟩,Z5067⟩,⟨⟨(R u51 Z956 51),Z6811,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7350 u89 89) u122 122),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3333,Z5278⟩⟩,⟨⟨⟨Z187,(R Z6018 u122 122),Z187,Z187⟩,⟨Z1413,Z7055,Z1413,Z1413⟩,⟨Z2338,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2338,Z2338⟩,Z3675⟩,⟨⟨Z475,(R Z6282 u122 122),Z475,Z475⟩,⟨(R u32 Z1642 32),(R Z7147 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4763⟩,⟨⟨Z669,(R Z6731 u74 74),Z669,Z669⟩,⟨Z1931,(R (R Z7260 u74 74) u118 118),Z1931,Z1931⟩,⟨Z3115,(R Z7768 u98 98),Z3115,Z3115⟩,Z5110⟩,⟨⟨(R Z1036 u82 82),(R (R Z6836 u89 89) u122 122),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2156,(R (R Z7389 u118 118) u122 122),Z2156,Z2156⟩,Z3413,Z5457⟩⟩,⟨⟨⟨Z263,Z6074,Z263,Z263⟩,⟨Z1478,(R Z7082 u82 82),Z1478,Z1478⟩,⟨(R u112 Z2375 112),(R (R Z7534 u82 82) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3758⟩,⟨⟨(R Z534 u9 9),(R (R Z6392 u82 82) u122 122),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z7188 u74 74) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2748,(R (R Z7658 u21 21) u85 85),Z2748,Z2748⟩,Z4911⟩,⟨⟨Z735,(R (R (R Z6752 u21 21) u74 74) u85 85),Z735,Z735⟩,⟨Z2004,Z7299,Z2004,Z2004⟩,Z3181,Z5150⟩,⟨⟨(R u119 Z1193 119),(R Z6887 u82 82),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2224,Z7415,Z2224,Z2224⟩,Z3452,Z5592⟩⟩,⟨⟨⟨Z299,Z6134,Z299,Z299⟩,⟨(R u32 Z1531 32),Z7100,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3848⟩,⟨⟨Z568,(R (R Z6457 u21 21) u85 85),Z568,Z568⟩,⟨Z1796,(R (R Z7214 u74 74) u82 82),Z1796,Z1796⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R Z7689 u89 89) u98 98),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4992⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6781 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2041 48),Z7325,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5237⟩,⟨⟨Z1309,(R (R Z6959 u21 21) u85 85),Z1309,Z1309⟩,⟨(R u48 Z2254 48),(R (R Z7441 u89 89) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3555,Z5634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6974 u21 21) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7451 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3572⟩,⟨⟨Z310,(R Z6151 u118 118),Z310,Z310⟩,⟨(R u96 Z1548 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3860⟩,⟨⟨Z588,(R (R Z6464 u21 21) u85 85),Z588,Z588⟩,⟨Z1818,(R Z7220 u74 74),Z1818,Z1818⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7696 u89 89) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5022⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6792,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2061 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5253⟩⟩,⟨⟨⟨Z147,Z5883,Z147,Z147⟩,⟨Z1395,(R (R Z7042 u74 74) u89 89),Z1395,Z1395⟩,⟨Z2314,(R (R Z7498 u82 82) u122 122),Z2314,Z2314⟩,Z3641⟩,⟨⟨Z380,(R (R Z6222 u74 74) u122 122),Z380,Z380⟩,⟨(R u96 Z1601 96),(R Z7128 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),Z7610,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3881⟩,⟨⟨Z645,(R (R Z6560 u98 98) u122 122),Z645,Z645⟩,⟨Z1899,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1899,Z1899⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7739 u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5072⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2122,(R (R Z7359 u98 98) u122 122),Z2122,Z2122⟩,Z3352,Z5304⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6042,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),Z7060,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2343,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2343,Z2343⟩,Z3703⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6314,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1647 96),Z7156,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u114 Z2665 114) 116),(R (R (R Z7643 u21 21) u85 85) u98 98),(R u116 (R u114 Z2665 114) 116),(R u116 (R u114 Z2665 114) 116)⟩,Z4775⟩,⟨⟨Z678,(R (R Z6736 u21 21) u85 85),Z678,Z678⟩,⟨Z1948,(R (R Z7273 u74 74) u118 118),Z1948,Z1948⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7788 u118 118) u122 122),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5127⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6846 u98 98),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R Z7400 u82 82) u89 89),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,Z3427,Z5478⟩⟩,⟨⟨⟨Z284,Z6094,Z284,Z284⟩,⟨Z1508,(R Z7087 u82 82),Z1508,Z1508⟩,⟨(R u112 Z2386 112),(R Z7545 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3763⟩,⟨⟨Z542,(R (R Z6402 u21 21) u85 85),Z542,Z542⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7197 u74 74) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7666 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4927⟩,⟨⟨Z740,(R Z6762 u74 74),Z740,Z740⟩,⟨Z2016,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2016,Z2016⟩,(R Z3208 u118 118),Z5183⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2230,(R (R Z7425 u21 21) u85 85),Z2230,Z2230⟩,Z3491,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R Z6983 u89 89),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2281 112),(R Z7465 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3614⟩,⟨⟨(R Z348 u67 67),(R Z6174 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R (R Z7583 u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3864⟩,⟨⟨(R Z612 u74 74),(R (R (R Z6474 u21 21) u85 85) u118 118),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1843 u52 52),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 Z3007 51),(R (R Z7702 u89 89) u122 122),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z5059⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6798 u82 82),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2073 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3319,Z5262⟩⟩,⟨⟨⟨Z159,Z5966,Z159,Z159⟩,⟨Z1406,(R Z7046 u74 74),Z1406,Z1406⟩,⟨Z2326,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z2326,Z2326⟩,Z3660⟩,⟨⟨Z405,(R Z6238 u82 82),Z405,Z405⟩,⟨(R u96 Z1606 96),(R Z7135 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),Z7617,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3886⟩,⟨⟨Z654,Z6602,Z654,Z654⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7249 u74 74) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z3077 u52 52),(R Z7747 u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5091⟩,⟨⟨Z991,(R (R (R Z6824 u21 21) u85 85) u118 118),Z991,Z991⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7365 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3384,Z5345⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6054 u21 21) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1446 96),Z7066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2349 48),(R (R Z7524 u82 82) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3712⟩,⟨⟨Z519,(R (R (R Z6354 u21 21) u82 82) u85 85),Z519,Z519⟩,⟨(R u96 Z1651 96),Z7172,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R u114 Z2669 114) 116),(R (R (R (R Z7649 u21 21) u85 85) u98 98) u122 122),(R u116 (R u114 Z2669 114) 116),(R u116 (R u114 Z2669 114) 116)⟩,Z4831⟩,⟨⟨Z706,Z6740,Z706,Z706⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7290 u74 74) u122 122),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7801,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5141⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6856,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2203,(R Z7404 u82 82),Z2203,Z2203⟩,Z3436,Z5508⟩⟩,⟨⟨⟨Z292,Z6110,Z292,Z292⟩,⟨(R Z1516 u85 85),(R Z7093 u82 82),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2390 112),(R Z7551 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3823⟩,⟨⟨(R Z559 u67 67),(R Z6438 u122 122),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u51 Z1773 51),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u119 Z2833 119),(R (R Z7672 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4957⟩,⟨⟨Z768,(R (R Z6767 u21 21) u85 85),Z768,Z768⟩,⟨(R u119 Z2020 119),(R Z7313 u82 82),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3234,Z5197⟩,⟨⟨(R u96 Z1241 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2237,(R (R (R Z7431 u21 21) u85 85) u122 122),Z2237,Z2237⟩,Z3498,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5746,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1372,(R Z7004 u118 118),Z1372,Z1372⟩,⟨Z2295,(R Z7487 u122 122),Z2295,Z2295⟩,Z3618⟩,⟨⟨Z353,(R (R (R Z6186 u21 21) u74 74) u85 85),Z353,Z353⟩,⟨(R u32 Z1574 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),(R (R Z7592 u98 98) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3870⟩,⟨⟨Z618,(R (R Z6490 u21 21) u85 85),Z618,Z618⟩,⟨(R u116 Z1854 116),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u51 Z3019 51),(R Z7710 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z5064⟩,⟨⟨(R u51 Z945 51),(R Z6805 u82 82),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z2084,(R Z7345 u89 89),Z2084,Z2084⟩,Z3326,Z5266⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z5986 u89 89),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1410 u89 89),(R Z7052 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2332,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),Z2332,Z2332⟩,Z3666⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6254 u98 98),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1629 32),(R Z7142 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4757⟩,⟨⟨Z666,(R Z6686 u118 118),Z666,Z666⟩,⟨Z1925,(R (R Z7255 u74 74) u98 98),Z1925,Z1925⟩,⟨Z3105,(R (R Z7761 u98 98) u118 118),Z3105,Z3105⟩,Z5103⟩,⟨⟨Z1023,(R (R Z6829 u89 89) u98 98),Z1023,Z1023⟩,⟨Z2145,Z7375,Z2145,Z2145⟩,Z3397,Z5432⟩⟩,⟨⟨⟨Z247,(R Z6064 u98 98),Z247,Z247⟩,⟨Z1466,(R Z7072 u98 98),Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R (R Z7530 u82 82) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3735⟩,⟨⟨Z529,(R Z6374 u82 82),Z529,Z529⟩,⟨(R u96 Z1655 96),(R (R Z7178 u74 74) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2673 116),(R (R Z7653 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4874⟩,⟨⟨Z721,Z6747,Z721,Z721⟩,⟨Z1977,(R Z7296 u89 89),Z1977,Z1977⟩,⟨Z3167,(R (R Z7824 u118 118) u122 122),Z3167,Z3167⟩,Z5145⟩,⟨⟨(R u119 Z1181 119),(R Z6866 u122 122),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2217,(R Z7410 u82 82),Z2217,Z2217⟩,Z3445,Z5541⟩⟩,⟨⟨⟨Z296,(R (R Z6124 u21 21) u85 85),Z296,Z296⟩,⟨(R u32 Z1521 32),(R Z7097 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R (R Z7565 u82 82) u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3832⟩,⟨⟨(R Z564 u67 67),(R (R (R Z6453 u21 21) u85 85) u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u51 Z1784 51),(R (R Z7208 u74 74) u82 82),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4984⟩,⟨⟨Z774,(R Z6776 u122 122),Z774,Z774⟩,⟨Z2030,(R (R Z7320 u21 21) u85 85),Z2030,Z2030⟩,(R u119 Z3252 119),Z5217⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6948 u82 82) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2247 48),(R Z7435 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3528,Z5630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,(R Z7038 u74 74),Z1380,Z1380⟩,⟨Z2308,(R Z7492 u82 82),Z2308,Z2308⟩,Z3633⟩,⟨⟨Z375,(R (R Z6195 u74 74) u98 98),Z375,Z375⟩,⟨(R u32 Z1580 32),(R Z7121 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R Z7600 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3876⟩,⟨⟨Z634,(R (R Z6516 u89 89) u118 118),Z634,Z634⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7238 u74 74) u89 89) u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3044,(R Z7717 u89 89),Z3044,Z3044⟩,Z5068⟩,⟨⟨(R Z957 u17 17),(R Z6813 u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7351 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3335,Z5280⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6026,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2339,(R (R (R Z7512 u82 82) u89 89) u98 98),Z2339,Z2339⟩,Z3688⟩,⟨⟨Z478,Z6290,Z478,Z478⟩,⟨(R u96 Z1643 96),(R Z7149 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4767⟩,⟨⟨Z670,Z6732,Z670,Z670⟩,⟨Z1934,(R (R Z7262 u74 74) u122 122),Z1934,Z1934⟩,⟨Z3121,(R Z7771 u118 118),Z3121,Z3121⟩,Z5116⟩,⟨⟨Z1095,(R Z6838 u89 89),Z1095,Z1095⟩,⟨Z2158,(R Z7390 u118 118),Z2158,Z2158⟩,Z3417,Z5459⟩⟩,⟨⟨⟨Z267,Z6076,Z267,Z267⟩,⟨Z1482,(R (R (R Z7083 u21 21) u82 82) u85 85),Z1482,Z1482⟩,⟨(R u112 Z2376 112),(R (R Z7536 u82 82) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3759⟩,⟨⟨(R Z536 u9 9),(R Z6393 u82 82),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1723,(R Z7189 u74 74),Z1723,Z1723⟩,⟨Z2749,(R (R Z7659 u21 21) u85 85),Z2749,Z2749⟩,Z4912⟩,⟨⟨Z736,(R (R Z6753 u74 74) u89 89),Z736,Z736⟩,⟨(R u119 Z2006 119),(R Z7302 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3182,Z5152⟩,⟨⟨(R Z1195 u85 85),Z6888,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2226,(R Z7418 u118 118),Z2226,Z2226⟩,Z3456,Z5593⟩⟩,⟨⟨⟨Z300,Z6138,Z300,Z300⟩,⟨(R u32 Z1532 32),(R Z7102 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3849⟩,⟨⟨Z569,(R (R Z6458 u21 21) u85 85),Z569,Z569⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2958,(R (R Z7690 u89 89) u98 98),Z2958,Z2958⟩,Z5007⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6782 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2047 48),Z7330,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5240⟩,⟨⟨Z1315,(R Z6960 u89 89),Z1315,Z1315⟩,⟨(R u48 Z2260 48),(R Z7443 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3557,Z5635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22568 ok22568)
