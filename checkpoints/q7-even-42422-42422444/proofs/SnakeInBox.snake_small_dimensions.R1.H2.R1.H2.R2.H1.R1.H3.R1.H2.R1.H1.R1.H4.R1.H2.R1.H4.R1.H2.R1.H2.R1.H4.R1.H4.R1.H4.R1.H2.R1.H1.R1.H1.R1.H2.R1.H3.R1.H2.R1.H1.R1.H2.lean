import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s38406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445881521099734106334) (lf 130852890460196) (lf 90117)) (node (lf 1035927981531652230) (lf 1144006672784883747) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953832472922519257092) (lf 9150548923247225389096) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 761945) (lf 1157562554328760358) (lf 761945) (lf 761945))) (node (node (lf 1155085) (lf 3490077) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1117024657037197379) (lf 11879702695) (lf 11879702695)) (node (lf 1495245659191222284) (lf 8855337977568157040698) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 128108608430249) (lf 9002641686692668473352) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674566190327676371080) (lf 3195219) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11437512784544570728486) (lf 6715326497336932417564) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1744981) (lf 9150666042126304673878) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 7231871351402665394188) (lf 16175145137) (lf 16175145137))) (node (node (lf 10537361549) (lf 3473789) (lf 10537361549) (lf 10537361549)) (node (lf 16980091067) (lf 6862999530218191224862) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 738668406630522894) (lf 16711884953) (lf 16711884953)) (node (lf 9372058511608756486326) (lf 127552879132686) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 9076843010646034153510) (lf 9463472261)) (node (lf 128104984289447) (lf 1144013269854748707) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468216364308684866) (lf 7600869301964008489006) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777873) (lf 17248600134) (lf 1777873) (lf 1777873))) (node (node (lf 112711552966797) (lf 3457321) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 8043483056850111528976) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112397) (lf 7231862342004387381256) (lf 16175112397) (lf 16175112397))) (node (node (lf 116560313417880) (lf 3490145) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825541145) (lf 8043555121041219354652) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 134151224172660) (lf 14295916741) (lf 14295916741)) (node (lf 68727329169461) (lf 7748524300655548481548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 855771900802187406) (lf 954842291477438480) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341855) (lf 8043681222930297585694) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 91270269943830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 945863679390810134) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 891803995215036551) (lf 3211529) (lf 9076743947946906239044) (lf 891803995215036551)) (node (lf 8560118009301034107016) (lf 1117002666804314147) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486466154191170060422) (lf 8855401021365870575662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 17248878696) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879765196810) (lf 3408183) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16174686377) (lf 8855364976076177129488) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 9298140907827865796680) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929839) (lf 134149546344456) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330573028833030774792) (lf 3285391) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1414164371881811994) (lf 9150422815860589019164) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65427317907479) (lf 17248092168) (lf 65427317907479) (lf 65427317907479)) (node (lf 9150688575524852891828) (lf 9076897039547911536652) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29140078370853) (lf 981870486713819164) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 6641611585233067819048) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 738675009941438490) (lf 14832853197) (lf 14832853197)) (node (lf 140204713140467) (lf 9224110711864247484442) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 110510650499205) (lf 3277079) (lf 135255500439656) (lf 110510650499205)) (node (lf 1417381) (lf 1144027563506122819) (lf 1417381) (lf 1417381)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 1157560359734657128) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310790) (lf 3162439) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622757) (lf 7379454317788934766616) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 8855419053356566134862) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452463) (lf 1071933684510277644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426366930954) (lf 3309943) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 5973401625) (lf 1157533965281181708) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672215) (lf 9224110705267177717774) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1368103) (lf 1080950779503992862) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 1044925284308811812) (lf 8523604047) (lf 8523604047)) (node (lf 14020102025498824769596) (lf 9002758795676143108132) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 1161964990027087876) (lf 9445881518900173848766) (lf 8781596025174830497828) (lf 1161964990027087876)) (node (lf 57727112241161) (lf 981891932693938220) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9150666016837537234984) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056849) (lf 13154656324) (lf 1056849) (lf 1056849))) (node (node (lf 15944059559941) (lf 3195173) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819226791) (lf 1144046259834699888) (lf 12819226791) (lf 12819226791)) (node (lf 14832738501) (lf 8043699252721969889338) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803273) (lf 78074452492296) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537345157) (lf 3342675) (lf 10537345157) (lf 10537345157)) (node (lf 12819292327) (lf 7600770212876601507868) (lf 12819292327) (lf 12819292327)) (node (lf 64327672045651) (lf 9298239996915272777818) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 8781397853597086302220) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414157133615939724) (lf 3383707) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 8043600158137004769310) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 747675612126429198) (lf 52232909905947) (lf 52232909905947)) (node (lf 66528440393785) (lf 137448483930126) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1155205) (lf 3260675) (lf 8560181070686570725444) (lf 1155205)) (node (lf 97318121808009) (lf 1144014369366499382) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486189767) (lf 9371765740242601426990) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3457325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703085) (lf 7895918111459421437968) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 9372080998813587701818) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174915757) (lf 8781388844198808289288) (lf 16174915757) (lf 16174915757))) (node (node (lf 30238650343447) (lf 3195235) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 6862999529118679597084) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 1157503178686709768) (lf 16443416773) (lf 16443416773)) (node (lf 1675407238955171892) (lf 9224263826554996965388) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1318945) (lf 981863889644314640) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8855364983772758523934) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 1056790) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1126008766681628694) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 130855172161606) (lf 40133852274697)) (node (lf 1425580) (lf 981896874993221667) (lf 1425580) (lf 1425580)) (node (lf 40136939708425) (lf 9372062977818008420398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 16509837430) (lf 1876165) (lf 1876165))) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308986037) (lf 9372026932528314974224) (lf 16308986037) (lf 16308986037)) (node (lf 5436448785) (lf 9298276015816687157320) (lf 5436448785) (lf 5436448785)) (node (lf 61030076637231) (lf 8781695088973470040072) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 9371846795140289593372) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 1071945231127920648) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511255) (lf 9529638926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10773132750418740527108) (lf 774706001822973982) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564861) (lf 8043564134837543878696) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 17248239642) (lf 16980353237) (lf 16980353237)) (node (lf 138005018534075) (lf 9076680874462378754074) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 110511187435657) (lf 3408153) (lf 137454926381166) (lf 110511187435657)) (node (lf 97318390243469) (lf 981902372551442467) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 9371900852629469298742) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1157562559160598638) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3342663) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548469) (lf 7896107267041817853976) (lf 1548469) (lf 1548469)) (node (lf 12470404365078758056002) (lf 9372026966613175435342) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1080995317645164718) (lf 7231817308207136849932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 7895963155152276619294) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 945832893064945676) (lf 8120901705) (lf 8120901705)) (node (lf 140204310421719) (lf 8560036925811680657422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1324087980348203042) (lf 1144001175226703902) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1597507) (lf 9371783751342576058408) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 1157559255659610148) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513900345000124) (lf 107763145932836) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 13020217476) (lf 1056889) (lf 108862791794726) (lf 13020217476)) (node (lf 89464347790445215167578120) (lf 963865983540641827) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 117111747289221) (lf 9372062974519473537064) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 1044942876494856260) (lf 1827033) (lf 1827033))) (node (node (lf 42334217707533) (lf 3162407) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583343) (lf 1144050657881211000) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 8043744288718243676218) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 891787497707847688) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295441541) (lf 3440987) (lf 14295441541) (lf 14295441541)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 9298276037806919712880) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023667) (lf 107761535320076) (lf 2023667) (lf 2023667))) (node (node (lf 52228882915351) (lf 684626312694005776) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 7822257243650597011486) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955625000986) (lf 1157540562485264398) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 113643749955258445145505848) (lf 11006148630) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1613957) (lf 3326211) (lf 115461874925636) (lf 1613957)) (node (lf 128104447385737) (lf 981886979388497978) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 9150485876150976970798) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 1157560357452955718) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270731) (lf 3408175) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879702701) (lf 8043537100045640073232) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 9298086864632337252424) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980222125) (lf 7748380183268449107976) (lf 16980222125) (lf 16980222125))) (node (node (lf 1252047977422454807) (lf 3342691) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 8043600157037493141532) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 747686057956655112) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 134149814779916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270353) (lf 1143993478645571600) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 8855419026968287068190) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 127554154201110) (lf 6241869853) (lf 6241869853)) (node (lf 68727732002907) (lf 16375513110) (lf 68727732002907) (lf 68727732002907)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 9224480031222948347974) (lf 9740205152083657170948)) (node (lf 11068316686594672459788) (lf 963883575726948387) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99135754527527676485877768) (lf 9371846808334429126708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1157552661676752978) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3473729) (lf 96217938911367) (lf 96217938911367)) (node (lf 16241836212) (lf 6862891440528599253016) (lf 16241836212) (lf 16241836212)) (node (lf 14027448525) (lf 9372026965513663807564) (lf 14027448525) (lf 14027448525)) (node (lf 13503521126143666798638) (lf 78074720927756) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50029725442059) (lf 3539313) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564859) (lf 9371900838335818137628) (lf 1564859) (lf 1564859)) (node (lf 9076798002144061571270) (lf 1157560353292206088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537923154006) (lf 7231862345302922264590) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 125906229469349) (lf 837756396606275614) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105535) (lf 9371729708147047514152) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 747687708901818404) (lf 16980353181) (lf 16980353181)) (node (lf 1135045111048782010) (lf 127553684439066) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 7379382255801213173892) (lf 3522841) (lf 9076843034835289964626) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1144031961552699427) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 9298122883533751631926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1157562559697469558) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907356971112272592904) (lf 3375437) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 2007221) (lf 8043744270026546003992) (lf 2007221) (lf 2007221)) (node (lf 120410953392339) (lf 9371927890719907987540) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 9002704739286475030540) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1044923633632083980) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323383) (lf 107761669537806) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127004935774343) (lf 918826688061136936) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 11141390374) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634616894) (lf 9224254832549881741348) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4630585349) (lf 2105593) (lf 134151559610406) (lf 4630585349)) (node (lf 101716168335525) (lf 1144009971319816227) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9150485875051465343020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810649) (lf 1157560357318737988) (lf 1810649) (lf 1810649))) (node (node (lf 95117487743109) (lf 3309863) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 7895891089861657165840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330831) (lf 9150566947541339553850) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150666052579047833768) (lf 84671522357256) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295670941) (lf 3375457) (lf 14295670941) (lf 14295670941)) (node (lf 8120639543) (lf 6862945485923151052828) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 88520082333708) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 9002893890470824935436) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 783705503086960656) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 9150422816960100646942) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 1157559254183215118) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 11140382742) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 135253084520516) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 963880284506996808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044231) (lf 8855364992568851546158) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 14094180434) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3375413) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879686313) (lf 7600959357463881646096) (lf 11879686313) (lf 11879686313)) (node (lf 1071978770998018190) (lf 9150548940839411433544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554572898476) (lf 108860778528776) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 31337759301641) (lf 3309929) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 1157533965012746248) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 9076743917160580661260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319057) (lf 711654507528044572) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 9372026940224896368670) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 141303753916438) (lf 8389369933) (lf 8389369933)) (node (lf 69827243630651) (lf 7305649328194964455450) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 92919001325703) (lf 3457297) (lf 135254024044626) (lf 92919001325703)) (node (lf 11879686285) (lf 981897981551394894) (lf 11879686285) (lf 11879686285)) (node (lf 128106595147973) (lf 9372062981116543303732) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1126015366369067090) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 3178821) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1387141674337476644) (lf 6862900447727854010392) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027432137) (lf 8855401038958056620110) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 891789696731103244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738740763) (lf 3162487) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 9298140883638609985564) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101254) (lf 88520081457164) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204444672243) (lf 8560027918612425900046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1026919682631073957) (lf 963857187447791646) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105533) (lf 8855256902879259574312) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 11007172644) (lf 8523604059) (lf 8523604059)) (node (lf 14020102025499227619420) (lf 137449289236506) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 7379454317793767399556) (lf 3293467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142328850567662002214) (lf 1135026961187029027) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8560262142083443753096) (lf 9372026953419035902006) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 7231754255613330292744) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 79724190736521) (lf 3359055) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 6198817663272125448220) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 8855419057754612645974) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16175194321) (lf 7305649320498383061004) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537051025421) (lf 3375485) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 6862972508620426952734) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1157559254048997388) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 7748524301755060109326) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 819750800968704134) (lf 981891932425502760) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734412161093) (lf 9298086847040151207976) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1157552658723962918) (lf 17114587295) (lf 17114587295)) (node (lf 140204578889951) (lf 9076689887159191650340) (lf 140204578889951) (lf 140204578889951)))))) (node (node (node (node (node (lf 548869) (lf 9445881521099734106302) (lf 134151425392676) (lf 548869)) (node (lf 1384489) (lf 1144006672785104936) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 9298122875837170237480) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 761937) (lf 891820489163980868) (lf 761937) (lf 761937))) (node (node (lf 24740152582155) (lf 3359007) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702671) (lf 1135039055815114787) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493409292) (lf 9150485882748046737466) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789388489) (lf 9076428662987640897544) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252850316) (lf 3227987) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 6862900449926877265948) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 9372026971011221946454) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 91268860657676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (node (lf 12685058221) (lf 8043591150937750011934) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 738678859104550926) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 130851414065166) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122437) (lf 3219847) (lf 9224471006431507546150) (lf 1122437)) (node (lf 101716168335497) (lf 963877534855512118) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762355195970) (lf 7600878309163263246382) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105561) (lf 945864784204152902) (lf 2105561) (lf 2105561))) (node (node (lf 774704907479523460) (lf 3506473) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703087) (lf 6346391609265000529936) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9372026955618059157562) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175112365) (lf 7305649318299359805448) (lf 16175112365) (lf 16175112365))) (node (node (lf 116560313385092) (lf 3514795) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639529) (lf 9297933718055750565916) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 137449759055994) (lf 16443416787) (lf 16443416787)) (node (lf 1675407239156768852) (lf 8781541968785162420236) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 999903581619609754) (lf 963849490866135056) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325111) (lf 9371846796239801221150) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051418) (lf 141298384551958) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9445854497302812229816) (lf 1107993268392067094) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1122313) (lf 3227913) (lf 9224480030123436720196) (lf 1122313)) (node (lf 12550791341) (lf 1117002666804314179) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489704943750) (lf 9150548926545760272430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 15973228654) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593097067841052682) (lf 3424567) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16174686353) (lf 9150512881256066826256) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 9371927884122838220872) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 135249057988616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416393353) (lf 3309935) (lf 12416393353) (lf 12416393353)) (node (lf 1414197357364871227) (lf 9297996768450533867548) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 65426780905495) (lf 1157540562082611208) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 9224470992137856385036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773132750418941878306) (lf 981870486714081308) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1056825) (lf 7379481348182792060968) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 1157516374034399258) (lf 16980353243) (lf 16980353243)) (node (lf 140204713140411) (lf 91269800181786) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 110511187370117) (lf 3293463) (lf 137454523727976) (lf 110511187370117)) (node (lf 12684992653) (lf 981901280086278228) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1157562558757945448) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 7895963151853741735960) (lf 1515701) (lf 1515701)) (node (lf 16174948497) (lf 9150566958536455831630) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 1098955282677153804) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10404369013426501148682) (lf 3342711) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16845856923) (lf 6715371534432717832222) (lf 16845856923) (lf 16845856923)) (node (lf 5973385289) (lf 10805673996) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672183) (lf 7305658328797149446158) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30239724216359) (lf 1116979577059827742) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 8855274917277769089064) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 1157552658589745188) (lf 6375989279) (lf 6375989279)) (node (lf 16980599029) (lf 9076545771971115532324) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 8781695104366632828964) (lf 1106053)) (node (lf 57727112224777) (lf 819750794189783086) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 9298239969427482083368) (lf 112713432342661) (lf 112713432342661)) (node (lf 663585) (lf 13154394180) (lf 663585) (lf 663585))) (node (node (lf 24740152582149) (lf 3260709) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745419407) (lf 1135043453861691459) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 7896134307331279798330) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803241) (lf 7748272096877392019464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147990681) (lf 3391829) (lf 12147990681) (lf 12147990681)) (node (lf 16577454263) (lf 7822131141761518780444) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158341) (lf 9372026973210245202010) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007283) (lf 9002758782482003574796) (lf 2007283) (lf 2007283))) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 7379535385880762466334) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195803) (lf 1157532865903755278) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440295513) (lf 10334978070) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 9002902928456405270596) (lf 11074117765)) (node (lf 128104984289445) (lf 1144021519950659638) (lf 128104984289445) (lf 128104984289445)) (node (lf 113812943986823) (lf 8043618181331607306286) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 1071965573770756166) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453707908) (lf 3506477) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 9371864833728054919240) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980418765) (lf 9076536749378697986056) (lf 16980418765) (lf 16980418765))) (node (node (lf 47830836387863) (lf 3228003) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 8043591149838238384156) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 88519813021704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 115458116829196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270367) (lf 1080943082922860560) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9150512888952648220702) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 2105366) (lf 6241869909) (lf 6241869909)) (node (lf 69827377979499) (lf 14093533206) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 134153707094086) (lf 40134926016521)) (node (lf 1523884) (lf 1117004865827602499) (lf 1523884) (lf 1523884)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876133) (lf 17248993398) (lf 1876133) (lf 1876133))) (node (node (lf 96216999387271) (lf 3375425) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308986039) (lf 9372062961325334003728) (lf 16308986039) (lf 16308986039)) (node (lf 7583965257) (lf 9372062992111659581512) (lf 7583965257) (lf 7583965257)) (node (lf 69826438094895) (lf 6051171644292049518604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17044376608779) (lf 3457393) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107355) (lf 8043699236229295472668) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068499) (lf 1098966828892192776) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511223) (lf 6051225688587089690638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517413531813) (lf 783713199668355102) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 8855220874082240544808) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 1157552657918656538) (lf 14832803997) (lf 14832803997)) (node (lf 1144052860663513306) (lf 108861986488346) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 110512261177481) (lf 3424537) (lf 135256305746036) (lf 110512261177481)) (node (lf 11879686309) (lf 981902379597906006) (lf 11879686309) (lf 11879686309)) (node (lf 128106595131529) (lf 8043744286519220420662) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 1157560360539963508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 3408201) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220149) (lf 9371846792941266337816) (lf 16443220149) (lf 16443220149)) (node (lf 1522263958689046594) (lf 9372062995410194464846) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1144046262788145326) (lf 7305604284502109274124) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120409073901723) (lf 3473785) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 8043537107742221467678) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 945844441829752844) (lf 5973286937) (lf 5973286937)) (node (lf 140204310421687) (lf 8781397854696597929998) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059377319) (lf 774711499381112872) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 7600959370658021179432) (lf 565315) (lf 565315)) (node (lf 17114587355) (lf 1157560355171254308) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 7748515306650433257508) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1089541) (lf 1056881) (lf 115459861659686) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 981880382318559267) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 9372080988917983051816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827025) (lf 1157552660737228868) (lf 1827025) (lf 1827025))) (node (node (lf 42334217805837) (lf 3211559) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452239) (lf 1144052852273938467) (lf 16040452239) (lf 16040452239)) (node (lf 44535523106831) (lf 9298122885732774887482) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 9126985736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295670937) (lf 3473755) (lf 14295670937) (lf 14295670937)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 9372063014101892137072) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315731) (lf 7748515293456293724172) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696870927) (lf 711647908310794256) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 7896044219945569435678) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185242) (lf 1157552657113350158) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 113643749955257345633878072) (lf 1071946878649925654) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 127556503011396) (lf 13221798021)) (node (lf 128104984289417) (lf 981891933633462330) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023109831) (lf 9371846805035894243374) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990885) (lf 1126008769299300422) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3440943) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 7896026197850478526480) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416623758) (lf 9371900862525073948744) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 138554573095116) (lf 8781397851398063046664) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1252047979033067543) (lf 3178857) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 882794046778015752) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205941) (lf 135249326424076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319071) (lf 756688304778575896) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9150566932148176764958) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 141302814277654) (lf 6241820749) (lf 6241820749)) (node (lf 68727732002875) (lf 16509747222) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 84122371432583) (lf 3375377) (lf 127557442535506) (lf 84122371432583)) (node (lf 1351112876781576228) (lf 963883575726948419) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 99135754527527676485861384) (lf 9371864822732938641460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1157555960211685458) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3506497) (lf 113810124955783) (lf 113810124955783)) (node (lf 16241868980) (lf 7895909108658213191704) (lf 16241868980) (lf 16241868980)) (node (lf 14027448521) (lf 9372062994310682837068) (lf 14027448521) (lf 14027448521)) (node (lf 13503584176538449985582) (lf 9002650696090946486284) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738724379) (lf 3178869) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 8043744272225569259548) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962176198) (lf 1125988426656464904) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1684415537923153974) (lf 7305649321597894688782) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 99517413499013) (lf 878304192522305566) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548473) (lf 8855247895680004816936) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 747687706754334756) (lf 1826911) (lf 1826911)) (node (lf 1144052310303523002) (lf 130852219371546) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 9076870056433054236754) (lf 7379454313395251101828)) (node (lf 61026184060967) (lf 1080983764853276707) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 9371909859828724056118) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098120) (lf 630578716099051528) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072140) (lf 3391821) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 9372026936926361485336) (lf 12416622757) (lf 12416622757)) (node (lf 133605092925651) (lf 9372026969911710318676) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 9076491715581447454732) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119859250954395) (lf 3195259) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 1157552656979132428) (lf 16711885015) (lf 16711885015)) (node (lf 140204310192311) (lf 8560172033800502018062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 927833887450095656) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 7896134297435675148328) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 17248337958) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186097745982) (lf 108862657576996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 2483134469) (lf 2105585) (lf 135251071254566) (lf 2483134469)) (node (lf 92919941079177) (lf 1144009971319988270) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9372026947921477763116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810641) (lf 1126007669787672644) (lf 1810641) (lf 1810641))) (node (node (lf 95118293082253) (lf 3326247) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 8043465042451602014224) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407095878) (lf 9298140900131284402234) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9150666052578913616040) (lf 7748326140072920563720) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295670917) (lf 3408225) (lf 14295670917) (lf 14295670917)) (node (lf 3825639465) (lf 7379454319987958022172) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 141300398063649) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 9076680866765797359628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 52228882882575) (lf 819734301515366416) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341879) (lf 9297996769550045495326) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 1157560353694859278) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238745) (lf 1107976775717404694) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 137452107808836) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 981894675969933347) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466157489772093634) (lf 9150512897748741242926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 14093918290) (lf 1990851) (lf 1990851))) (node (node (lf 43432789794827) (lf 3391797) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879686289) (lf 7896107262643771342864) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 9298122893429356281928) (lf 1712209) (lf 1712209)) (node (lf 138553767592108) (lf 115457848393736) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10330428900450345598984) (lf 3342697) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 9127075848) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513108) (lf 9076842996352382992396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 878288799225069596) (lf 303139) (lf 303139)) (node (lf 516145) (lf 9372062969021915398174) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 137449758998550) (lf 6241755165) (lf 6241755165)) (node (lf 69827243499579) (lf 90170288537626) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 110511187370119) (lf 3490065) (lf 137453047332946) (lf 110511187370119)) (node (lf 1450157) (lf 1080977167783411747) (lf 1450157) (lf 1450157)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1157562557281550418) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 3195205) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11363716799950966136868) (lf 7895918115857467949080) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 9150548944137946316878) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 9395421196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738707979) (lf 3211639) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001528610971) (lf 9371927859933582409756) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568553951430) (lf 738678858970333196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775538391) (lf 8781388847497343172622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1026915284316102788) (lf 981871586225446942) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1515697) (lf 9150404808059149271080) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 11006910500) (lf 6376087583) (lf 6376087583)) (node (lf 14020102025499227619388) (lf 91270471270436) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1006739467) (lf 3391773) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842871013425166) (lf 1144034160575987747) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 7305541231908302716936) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97316511015049) (lf 3457359) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639938) (lf 9150566962934502342742) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16175194289) (lf 90169349013516) (lf 16175194289) (lf 16175194289))) (node (node (lf 51129237069837) (lf 3391869) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 7379481342685233922078) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 1107962482066202636) (lf 14564368537) (lf 14564368537)) (node (lf 9372063017957968232630) (lf 8560181040999756775438) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1035927981531660455) (lf 1080956277062393896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 46734143692805) (lf 9371873823335123632168) (lf 46734143692805) (lf 46734143692805)) (node (lf 778333) (lf 1157555957258895398) (lf 778333) (lf 778333)) (node (lf 140204578824415) (lf 9224263839749136498724) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 286731) (lf 9445881521099733975230) (lf 135250937036836) (lf 286731)) (node (lf 22542605918217) (lf 819749694678155308) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868503918561476612) (lf 9298140890235679752232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 729169) (lf 1157533969039278148) (lf 729169) (lf 729169))) (node (node (lf 42332338626571) (lf 3490079) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040468655) (lf 1144046255204073507) (lf 16040468655) (lf 16040468655)) (node (lf 14027432133) (lf 9298059835337991585850) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 6051171642093026263048) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252850312) (lf 3277139) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 7379409283991684235292) (lf 16577405111) (lf 16577405111)) (node (lf 64327403610195) (lf 9372062999808240975958) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 7748380185467472363532) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684861581) (lf 3539325) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 6863008537417445982238) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 738668412871671822) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 108864805060676) (lf 11074084997)) (node (lf 128105521160359) (lf 981884780365135907) (lf 128105521160359) (lf 128105521160359)) (node (lf 1468220762757849154) (lf 7896026214343152943150) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777825) (lf 1157540566243360838) (lf 1777825) (lf 1777825))) (node (node (lf 918820095555379332) (lf 3375405) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288703017) (lf 6862900443329807499280) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 9298276008120105762874) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517069) (lf 90169080578056) (lf 16980517069) (lf 16980517069))) (node (node (lf 116560313417860) (lf 3539297) (lf 116560313417860) (lf 116560313417860)) (node (lf 8120639513) (lf 6862972507520915324956) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 725156514947497992) (lf 14564368581) (lf 14564368581)) (node (lf 1675407239156768820) (lf 9002902897670079692812) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8191210140627843104910) (lf 963849490866397200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820241050) (lf 141300532297750) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445854497302006923448) (lf 13288128534) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13745036271621) (lf 3293449) (lf 115462009143366) (lf 13745036271621)) (node (lf 12483674284) (lf 1144024264971190339) (lf 12483674284) (lf 12483674284)) (node (lf 1646665) (lf 9371909855430677545006) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 17248927854) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593105863934074890) (lf 3473719) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12550856885) (lf 9371900831738748370960) (lf 12550856885) (lf 12550856885)) (node (lf 5436448841) (lf 9298239987019668127816) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 137448081276936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14563877001) (lf 3375473) (lf 14563877001) (lf 14563877001)) (node (lf 1548475) (lf 9371783744745506291740) (lf 1548475) (lf 1548475)) (node (lf 119311441748167) (lf 1044923633363648520) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040562678857908) (lf 738668406630432782) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773096719422698307588) (lf 981891931620196380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1056817) (lf 7600842277067709333544) (lf 1056817) (lf 1056817)) (node (lf 14832853149) (lf 1157533966220705818) (lf 14832853149) (lf 14832853149)) (node (lf 139105067032763) (lf 7305793443383040573466) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 110512261111941) (lf 3326231) (lf 134156391448686) (lf 110512261111941)) (node (lf 1548461) (lf 1117009263874179139) (lf 1548461) (lf 1548461)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1157559260625666158) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3260743) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187381) (lf 9371765728147973521432) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341966) (lf 1107962482066112524) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 9396297740) (lf 8120901717) (lf 8120901717)) (node (lf 136905775440055) (lf 91268994875406) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1324083581899038754) (lf 1116979577060089886) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105505) (lf 9150422822457658785832) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 1157555957124677668) (lf 8523603999) (lf 8523603999)) (node (lf 139105067245789) (lf 9224119724561060380708) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1597573) (lf 1056895) (lf 9076870031144286797860) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 927837185984806947) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125908377215173) (lf 9372026945722454507560) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 17248583748) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 24740957921293) (lf 3309861) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 1144050653250650147) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 8043708259921224646714) (lf 14832738445) (lf 14832738445)) (node (lf 132506789159081) (lf 8559928836122088685576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295474329) (lf 3424597) (lf 14295474329) (lf 14295474329)) (node (lf 16577388711) (lf 7895918118056491204636) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632900) (lf 9298276025712291807322) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 9076545758776975998988) (lf 16846348531) (lf 16846348531))) (node (node (lf 17044242358287) (lf 3539327) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 7527109338470707314718) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 10805690382) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528306077753) (lf 747687700647411734) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 9076689904751377694788) (lf 13221601413)) (node (lf 101716168319113) (lf 963872580610506787) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 7600959373956556062766) (lf 127008023060679) (lf 127008023060679)) (node (lf 876611) (lf 1157555959406379078) (lf 876611) (lf 876611))) (node (node (lf 1171471) (lf 3522861) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 7379454313390888255504) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 8855365006862502707272) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980418733) (lf 9224110701968642834440) (lf 16980418733) (lf 16980418733))) (node (node (lf 47832447000599) (lf 3260771) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 141296371154952) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 127552744914956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 270365) (lf 1116971880478695440) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 115457378631702) (lf 6241869901) (lf 6241869901)) (node (lf 69827377979483) (lf 15570108438) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 135253218738246) (lf 40134926082057)) (node (lf 1523886) (lf 1144026463994478627) (lf 1523886) (lf 1523886)) (node (lf 57729259970569) (lf 9371765743541136310324) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 16778535034) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 3408193) (lf 113809185431687) (lf 113809185431687)) (node (lf 12483739828) (lf 9372080975723843518480) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 9372081006510169096264) (lf 5436416017) (lf 5436416017)) (node (lf 13503584177088541573198) (lf 6124958620587021942796) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 8043708243428550230044) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 1157559253780561928) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 84671925010446) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95119098552453) (lf 783713201077731358) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564849) (lf 9150368779262130241576) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 1157555956453589018) (lf 16980353229) (lf 16980353229)) (node (lf 1144052860663513274) (lf 8560181047596826542106) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 110512261243017) (lf 3473689) (lf 137455329034356) (lf 110512261243017)) (node (lf 103915460010125) (lf 1080981565829988387) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906121) (lf 8855401025763917086774) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1157562559563251828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3457353) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482917) (lf 8043699234030272217112) (lf 1482917) (lf 1482917)) (node (lf 1522266157712302146) (lf 9372081009808703979598) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144045712428351662) (lf 84671790792716) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 102265185861787) (lf 3506553) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107771) (lf 8855193846986918133790) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 945832896219463692) (lf 8120901657) (lf 8120901657)) (node (lf 135805995245751) (lf 9002758783581515202574) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96218610196615) (lf 783718698635870248) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 14967070879) (lf 891803996489564198) (lf 14967070879) (lf 14967070879)) (node (lf 69827243729007) (lf 8781532974780047196196) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 872488965) (lf 2105599) (lf 127554489745446) (lf 872488965)) (node (lf 89464347826477860678565896) (lf 1080959575597105187) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7822338331541218279556) (lf 8043618180232095678508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105567) (lf 1157555959272161348) (lf 2105567) (lf 2105567))) (node (node (lf 81000833945388945089052676) (lf 3227943) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458746023) (lf 1144052852273938499) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 9371909862027747311674) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 945830694041600008) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147990661) (lf 3539291) (lf 12147990661) (lf 12147990661)) (node (lf 3825655849) (lf 9297870667660967264284) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 9372081028500401651824) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435))) (node (node (lf 52228882915343) (lf 711647910458277904) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 8043618172535514284062) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 1157555955648282638) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 1107975676205760534) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 130855037943876) (lf 9597689991)) (node (lf 128105521160329) (lf 1080966172666970147) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211393151111) (lf 7896134300734210031662) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876163) (lf 1157562556476244038) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3457327) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 9371765723749927010320) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200782) (lf 8043744296414825070664) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 138554573095084) (lf 107761266884616) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1252047979033116695) (lf 3211625) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 7379535384781250838556) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470535) (lf 1157532865501102088) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641074869) (lf 137448349712396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319069) (lf 981868287690563608) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9298140884738121613342) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 141303216979990) (lf 8389369941) (lf 8389369941)) (node (lf 68727731871803) (lf 16778215446) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 92918464454791) (lf 3408145) (lf 130855977467986) (lf 92918464454791)) (node (lf 1351112876781576204) (lf 963883583041880142) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912455614661) (lf 9371927873127721943092) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1108000967859552338) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 3522881) (lf 113811198697607) (lf 113811198697607)) (node (lf 16241868982) (lf 8043483061248158040088) (lf 16241868982) (lf 16241868982)) (node (lf 16174948559) (lf 9372081008709192351820) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 9076437672385918910476) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 32437673615371) (lf 3277173) (lf 32437673615371) (lf 32437673615371)) (node (lf 16845889723) (lf 8855419025868775440412) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101266) (lf 725157614727577612) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684412239320891446) (lf 90169483231246) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 125906229502117) (lf 927828389891694622) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 7379517376979811090472) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 891802896977936420) (lf 6376087639) (lf 6376087639)) (node (lf 2072701) (lf 134150754304026) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7379454317793297612932) (lf 3244315) (lf 9224480049914646020200) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 1117012562409111587) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9371927874227233570870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098088) (lf 6051162634893771505672) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 9372062965723380514840) (lf 16443187381) (lf 16443187381)) (node (lf 133605361361107) (lf 9372062998708729348180) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161131920359472) (lf 6125057699778824273932) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119859250970779) (lf 3219847) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094009373) (lf 8043555122140730982430) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1098955282677243916) (lf 14564384921) (lf 14564384921)) (node (lf 135805189939383) (lf 9076680867865308987406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 963862685005930536) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 8855364989270316662824) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 1157540564095877158) (lf 17114587343) (lf 17114587343)) (node (lf 115457138711701987074490430) (lf 7748524313849688014884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 4630618117) (lf 3162371) (lf 137450094542886) (lf 4630618117)) (node (lf 128104447402149) (lf 981883680853491747) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1157562556342026308) (lf 2105565) (lf 2105565))) (node (node (lf 112710479126669) (lf 3375401) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 5829873768000938803216) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 9371927876426256826426) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255299691) (lf 8559982879317617229832) (lf 8255299691) (lf 8255299691))) (node (node (lf 98966516727940) (lf 3440993) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825639449) (lf 8043537106642709839900) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 141302814277665) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 9224254819355742208012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550798358) (lf 900799095143686160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9371783745845017919518) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051474) (lf 90170758299670) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 136905641238713) (lf 891820483057057814) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8560235113882099269700) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 981894683016511560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7896134315035445444742) (lf 9298086850338686091310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 133056343867586) (lf 17248698450) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 43433863536651) (lf 3424565) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686381) (lf 8043681215233716191248) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 9371909869724328706120) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028833030774806) (lf 3211631) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624059232283) (lf 8043618171436002656284) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 10805641224) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618513076) (lf 9003083041655174840332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 837755297094647836) (lf 319523) (lf 319523)) (node (lf 499769) (lf 9372080983420424912926) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 141304022384662) (lf 8389369885) (lf 8389369885)) (node (lf 67627146502203) (lf 8781388854094412939290) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 110512261111943) (lf 3522833) (lf 130857453863016) (lf 110512261111943)) (node (lf 12684992677) (lf 1117005965339246659) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035271) (lf 8043618185729653817398) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1157555961688080488) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190414786694) (lf 3293509) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1387172460931514421) (lf 8043492068447412797464) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432081) (lf 9298122896727891165262) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 945832893064855564) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10404224882845128286218) (lf 3252619) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1532059) (lf 9372026939125384740892) (lf 1532059) (lf 1532059)) (node (lf 5973401685) (lf 747686058225090572) (lf 5973401685) (lf 5973401685)) (node (lf 136905775538359) (lf 9002749776382260445198) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1026919682362613892) (lf 981871586225709086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1515681) (lf 9371765736944066543656) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 17248321572) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792889672658288700) (lf 7748380198661611896868) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1812045835) (lf 3440925) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567662002190) (lf 1144034160575987779) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1495245659191222340) (lf 9372080996614564446262) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 132506789404841) (lf 76974940848136) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97316510998665) (lf 3490127) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 6420178592157042720796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970819895490) (lf 9298140915524447191126) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 132507192074449) (lf 7748371178268217606156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020239958042) (lf 3416479) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107373) (lf 7895990176750040891422) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1107962482805096460) (lf 16711885001) (lf 16711885001)) (node (lf 9150697582724241866934) (lf 9002902898769591320590) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1035923583082487942) (lf 1116985074618007587) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953868503918762827842) (lf 8043744278822639026216) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778329) (lf 1157559255793827878) (lf 778329) (lf 778329)) (node (lf 140204578824383) (lf 115459727441956) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 548875) (lf 9445881521099197104318) (lf 137449960325156) (lf 548875)) (node (lf 57727112241189) (lf 981879282806915107) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 9371927866530652176424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 13153894433) (lf 1056857) (lf 1056857))) (node (node (lf 42334217674763) (lf 3178789) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403519221927) (lf 1144046255204073539) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432077) (lf 9371846811632964010042) (lf 14027432077) (lf 14027432077)) (node (lf 128108474212521) (lf 6124958618387998687240) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252833928) (lf 3293523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 9372081014206750490710) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147))) (node (node (lf 14832345229) (lf 3359103) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 7896026205547059920926) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 1157515273717448718) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528440393817) (lf 135249460641806) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7748524331441874059332) (lf 13221568645)) (node (lf 128104447402121) (lf 1144014369366392867) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393167559) (lf 9150404811357684154414) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1044943976006484038) (lf 2105553) (lf 2105553))) (node (node (lf 918828891648401540) (lf 3391789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 9372062984415078187066) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980517037) (lf 7748371176069194350600) (lf 16980517037) (lf 16980517037))) (node (node (lf 954862087519273092) (lf 3162467) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416639157) (lf 8043564128240474112028) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 1157502079175065608) (lf 14832804037) (lf 14832804037)) (node (lf 1675405039931916340) (lf 9076689873965052117004) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 999903581619609742) (lf 981863889644052496) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325087) (lf 8043708244528061857822) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868826) (lf 1318934) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854496202495295672) (lf 1044943972181000214) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 127556637229126) (lf 22541666230281)) (node (lf 12483674284) (lf 1144024269602144328) (lf 12483674284) (lf 12483674284)) (node (lf 57729259987013) (lf 9150666020136072118318) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 17248977012) (lf 2007269) (lf 2007269))) (node (node (lf 9961593105864873598986) (lf 3391803) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16308953269) (lf 8043744265628499492880) (lf 16308953269) (lf 16308953269)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 9076743914961557405704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 972878685320454280) (lf 3408241) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 8043681221830785957916) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 1157552656710696968) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 747675606019391502) (lf 2023543) (lf 2023543))) (node (node (lf 10773132748219717271556) (lf 756691603313459230) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 96718788214909369626001440) (lf 7895990182247599030312) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 10805788698) (lf 14832804045) (lf 14832804045)) (node (lf 140204578660539) (lf 107762474844186) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 92919001391241) (lf 3375385) (lf 135255903092846) (lf 92919001391241)) (node (lf 1417357) (lf 1144030862041055299) (lf 1417357) (lf 1417357)) (node (lf 128107668906181) (lf 7896134305132256542774) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1157560360137310318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3293511) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058213) (lf 8043618169236979400728) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788341934) (lf 6125012663782550487052) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 7379454321087469649950) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 17248124940) (lf 5973385241) (lf 5973385241)) (node (lf 136905775308983) (lf 7748380186566983991310) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1324087979945549858) (lf 1134993975837745182) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 9445588753034933305504) (lf 9297996775047603634216) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 1098968479837356068) (lf 14967070935) (lf 14967070935)) (node (lf 16980549853) (lf 7305793448880598712356) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1597575) (lf 1056893) (lf 107763280150566) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 927837185984978990) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907571875973) (lf 9298275998224501112872) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 945863684692525124) (lf 1827037) (lf 1827037))) (node (node (lf 42333143965709) (lf 3326245) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226767) (lf 1144050653250650179) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989720716) (lf 8043735281518988918842) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835670185) (lf 9076437670186895654920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12147957893) (lf 3359067) (lf 12147957893) (lf 12147957893)) (node (lf 1107989974287311014) (lf 8043492070646436053020) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544200349672429731908) (lf 9372063002007264231514) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696870935) (lf 119859854393379) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 7600896314765679738910) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 17248141326) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 113643749955258445950812216) (lf 891802890870751254) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1351813) (lf 3318163) (lf 9224263857341322543172) (lf 1351813)) (node (lf 128105521160357) (lf 981886979388424227) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 8855337970971087274030) (lf 118210990497927) (lf 118210990497927)) (node (lf 194620672196642) (lf 1157559257941311558) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 25839664226315) (lf 3359023) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703057) (lf 7895963147455695224848) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200838) (lf 9150512912042392404040) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 15369609389) (lf 91268592222216) (lf 15369609389) (lf 15369609389))) (node (node (lf 47832447049751) (lf 3309923) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 7896026204447548293148) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 738678858701897736) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 130851279847436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270361) (lf 1143993478645309456) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8043744273325080887326) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 141301337702422) (lf 8389369947) (lf 8389369947)) (node (lf 69827377979451) (lf 15972810774) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 9740205152083120300036) (lf 3244303) (lf 137452242026566) (lf 9740205152083120300036)) (node (lf 1417261) (lf 1144026463994478659) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 8043618184630142189620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 17249026170) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198713999) (lf 3440961) (lf 113811198713999) (lf 113811198713999)) (node (lf 133053390700724) (lf 5829873772398985314328) (lf 133053390700724) (lf 133053390700724)) (node (lf 7583965201) (lf 9371900864724097204300) (lf 7583965201) (lf 7583965201)) (node (lf 13503584177088541573166) (lf 7231763265011608305676) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 50029859676187) (lf 3506545) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393243) (lf 8043735265026314502172) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068487) (lf 1107974028146950152) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517145063557) (lf 837756396002107422) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564833) (lf 9297942731852075089960) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 747687700647411745) (lf 14832738461) (lf 14832738461)) (node (lf 1144052860663316666) (lf 115459056353306) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 6198790635083801870468) (lf 3490073) (lf 137455463252086) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 1135024762163740707) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769540) (lf 9150548930943806783542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1126035157578367094) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 3490121) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154597) (lf 9371900836136794882072) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157846519874) (lf 9371909876321398472788) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1974385) (lf 7748326142271943819276) (lf 1974385) (lf 1974385))) (node (node (lf 119857371906203) (lf 3539321) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074925) (lf 9150341752166807830558) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157540562351046668) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323415) (lf 9076545759876487626766) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005875314855) (lf 900812289283219496) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 9150485872852442087464) (lf 680003) (lf 680003)) (node (lf 14967038159) (lf 1157533967026012198) (lf 14967038159) (lf 14967038159)) (node (lf 69826975227999) (lf 9076680879959936892964) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 2483101701) (lf 2105597) (lf 130853024677926) (lf 2483101701)) (node (lf 97318121824421) (lf 1116988373153112110) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 7896107278036934131756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826977) (lf 1157559257807093828) (lf 1826977) (lf 1826977))) (node (node (lf 81000834017446539126980612) (lf 3260711) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 1144052856904466556) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 8855419042361449857082) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150634525732254580904) (lf 7305604282303086018568) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295474309) (lf 3318163) (lf 14295474309) (lf 14295474309)) (node (lf 3825655833) (lf 9371657643955939688476) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 9372081032898448162936) (lf 14564368595) (lf 14564368595)) (node (lf 1990867) (lf 8781532961585907662860) (lf 1990867) (lf 1990867))) (node (node (lf 52231030431771) (lf 756683906732064784) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8855274911780210950174) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 1098966829294845966) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 1125990074983677974) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 134153572876356) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 1144016568389681187) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127007486173319) (lf 8043708253324154880046) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990887) (lf 14093533217) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3506479) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 8043618164838932889616) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 8855401035659521736776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131956697825452) (lf 9076680864566774104072) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1253401) (lf 3260777) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 891801246032773128) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664461525) (lf 9002956940865608237068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1319065) (lf 1143997876691820568) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 9371927861033094037534) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 141303619682326) (lf 6241820701) (lf 6241820701)) (node (lf 69827243630683) (lf 6125057707475405668378) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 110510650499207) (lf 3440913) (lf 134154512400466) (lf 110510650499207)) (node (lf 11879686309) (lf 981897974504865827) (lf 11879686309) (lf 11879686309)) (node (lf 119310502125765) (lf 9372026952319524274228) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1157560358258262098) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3547567) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 6198817661073102192664) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 8043744299713359953998) (lf 14027448465) (lf 14027448465)) (node (lf 132507192058031) (lf 882782497342144524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50029859659787) (lf 3309941) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325083) (lf 9150566931048665137180) (lf 12819325083) (lf 12819325083)) (node (lf 1108004270019068102) (lf 1157503178955145228) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1684415537855774774) (lf 7748371179367729233934) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 810742502202318980) (lf 963857187447529502) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 7896026211044618059816) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 1157533966891794468) (lf 6376087631) (lf 6376087631)) (node (lf 68727732084829) (lf 135250265948186) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 7379454317793767399558) (lf 3277083) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142112670088899641358) (lf 1117012562409111619) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8560262142083443769480) (lf 9150666024534118629430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 6124949611188743929864) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849055752) (lf 3490125) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 9372080980121890029592) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 9372081013107238862932) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 7231862344203410636812) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286173) (lf 3244411) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 9371720695450234617886) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1098966829160628236) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363734) (lf 108861181181966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005875298439) (lf 981877083783626787) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 9150512894450206359592) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1044926383820439590) (lf 14966972575) (lf 14966972575)) (node (lf 140204578889967) (lf 8781541981979301953572) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 8781695105466144456742) (lf 4630814725)) (node (lf 97318121824393) (lf 981891933230809140) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 13288874054) (lf 1810593) (lf 1810593))) (node (node (lf 112711552868493) (lf 3424553) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719401) (lf 6862891436130552741904) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879407095822) (lf 9150666026733141884986) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980517093) (lf 6125057697579801018376) (lf 16980517093) (lf 16980517093))) (node (node (lf 116558702772356) (lf 3473761) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 141303619682337) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 108861046964236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550765582) (lf 927820693310300176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 7600959365160463040542) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867162) (lf 90168610816022) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 9445854497302812360920) (lf 13153894422) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 9002956971651933814852) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 1080973869248479299) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486430125394151096454) (lf 9371873826633658515502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908965) (lf 15570575464) (lf 1908965) (lf 1908965))) (node (node (lf 43433863667727) (lf 3359031) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 9371846788543219826704) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 8855419050058031251528) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 130851011411976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84628054252200188107210760) (lf 3244399) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 8855274910680699322396) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907527) (lf 9127862280) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298276040563618382004) (lf 9076870017950147264524) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351717) (lf 878304192388087836) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 7379472340983537303592) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 738678859909857306) (lf 14832853205) (lf 14832853205)) (node (lf 13946306040904549089338) (lf 9076536759274302636058) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 92918464454789) (lf 3211543) (lf 134155988795496) (lf 92918464454789)) (node (lf 11611185293) (lf 1144027563506122787) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614601) (lf 8855337975369133785142) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1157559260223012968) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354318991) (lf 3342661) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1387172460663054372) (lf 6715371531134182948888) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16174948553) (lf 9371909873022863589454) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 1044912086343401484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10404368998033204142090) (lf 3277175) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2056379) (lf 9372062967922403770396) (lf 2056379) (lf 2056379)) (node (lf 8120901719) (lf 891801246301208588) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672231) (lf 9076536752677232869390) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1026919682631049348) (lf 981891931754414110) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105529) (lf 7379535391378320605224) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 945846092506480676) (lf 8523604055) (lf 8523604055)) (node (lf 14020102025499227422780) (lf 8781397866791225835556) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1812062219) (lf 3473693) (lf 1812062219) (lf 1812062219)) (node (lf 11142328850567594819598) (lf 1144034165206794330) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249052440094493409292) (lf 8043681238323460374586) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835915977) (lf 7748263089678137262088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6493974569610265067656) (lf 3162451) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437260579666835849238) (lf 6641539521041959993372) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1089990970954113218) (lf 9371927891819419615318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175145169) (lf 9076536751577721241612) (lf 16175145169) (lf 16175145169))) (node (node (lf 10478164998020239958028) (lf 3441021) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 8043564129339985739806) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 141296773808142) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957162926262) (lf 115458251046926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1035927981128999046) (lf 1116985074618228776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926090784102505085681668) (lf 8855401018067335692328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778321) (lf 1157560355305472038) (lf 778321) (lf 778321)) (node (lf 140204578693311) (lf 127554355527716) (lf 140204578693311) (lf 140204578693311)))))))
set_option maxRecDepth 524288 in
private def p38406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c31386230e121cec31e84070d0247042374065902a206c63c881918f619b45ee866907c60f7c8e28065235f42fc1204065902a206463d881b18f219b45ee866b18c6017403291aea387206c40b83e307be1ad40e591c30481471e4b4897ea38b205440d8c79103231ec3358c630cda2f743348a2b0c4e188c3248479238701748dd4871907a21c28e0c819102e0f8c1ef863d0e7a19948dfc1cb047146f641a88bb05b946ee0328010a37311e41208c63009a2f728dbce171bd2007c20091b58c5e23644b8892698cb319471788151456189c3118011004600c46a68e1708e211246314c65902a28ac6328010a30b090c6144c65a30a35e440a861d07b20f940c48b330c4e0f8c0118031020e2ad4047848f18c946160a48815102e31f468f880b230a2ccc2de8379236705f48d8c8811076260c3f05185902a06046bc91b1235e04248c28ae4a35f20545158010a30b35e440a862707ca0f8c1ef8023005e353408391af156a011c5ee8237051646128d8c039007a46be6cc88150c4e0f941f18d4d020a039455a51ad8e2a0d8416a509f8e16427a8d5c65b0dc946a632e8442907f25c441f51a7a17207a2876c89b21da108a8d2c8150bea18aa8d1c68b0f4d468615c81cb046d2c8e8d0836d06d22c8a8d0cb1f06ee2d0a8cfc8110abe175430643198abe204418c83970e9a0f1c3c8916f119d110e1f98442a31713648c54c19983205fa3bfc615102a1dfa8cec3d10c2a06928cdc643083546661c4824aa2db45b43065197836a0dfc1d183e6a2f30eac0f59178a32b19440ee51938c8a07728c5c40708e145f61f885e9231645f28c8c1ed046d463e30a861707cd463620385c7091d462e2df85c10835233646683c6a2fb134c8be862aa31313e427d87130b45461e324841896f7461c05b80b516f5461e5cf80b31859461611b82410cb208028c1c3f1083146060e58240a24f1dec89387790c761c3c008842f0aa545fe2df811ea2fb115c258517b87e610ac008477f8dce12da3bdc77b0c6e1dfa8bcc30f22ef1c441695175907a24928b7c83712cd3066306887b12fa246a60bc5ab22dd229e4be88a68a63305c60c88110a6145be2ea916ea2cb0e3c8b251738f8a168a8b8c1b50b9e02840c4516f8aba139c306850f22db246c8b5c97d1215248641d89210c1945a630884b091ef248c47b51679312261a439c87310bf25d442f516586ce0c4c8aec3c722ba0b628b1c97d1175458611f803f08ed457e1e3915d917625f4466515b8afa1e928acc3a3074a44d601f9134a2af058c481887592ba21d28aac6430831454e144824ca2a30d54184871505a9453e34787a6a29b0e8c126514b836e44ac31183e6917b25a445e51498e1a18f28a3c7070c79451632c863ca28718fc31e514187060ae41f341a18366068289fc57709b244f62038478a27706cc0db8ad68ffb1ff43735139807e004289bc2f304320772887c3f1221d44d63328200a1bb437442f513385da0b4a898c57b225544be176811ca25b1c5431e457f836e15fc0a3512b836e051a894c1b3074e0682893c6390cc619840208010a24b4374449512384c2092a890c65d0c7944561bc9114a23f196c31e511d912a14de4ae884e8a6314dc298860ca2370bb416851198fee196c3c0511786be093221dc3f30875178640685e10fe9445640785bd078e05fc466911392fa21ea888c3c712962534468510f8a4213f2886c90312ba25da885c8f911e144261f884590875441e12f80a2a20b193c31e51038e2218f247cc98911f1440685c81e4a1ff24a431750fd912e2f964a0886097c716348714bdf903620645f28bdf0cd62f8a654c7b11951433640b8815219943ee48b88e6904b209400450f9806a036a87bd0ab112143d685288749a03206c40c8d00906720cc46f50f3801220b6417882ca1e320cc44d50ef91361094876c83311d143ae41183ed11c61092870c3ef21c143a60c68163018e21cc426c9751099439e47389171131369629e8da4a1cb009c0084c7790362064337867118ed438e1f790e29a0319bc3388d00a1c714e4870c42509de437e47190dd92ea240286dc40521b3236440f881d903a002286bc25f03bd435600f81c8a1a7006c0e450d18a7a36d2867c833111d433638a90cb86be1f32276c3ef09d9432684a88fea17f206c40b90bea11f002484781c8a16f06f485b4907922e241a496c92d0c5d431e1f78721218b18bc276892d925a24164a08904a187090c35a50c1805e077a85fc2610d6942f622c8690a17718bc4948823049a224c13881e8a17318bc4498975125142de13a81e8a16b081c0f350b3805a0042858c6311036206431386230cae11c434d50af805e0042856c92d0c5d42ae4b88886a153206c40b86b2a14f206440b85230e7542964ae8824a147015c08250a18caa399a624c74f1891427e40c8817213b0bbc39e509b9bba081c7205099807a004284bc81b103220546088c090d8a2f3284ac97111b1424e40c88150a9a1dda848c2f10e79423e44389711039423601a8010a11724a4844c97511c5209e413892b925618ba610c819102e308461d871d1879421e2a98776a10b2574495508392ea224a840c81b102a0a34373507f87da388283ec1bd03d141ee40c8817102a1dec3bb82c50c621cf283cc6630ef113a61f784e8a0ef0f8c1ef81eb0471) (ReplayFast.packedGroup 6 0x189c3118479199a19ac0248d46a2c3206440b88151a2e1d3468350d39032205c39e81190e7542461f183df07b20f4401b914aa11719ac6318e131c3311247144e1590362064311862708e21a6440a8ccb15ea30440268c629bd7206c40c8699102a344c5798c0d198e19c40268d46949b190440d8819102e2b9434881191499334e40d88190c4e188c1f183df046e11c432c8690956b14a455a4cd18e3a0dcc16e8793117722ec4be8964999f206c40c8659044e1a4a655c70b212131ee14581fc90bb017c0308698907b20f442e4c79808e351a629c325089d293e845862e949b18dc39e488f8c4e188c1f183df00ba4582419c64f05f2430234dc9270c5d07566398c5305ae1a6c40b881b0d72093c40a8a4d149e20646698cd519a2189c311861d03aa1c6c6678c79215218c4319863f0c9214ac41987850cd632ac23790931c32223c6f548339ae6378c709801b106531e640b881b04c21ae20eacc530d36205c40d86b9102a2934527881919a6334463c81d50d65314e34d881710361ae440a8a4d149e20646698cd519a2314c639871d04c231e66bc881710361ae41278de92152006c31f86491cbe385c335866d080231d641581c498e7206c40b86470d6531a643d897d10d1319641c894a8d37205c40d82670d711a6634d86310d31318e69c8d35088e351a3a2c94d11d91cfe3a286330e7d31361f183df047208fc5eec02521192cce40d881903aa072c34d4ae59036206440b86410e7618dc3484ab58c9a28ae018841a8a7f03dc227c857106e21ac0a04215a12a2382032c815103231ec40b8c7d1456189c3118065042a192431f86471cbe1c6c38e8c69189a046c2278d470a7e318c23787878072004229fc817102a31f410a86490c46191c30e881918f618fc0328e5f0e3631a438e8c4d02322ccc2de8379101618cc31887791cc21e1c3c48d1d02262b94227814110d220d44bd87df10f605f4436883911da21ac41b891d0a56206c63c84cb08a2183429f858b18e613c463a444f902a205c63e881918f6085431f80650c8e397c38d8c690e3a3134324862302262b94325862707c60f7c02191b8842b205440c8c7b1036205c311861d0c2a1acc10a844f0abe15942b4856d18e631a46318ae5080e14ac089873d0e0a1552227c2151036205c3598065102a206463d8c7d1016188c30e8615156a1c6438d871d18d23134295811302320fdc2038ae51666318c0d785bd06f2113c41a887b12f605f43ef81490b3e31d4475c58d1c79113e40a881b18f2132c40c8c7b064a06bc40586230c2a21a44758965027a113c3c885430e8e15546394ab580ca205440c8c7b103631e440b8c7d1016189c1f283e318ca2ccc0d685bd06f225cc3f083c106460c944bd898317ba2b9441a883b128e220437a817f0996133c0408c63156a01b40834c659036205c35986b500ca205440c8c7b18f2202c632879312ca259c4b68835106e20ec4bd894910de385457281af0282010c6148ab51c3b0abc26786f49c2b205c40a8c7d101604340858c69189a16d468dc3730fc13196192831f15ca042c626497386f216f43c987e10c172594139c97d12f5085640a881918f609cc5ee832309ca206c40b86b30d6a019463e880b145231a44b98c651a361e4c38e8c4d042a182c6148ab5008e044c5724c298c4e0f941f18c288c17206c40c8d470a4242c43494215902a206c63c82ad103231ec19180651016010c10a889f114220dc41c894910da1bd430584cb099e05046318ab500d22b9268dc80b102e205463e881918f60194272827317ba0c8c514897318d2206c63c82ad0d6628ac31386230c0a157c2b486f518e6318c4a484f3080e20dc31e889f085a0854021847098cb205440d8c79055a206463d8323102e1acc35a80651016189c1f283e312ce25ac41b88391292228437a8215099e010c55a8c29813e041a514c71b0aca16d43c9851122d625924b9c2731036205c359847b0d6a093c0328815144e206463d8c7d145231a44b985230a42397c709871d003e20ce419840492e7205463481bf103231ec5ee832308f6289c40b8c7d1452206c31186930caa194c32b869b0c6e1114203918b008625cc16b871d0e7a39948668e6d0d3a46da4b9c81518d2289c40c8c7b102e31f45148c4d111e385470c8d1b214e044c08c90cd1c2e2b945998e1d0f0e05042de83790d3a21a43178835124e21ec40f817f110e434a447c3fd003e20ce46f90cf039109ce1398709214d20ae4468823922e2372139c815103231ec8e18c630ad2206c63c84cb0406205c359847b0d6a093c0328a2718fa28ac5148273189a072c38b863d05aa0cec411871b18d214840898ae51056378c70981c3003e223c41984049057205c40a881918f60c940d7881b0d6a019463c880b07be19648d08043028221ac41b89490dea0a8c8c248239cbe196432a86531bfa39ac73290cd1cda079c34e8893112e208c415897312be1efc3ab85830a5a13fa139c815103231ec6318569103631e426588170d661ad40328c7d10160f8c1e8871d06e60c7c72f87930d221964329896512ce37f47328835106e25ec4a487e10dea16f413982af166630a455a80a10532032c63251c3902a28ac8e18681238b1c5c31e51c3902a28ac40d88170d6a1acc8e28065103231ec63e8e5f0e3a470c62651c59032)) (q (ReplayFast.packedGroup 6 0x1bd46778cf1129616bc41c891f233d034e40c88150c4e188c238909d01e2034c66540f19c32318c702844b1c25034e84e8647019a0f8c1ef91af102a188c31384711966148c522909d18e611ec38c880b11062fc47148e131a8e3944191801907fe236440f88ff09d6157c29c89731cc22d2438290d2819b206440b88150c4e188c30a850101a6033438d80f1053a11c41fc86470e7e1cec84e88590e0a1c242988551110638a47098d471cc23944224853919790fe6311862708e2206c40a83e307be353470b8e2f0892331c1fc882f17e2090446ec63f19a520be40d8819040619b434c8e5e87f3205452390ae853b03c4066871b01a60fe440a86270c46008c14e846f182e397c70b8e2f088e291c008477f83961ad214ec63f19560a7218cc83b035e21bc0a0429d8c7e333c23d8e171c5e0a7432a8ae4853b333c6fe81bd07d6347c334881b10321a443498445040608c46f4801f0802236446e881f105e2244470888d03ce079421181c7038a0a741b9831881e3033438d80d30a02206c40c80f1006e1dfc31f8a9115ca1954485869095cb37f46db83df07a20c3c73582fd00c92a4640d8819102e1cec572863712170174349477f8c4e188c237877f1106305c72f477f806e002c1f183df00b208e4357c2ed024503c607880cd0e36034c40d88150c4e188c30a83e507c60f7c1e88471020a1abc0b288591a9a397c6cc8e17089a220c55f823f03e207b43bf81a716f5216640d88170c8e1ad2357c62707c60f94078810501a6188c06683f90a020f7c357912b10b1220e40d8815110619ac8e54883903620548dc8cc690b3188c31384710016206c40c812310b21a645998cd290b3188c3138471102a2bac2988deb21162afc2878bf08a630f8c1ef91808a1f19b463c40f18016033438d80d307f2140440d8819102a189c31183e507c60f7c1ec83d1015a00d401d84712296047c09180f1020e143c8d08deb0d32422c55f8bf10cda351c0238aea8a1f188c31384711036205c40a83e307be059435a823f0c8e192c6f58d4d1bfa37a4845820517e103c61f183d107b20f7c8a586230c4e11c440a8081014202740b28aeb047e37ac8458abf099e03c20b2c81b102e476a078c1b10aca1c6c40d8815064a059407880f300920abc6634165836216d440c880b0c46185442a885710b220d441b8839121625ec435891f0a221f840a0813d09ca0ddc02485530a61033606983f90b6a140440d8819102a344c0b2850f15ea159c441800b023e048c06691d90102028404e8181183a2b2c1548a911032205440586270c2a0f948ce84b1177633ac2f180b51c2b18340798d05123d2a4640c88151522206c40b83df006a00ec70a8c4d2342476e31f86b491070fe444191d98c4e187424751c78c1a316643589691239220e40c881515221c8601480108a1f206440a8a910a1e1c8462c810f11060042682c83910b1220e1f183df07b20f448a5881510322d7c5dd86270c2a00d444184b119d52d7e311861507ca0f7c1e8912b006a069a441c8151032206c6898053006a016c02c8acb1996304434c80b50cde364a287c819102a034c4418a910a022d7c08780110a1e305e3238caa96bf206440b88150c4e188c39f8e171c5e049401184711a9a11246654883903220545488109021a042c62c87210022143e7178e170c4e188c287805b08e1143e40d8819102a332c22484471a9a397c02c869882cb206440a81ad035e2d7c57a810d0216347c3908c5881a70fe42808819102a189c1f283e307e200c4324848b0832476406981af03622bd45658069020d034e40c881523b200c41f885010c92106431183df01a6159c57a912b00b6004206ac9891105034e8ec83f900620fdc1f885b51016059460b80d31a0a1832069c3f907e20fdc01891d902ca140432484190a1e206440a881b0c4e188c30a80d31a1e471c5dd85e319d612bc258801101aa00d4373865308ed471e31183df02ce004408f805b2255034e40c88150c4e18542eb85db19d62eec25880d30021143e2da8819102a202c30e861523b6343c2cf85a309ca1ea428787df238e24328edc819102a18541f283d10bb6068c5dd4d05819a004260bc5b51032205440586230c3a185448d8835121625ec28787df09ca1ea42ce8d0f09ce154c6824165903220542da880b0c4618541ec837906da0ddc5af8ca7183a45c40b481650022343c5dd85db019a183460b891b1a0a20d4485850f09ca154a066c8151032206c68986270c2a13042678ceb1596033425851d98c921c6c6558e4687f314041fc91d187e2474a1fcc3f918e6075485486350c9618fc8e8871b1c8d4746313862308de206440a83e307be47446658e051c2619bc2258c111a6a08e48ebc02323ab00dc00843f998e60754280881b1032205431386231512344c38d91d31c2e0fe4663846f0c7e42a28e9c6491455466e018919aa3a3206440a86270c460fdc1fc846f1995473e0a08c6902fd256e4ba895a905320a400451cd8046004255ac3f115693866631844d1c314276311862708e2206c40c88170c821a643488cd30c6e4272655c819102e32aa8e5c6711819472632781dca38711345f851b98cda2fc2086c819102e0434085873e95d7189c31184791036206440a8af315ea422c57551b78096351a8c2c817102a206468b881b1a2a) (q (ReplayFast.packedGroup 6 0xde42de87dd0c161e3a08dc817102a206c68a83790b7a06b440c8d1310162bbc41a887b12f6046c3f087df0e3633cc0be81490f52028440d88150c4e187430a848f0b4614844758d0a82370754577883512f621ec40b8815103634541bc85bd035a028454488191a26202c31383e507c60ffc3f08c570e3633cc08d83f9011e2b24081908d020d2d4632590be8833194420c4b33835a05fa577c815103606b440c8d1310d22bbc579856d064a04f2577c81510362bbc62b811305e236da57acd030e9a0192577c817102a206c68a88191a261c7460b8db695d7206440a8663061a1c443bc48a1929a2282572c02904be076a565c1af239d2b1640c88170a3e1c2439d4abf878e04fc4678a4d92d221aa523c8cf078d028601480a1102a206c4174a298c861a424b3c81b102a1974373490b8042004246cc81b103220541f183df0ca61a4432291910dcd0a7640d881507c60f440f686e505310666005881b102a206430a83e507c60f7c1e8803d007e069c11f82371772195c322890b0d22340c8bd812b19d202d46bf40cd8016206c40a861507ca0f448bd803d19d234a40d380b51771028640a88191036344c14e8af3064a15b404088171a2a2a241ef83d901420efc1bc837306ee2d7462b8c1b030204648b8809b03aa2b24264853f008601240238cc7181a223c8d081cb23361a1c01f8cd28143205440c881b1a260a7457983250ada020440b8d1510160f9406686030b7a16d42dc8b5d19e607540c081190142027462b8c1b15921c7415388bf233a2ee40cc87930cd214fc0248047198e223c606453f835e14fa41dc86b12d2215a0ccc1af12ce25b441b883b10ae233c43780f3078e066409e48bf902e205440d8d151032344c08c8c570e3a2bcc311803d006a00ec8c58a47198e29340248d4c819b205440c881b1a260a7457983250ada202c066803d006a00ec523866914521e443c987470e3222fc46c4a29902a206440d8d13053a2bcc192856d035e020440b8d151016188c30a83e507a225944b68835107621ec43783f9027a2d740c081a3177204ac681855309ca28a46688a9199e6046462b4a478c4e188c1f183df047e11dc6f548bf90362054311861507be0f442ac830f1a0604b403240cd902a206c14e8af30c4618541f283d1034e2ee46d5812b1a06242c2ac8747102a206440d8d13053a2bcc192856d035e020440b8d15101603240668043117e33ca522c647214d22fe0a0816510d21c7445f490b9036205431383e507c610d401c842f19d204146638ac9009202d469448d9902a206440d8d13053a2bcc192856d035e020440b8d151b6e04f438d871d10d233cc45fcc57106a046443d83f916b920be54480108227205c40a881b1a2a2064689871b0e3a33cc0898c568abf262445f429d87c60f7c1ec83d122960084040881b102a205c68a8a891032344c008805900b62d7c0298035181a1a644418bb915920c8c68e8db31b260aac0cc818d222a372c0c08b5c82cb0c943c780d3828225b4065c92310dd032640d88190c4e188c14e8471019218fc34c816504c2334a064c6230c4e0a7423880d3019a206c40c881507ca0f8c0788a47198e332c659855f1a3a397c38e8c510232044c08d8b4915d60c944178bf1055a143c55f8107020a020488a80110192032c5d1839d186520be14e80f10c46189c23888151032332c069855f1cbe1c74628881b102e0f8c1ef82410a621dfe32586b48abf0a740698623102a189c23880f11032332c523881b102e0f8c1ef8883048208fc017864b0abe1acc35a8c290a6209bc55f8c510e3a35e4072881f1b31157e3258819102a332c441881b102e1dfc6a6429d9036206440a86270c460f941f183df07e200c4324829d08ee105c24581070abe344c6658acb1072304411f88d9121620bc69c490b903220540248af52122004246cc3df07c6206440a881b1a26189c311847719960f940838acb1072304411f8d471ae6039440f8d92907319bc8db455f81a60a74313862308ee192401883f108320f8c1f284170916041c1ef855f0482390441c881b102e2054723877f8e3a1dfc6284839903620543358ac9105e206c40a8e2f1a721c740248c5702262bca417c44b1a81157e313862308ee220c720429d8c92206c40c83e307be0a7434886990cb242fc11b429d8c92033440c88150c460a742af8cf4903f00ec008429d8cd2033440d88151016189c31183e507c60f7c14e881f03aa122c8c5810719e633bc56284cf055e1bd44a4883712ce20e446c8325105d236640586230c2a1e443a385589073205431183df0ada20be8958aee903f192423d90a887f30de40bf429d819a0fe433486490c460a742afd18b21510a7629683f11036205c40a880b0c4e187430a83e507c633cc8e9848b020e2b140d884cf055e1bd44a3894b106a20e443d891f053a33c427d859d0b3e1f340a4816916a216f41bc817c87f319a4324881b102e205440586230d661ad48c58c2919e62b140d884cf055e1bd44a58839123e157c677871507f1157e31186150e2e1c442a843ff8e3a346a1fcc8150c3a185414e8cf10e2e167214ec5af233d034e066881b1032205c40a880b0c4e188c30e861507ca0f8c639864701a60fc40188529091610646798cf50e76041c23b87050e0e1c2456286690aa216740d884cf055e) (ReplayFast.packedGroup 6 0xf9431383e30c0a180c26784c7159a3354081806b00d2027c04e808118262bdc60f8b6106460dd4565429d8142205c40a82ad055e304c0358acc81a7008c02bc817102a014c54b801080a7205c40a88191a2e028440583e50c4e188c30a83d1053a3334265866b0ad210ac0218039034e2ef402b8d931c5236cc0698af700a601645668c13055e02d41918ced096e1af4379894b129a25ac41b879081a706ac40b88151032345c2b480a10cd6202c3118615064a04ac68385590e8e034c3c84057902e205430a83d107ca10ac0d38bbd035600dc01c80430142206468b829d199a19ac265881b1016189c1f180570d322b3402c82af15ee220437986bd096e0a644174881902e205440c8d17064a15a4050866b0996202c31186151296253c4a6892312d621b44778791027e114441bc7470a8620da215c0a1102e205440c8d17053a333433583e50c4e188c30a83e307be0f440828acd110200fc0a381a715ee2ef40248d291a8e02cc2158299189522060508817102a206468b829d199a19ac7208815102e189c1f183e5020a2b3414e881b103218541e88699085612dc41781ed053120be40b881519da028462586c7105d10ae40d881911b21a6214ec6270c2a0a7421584b0905f205c40a8ced1036312c37580b71b290a7640b881519da25ec4178881159a206c1f286230c2a0f7c1e88147034e2bdc5de80b51a52365402386eb1826223c340829c92f720bc05084c1102a205c4408acd055e06c440c8d1710160f9430a83d1008601740d38c13177a19b405a86f301ea22fe4a7885b9246216a440c3e50c4e0f8c851482f8016205c40a80a11032188c30a83e307a21af43638c4b053242440f98037007e2bdc63e9127105d015e40d881907ca189c1f1810500ae015434c487b855e133c079483987ca189c1f18107006a040a41bc5591a0d20d640c88150caa1dda417c559033111fe2d6847e8a1f2b342878c128f9314ec683473f98fa1c6e3bd81988d5f1a0431e460b8142205c40a86270c460f8c1ef824108ee304c41c8ccc87f316f48d883f88a830fcc013845b082d066640b881522c20664683453192462202288c7050c79075632b8478833304b46dc417d9036205c31886b482cb191c31e40cd819a2d6c5a28159162d03360668b9d029e3272093c817102a1f3a08dc66d0646044e88886f4821b116c03941098142206440a8ca70cda2fa2066c153029a2eda064c65d0dc9028640d8815151203240118787102a206c06480231512004440a88191036344c0898b5d024e02840868af3035e0324021880b0ada05943a386230c2a0f7c1e88037061e156457a40a18192049c05083e5102a206c313861507c60f4406680350072040c6cc81a715922ee405a84b119d1033640a881b0192008c41740c9824e028406481091af1032640a881b02262d7408d810d15120324008881510362bcc31383e307ca02840838ac9033230346f580470199032640d8815102e032468a411b9032205c08a81170e7d042608488151036189c1f183e50142041c56481270c3a35340728d99023600c4247411b902a206c31383e307ca02840838ac9024e35340898b5d02362bcc0238c0d02122a241ef8011007622fc35782368237188c1ef912a8213205440d862707c60f9405081071592049c31183df18e635340848c0d008e44ac57941098142205440d8c73024e35e440b8d150236331c08480c8824f205440d811316ba205c68a88191a261c6c38e8a908213205440d862707c60f9405081071592044c5ae8a891a9a01240728af31b32042484c411b902a206c31383e307ca02840838ac902fa31cc40b8d15151220646898623024e315c38e8d4d1af203946cc80c9007a0044018811b08f105f640d88170d71044e0508817102a206c68a88191a26189c1f283e307be0f641e88511020e452c5648af3022607540478d270092011c6638c0d18e635e438e8c570d72049e298811b8d0e42a2089c8151032206c68983e307a20f641ef851122962bcc192856d0c4e0f9405081071592205c68a83790b7a046c38d8cf302264634663804902f9046e08d8627014218742478031102a206440d8d1307c60f441ec83df0a22452c57983250ada0f940838ac902ee205c68a880b1a9a25cc6bc8049008e19a40468cc7181a306c8c68531024d046e31380a10c3a123c32488151032206c68983e307a20f641ef811b0a22452c57983250ada0f940838ac9102e34541bc85bd035a202c31186150e322b143f0897b106a246c4b2878f0e8e1554681853d0a8235bc6a180ed0c19144640b8815103634541bc85bd1032344c021851119e6044c3058af30ada2bba0bec1ad02f9182e0898817102a206c43d41139036205430e861507ca0f440a481a3177205340a78ca31a16168c2cf87c90c162bcc0898a451c8d144640b8815103634541bc85bd1032344c405861d0c2a0f941e8871b0aca2d7c0a481a31772053c68585a30b3e1ea427287dd12fe20dc2884b5f902a206440d8d13102e345438d83790b7a06b440591b295df06b4192817d828231a40be48eb8062004243dcd1506f216f40d6880b022646ca288c90d0a21182e40a881b07a2185408d83e503462ee440b8d151032344c40586230c3a15b4192812b0252340c03284f10aaa16843a387a90c161c741628c568c17)))) (q (q (ReplayFast.packedGroup 6 0x2f6e31b82d497b3068c070485d90ba041a5eac3ed084a2ef600488e312ea20823d9c7b30f72014a496c92d09dd2eee40d8819177631dc62f866d18c12eee40d881917b22f6c3358bd4977342e40f34b7b9c96388440a86230c2a36ac2ac854318892d865fa8bf70cd62faa5afc819102a220c60846d38fda1b4a46cc819102a23625aec81b103230ec61c866b18592d6e40b8c031a0232ea5a2ccdf0d8a336246cc8d9168a1d2c3a48c24968b205440c88d900ca1d34622493d92ea24f258bc66b18012bde67e87af19fd2bd6498862e95e7390431c909b04122f746a04aef804a0042566c11502d92b266888c0b0ce23312562c6390c4e188c2378477152f00d48724a958f761ed40294a918c6e0f7c1e88a89861e0b52522c815143618ba514c6cb0d8e02824bdc1bd2201213e05a80b716fd01e60c680c700124294427407780f2002c03b48ed835a0c840a0473780920a9c046853e8e571cac39b863c91bb17ac40448d9984e3124621488f8d9e19b43a948818286048a0a3c059028d11d627182c3020911ce239862108e921be26884b090d713642e0862a8de7204c379483789c2040a41ac7390b921fa2417c81706661cc43d147c98e2213fa3c4c3790fbd1cfe32484168e37192420d460b87b60f2c332865d0531181635891d28ad300bc8c9417f8362023c2dd817e8acb06b41ba808d02fd057600490f502b9143e38483f50a4613f2034c3250ada183462c813c80a7014c0348035102e20545224069902a205c31383e307ca143c0838acd0362206468b862307be051c57b83250ada15944b4886b00d23334024814080d3205440b83e507be188c0a38af70aca25a4435862707c6143c0838acd1032345c2b68325036201a46098047028101a640a88170c4e0f8c1f2850f020e2b3403483df0c46051c57b91850d0e189c30e848f2151159640a88170c4e0f8c1f2850f020e2b3403491850cd2028440589491c39143e40b8815152e00a4008802900d2014c40b881510362064313862307c60f7c01e803b08e233340788699046e1914265c25f098f0bb40ef444f8e1a1f32034c031102e205454b806900210a7687681e680d30f941ef80530c4600d40a3803b00d20444321881b103218541f183d1053a0c3c32a87110d2620d411b855305da1484091429d902a205c1f283df00a6188c01a814715ee01a4088881918fa1c6c40c88150c4618542a985590e2e19543bc406980a602b440b88151032345c05086270c4601a42278cf70aca131c335866d199a304c23b806b00da010c14e8acd15ee06c42678c5301e9131e0348817102a2a5c018801100a6205c40a83e50c4e188c1f183df006a00ec6a38477047e051c6668c13009a2bda227c069089e38a440b88150c4618542908e511b66154c3e4444f80d2014c0568817102a206468b80a10c4e188c335866d199a304c23b840700d6010c14e806d19aa2b3457b84c7033306c4192856d089e03d2034c053007a01a208bc28b049901a640b8815152e23aa029c817102a206468b80a107c60f7c3028b5100d2014c0888d930cd619b46668c1308b60902088c81b1032195c02bc4591451014e0348605182e205c40a88191a2e0f9431383e30332043c46c8057159a0414021846300a5043e330860a80af043c02b850116a201a46c38d8b003e205c40a8a93152a008c0148111022e34a46ab8af716c20124023808d18ea100a087cc1700d236645a881990c0a205c40a88191a2e2a5c1f2861507c60f7c1e88cf70e3e316c38b84fb034e35fc5de80570046043c6948af70092011c0948ccd182631f4213823703d620ba0ccc0691b16305c6cc8817102a188c30e88371b21034e295812280d318141f2862307be034c0348463028e205440b862707c60f9430280d300d2118c0828acd08b22d44311861507be0f4457b84cb1102011c609823715d6069c2aa8bbd033202cc63e81eb1895132e40b881515ee205440b862707c60f9430280d300d2118c0828acd0c2a0f7c1e881a7177a02cc05a8c4b19da109c683888f025606646968c7d008e0c3c0f58c12813f00a4091406981a62d443028817102a206468b80a107ca18541f183df07a201a43368c13048201ac0368acd15ee069c5de80b3016a312c6769077084e1cfa034c0d3102e20541f2862307be027c57b8069028d027e40b88151032345c2b6809e80d3034c3028817102a0f9430a83d1004601a456681a7177a02d48bd8cec813f143c021809f0995143e5a88817102a206468b80a107ca189c1f183df020a090428744cb902e205440c8d17064a3474050880b1a8e050414e886f1246253c37a40d391ba028440b88151032345c666866b00a62a246a340539032206c30286570d22190c0298817102a2a5c22080a1199a132c68b8569083a19ac22888ed129a21b460b83e50c4618541ef83d1034e2ef40d5897b0a9a034c6a681471aa22bdc3c481409513014c522ca97239925ee0298817102a2a5c8e6888091bb205c40a8ccd07ca189c31183e307be010c0828acd0092051c57b48d99b32364c3c28d9a911f1c3c41a48819a6a305c6a68817102a188c30e8d43106f14ac2858cf68c171c3c849460580ae205440b862707c60f940698105159a00c401786230c4e11c440d88190c16237434c442b80c2004204fc043102e205440c8d170142) (ReplayFast.packedGroup 6 0x188c2a9805310ba196c30a8627015a12dc30e897707a20f8c14c824d06ba16844c38637103220543bd907b162e0b1457b8c371842224c7364af795ee38b413a8dee95ef2fc413a8af6930f261c7224b178c2a189c05684b71c8a261c5a24af397d22fac5e6866b1785217642e8e4a958b0d7416a48e3902e205430e861519be337460687af0b420d74645411b9032238c08d4987892e38824bbc637102e2054865485d8c62206c40b86b507be0f4442e8243061e2f6a494c5391cb521761ef83d1061e2172493ce2d0a72394a471c81916be340458b485d8c2a187488b824d06ba1684311855100a6236447186bd04ea37bc42e8e0091c7221c3298e44910f185402980ad10362054313866709621baa210c3ed08411ece011824082372d7c65c866d17d9026e2ac84fe80a7363c02986650c2a197c313828b049a0d742578bd880a7433404d861d0c2a014c08d85a282fb008c23c411b8cc205f2029c09b0cc2195c31c863707be0f440be805309fe10b421c8011061e0b5416888e30f6638047318e71023636f23d9c09b0c7218dc27f842d110e19841ef83d1061e10cc32b863100ca366c3d98c0080cb1fb403288831bf20bf46d948e387c60f7c0e78238910f026c33083df07a20c3c32b865d0c7236546fd8e671cba36d4626811b85fa2eea029ce4f013619840be8e4b110e1fb404d86570c72224c6c78c4d00a620e472840538fda1a7432b8639102a00f462680111072301c6fc811b00a60b1412581d31bc608140118d4680a7205453d80530c6e18c440c88170e7a31548638e5e823720543f68a7d0d3a18dc16a80650676046c5fa48939c7a16346e44887813619747224839903220540508d0f0cda301a405ce531cce37ec311861507be0f44187855512ee36d208dc819102a1fb43a68d0e81e3206c40b80a11a121ebc64b409ba19a18e440b86270c2a363c08d865b0caa026c1ae8c4d158a03c47168e35101638a2078ce4f1b1e046c04d835d17b61dd432a80f11c820d7432a8ac50c72313432d88170c4e1854405c88318262ffc3d786c3095e2fe43378cb08137026c72747c98b461f2204dcd8f0c3a18542d1809a8feb00cc0ed47b39036205c861427d91c225c444381c316a23792078cd8f023619545628639189a196c72e88831bf606f41f686311036206440b88150ef60bec07885df04fa09c40f4889b119224c48618c130f6618ba13ec81510321dec32d86551cba1d1c31b8817049a0b1483d8e6504fa2fa45f58bcf17821c745e6427d9106206c40c880b073e1fd44c3898b131225344bc88b504fa0a8c14f8ac917a630243eb83fe81e3220c0de83ed16b61eac317892912ea238c44984231a02079a04dc927023618e43e4877517b618c440d88172186189c08d865b0c2a12bc1e883e50c72068c32a8ac5189a092407080df01e220e404d8e4516922f245798df2924f046c32a865b0c62206c40b8ba31c5a38d46f78e291c4a1a740de83ef0c5e1ad45a88267124e093c6eb8d6112e2305a5d1c6150c3a168408d86550c7231345d18e011cb62f8c29d8dbc97c7196c73486551cc62b1431186150aa6220c40c88150ef62d7c17d86c50d862fda5d1c6230c2a154c32a8ac50c7231345f14b49903620545a48cbf0d8a330a5a4c8151822220c5a48ba3029e372a608c81b102e1b143d68cc497ef0fb4877907c97c72f8c5fb8e4116b6220c68087ad17f9303640b881519ba337c3d68cd681e318e4318824901c2037c00580351852105c0784bf7902e205465e8cb50f5a32ea413c817102a209c54a8c950f5a324a5f1ce3d0a7636aa57bce530a7636d2548c95d127d25de17e853d18d505f61ae8a90823705f4606824d06760d744bb811b1c5a38d47188def1c4a371434e87ed037a0fbc2c687be82373034126835d12ee046c124485d902a30446fd411b8cce188c30a85510c6e0f9431383df07a212bc725885d006a0c3c0d18bf705a2236406f91a11072026c08d8af71bf628a45a24af783c60bf45f98a291b69217631c881b10320f9431383e300222bdc42e80dc92ef206c40a86530dd62b14248907f1c42185430e85a11c9e18e46268bf712ee37fc6fa8be31b853036606817d9522090c0be4c1fa106236a606c6390c6e303427f824d06ba187430a85a295ef18e400883e307be42cc010802b046e42c24bbc1bd084a238c4ba89291c82220c4bb87b70c5d25de7208883037a18bc40b87ab15e63012413c817102a2bdc64847bf8f7e209c4bb4c1d96a208e25f4c81b10322fa260dc3ed037a469a416c009105a226260bc887040e006c0e24c138c7220646268ac517be2ffc337866d190530466fa8dc30fda14e42c68cfe981b18543118558981718bc004882d125d046e032881b1032205c4058c7118ce30946378c6d170e2cbc5eb84c1073e0a8c0d583790235300e5fb8c0b1c612fde6018bf6968b206c40a8b451869302e6d28e24980714e42a18dae96bf206c5af4bd980762f62600c03d17b30f9430a83d117b12ffe441881b10322b243d78bdf193e19c46404ac99036206440b8ac897ef395c29d8db896bf2ffc6808cb69107206440a80a111062d7c3378cca97eb1efc88684ee97e3368c29d8df4978f206c40c8bc697d719b43378c309793205c40a8bd1179e1eb45e44be9988e2f2c3388c2e978f310c5e3866d1881)) (q (ReplayFast.packedGroup 6 0x221e17d82d0901721440f081150c6618d430e87a90c2a168c311855909fe185431185590c3a1ea42d18627095e206c40a88931806202c6068cff0d8633e2227c363102e20542274115822a014c40c88150c46185438887770aa621be1fa863c822b045402983f5238921864288e44883f0f7c1e88860822b07843138623022a0fc4237863b10a20f7c1e890cd10c2187430a859d102a107c7168e311c6a1fb44498a7e883f187430a859d0c4e12bc31185511c9e224c51e8a59083e29aa08ac8870c3a185486681e110de093442883d107c60a642ce83df07a205d40b980d100220c3c08a82cc910f21bc86686150c3a168431185511c9e300c413486f9036205c35a90cd06ba014c31e82cb0e16090c30a861d0b42188c2a888511032189c2578e4f1126392c46c8b491c8228a44938e650f0a33ea428c0531036205431386150dca1b9c14984b081a7014c40c88150c46185406947b3823205ca219c053228509f648b885083e3150c21241d187c60f7c0e88238839f189c311840d08dd034e388908680cb0634219405380ca18e431b83e307be014c32c81f103de004416881cf0f65014e032863907c60f7c0298657047208fc04dc03915dd014e4438053130e026c02980ad110e0f441f182990492185431384b700ca080c40d8815141e30fc61c8a0d01a621bc32a827d1bfe1afc880486f80a602b444383d107c60a6403286390c620f7c11c823f213e072c0e68c210022397c02e8b5c81a7026c02980ad110e0f441f1829910dd026e0298887130e0f9402980ad110e0f441f18299049a0d748ce82490c2a189c25b80650c72206c40c83df0136226c32a8239047e097c0e681030022034c02e89291bf209d472e4929925202cc55c866b158124a65d4866b173d226e6ff82751ccd034e5d580b31585026e02980ad110e0f441f182990c2a25dc30e824d06ba1d1c2d180d30c7218dc31186150135221e032863707c60f7c1e886530cbe196c11c830f223521be30a862700a602b425b83df07a21d1c187889a80cb019432c8e4100ca199430a862700a602b432f84b7110e21bc0324887930e199a437c6650cb218e4313862308de11dc0f4c03721c9019602980ad07a20f8c03282990cb618dc1ef81e910c30d7454441e9a19a014c05683d107c601940f482988f931e143aa466790362c5c33386710cda32b2333c81b1032339c3378cae83d3034c32e865b0c7218dc311861d0c2a02862ac888680cb019405086611c9502860f4806500a602b43138615014212dc4c3811b1c82195472541e99be60194029827503d209f632990a083d3034c126835d219a18e430e861503d209f433387750f9109f61ef83d10cb60c3a0f4c3e500a602b4126835d233a09d4124824f0c6e206c40c881505a20b5c05086671b9a39743bd852d1b6a06340f48bbb03c62dbc5b6866b16cd07a602982751c5a0fb40de8445084623944a0886104fa078c09a40a1903620543758053015a18c430a81e880cb02844378929219a0192494c74707be0f4418740658cae197446c842d15e639740328e629137308c40c8815187e1d2c61d486f81421d1c1ef83d1061e1d1c31186150ab22362050c24d06ba028432b86150e8e188c2ac889a814321bc32e874700a625dc4948dfb1bf2380405087ed0852220a494c86f0e8e0f7c1e8830f00a6197413a8e5d125219742168bbb05fa36d2494c24d06ba226e06989770c7218dc30e8615110f168c27f486f8e8e221a42ec94112bd10de0dd90d483d321bc854411b903620645e28c3b0cda30e2069c11b0a5a014c056885d0cca0f441f1865d0532195c31c86370c62188c30e83df049207a421b8239047e47040e581cd007210f4036845b01a5028640c8815145209d46fc8dff1c021fb40508ceb0cda2fea21bc92900a602b442e866507a20f8c32e8299049a198432b861d0c2a25dc1ae85a11c82393c72587ed112620e20f4c053015a217433283d107c6197414c82490cae18e41ef8429086e07a411c81cd002107a602980ad10ba19941e883e30cba0a6408d852d0cc2195c4948b45037a09d45798e6111b20bec0f489771136398c464869d0fda24c45224b459bf237fc44187ed222e3802494c85d0cba046c3308e6721a2394a08dc053015a217433283d107c6197414c86570c720f7c124811b047208fc0e687868237217433086230c2a155408d8053015a217433283d107c6197414c881b102a24a45148c410d863112494c11b00a602b442e866507a20f8c32e82990cae39745e380bf10ba19747298053015a19941e883e3053209341f2861d0c2a25dc1ae8e690b4246746e684338b1a2eba08dc85d0cca0f8c32b83df183a014c056885d0cca0f441f1865d0532198432b86230c2a046c2aa881b10322fcc66c8cdb168a19b472e411b80a602b433283d107c6197414c86610cae20542148433023637e472e8e6104ea31143f689771cc5238e05b80bf1551217642e863711c609340fa82d491c725dc30a885d0cc6189c02980ad0cbe12dc318881b102e18741ae85a1130e2d2486186230c2a154440b881511c630fc61e8c370f5a24a25a4c6150c3a168431185511036206440a827111c624a44498ce319c233943a486c51ccd238e5a288e31cd12bce40c8af2962f206c40c8b60925338d44948e7095ef099c125485d8c2a) (q (ReplayFast.packedGroup 6 0x19e2394c50b0e511c963c28724987f217444b4c378cb230da61ec2fb03cd30ee2248e9c97c714f45f14c398a72108a61bc21d03f930d6197823e98670bbc1684c3185860372617c4eb185b11142968440985300fc01e8f4e984f18c421f4c258cae10fa611c52109f52f362358bcc9843128c5ec48dd8fa21f341d788dc983b16ac2024c19865a1e8a60bc4a308ba10fa609c20903cd30463218459082d303628e84fc98130cdc3d14c07846a1e8a3a2c4530e8a246a601c02d082d30068558a7e97f7147c27d4bf9a1b210025fad0fb08452fce018894a97e31c1c320863c97d71e8c3494be9807e2eaa5f1c2fd02692f7e013845b23052f6e19288d497b3115421f4bd38cae116421f4a7f840a29fa5e7c501120a13aa5e6c02712952eae32b8baa9793005c8794bc785fa41f25e1c885078d2f0638a8b9e977700c420b4bab88b21102527ca4f08452ea634a8691066e2e8e2b987a2973f0fc4321863c96f7008c03a4b6f888a14048c14b6d840a25ea5b0c44708452d7e225842296bb113474b4b5b8436075a5a4c2d70f0a1c9a4bac9750c5d2d16211893fa1be13aa1adc2f9127e048c3a085810f490d3e1a7835a92e719444b94b1789ba04121adc35b07cd0bde17b81de95df1f0431e4aeb875a069a561c2d70e812b062248422957314e429e8f8e9513082c53fc01703891f9638387e50fa129ae13886ef0dd1296600d81c49313256c3aa497d8a1613aa1b0c71506c20b4a4bac90709d525ce01981de92e313ac864840492d31c1c882495d88b600e403849558fd61d424a9c6f118ca246a0d6c1ad18311cde2668736929b0fc48c34069835e01a21fcc1ad07f125064078972926b0ca48bc493387ea4622491c1ad222923b62b388ec828f0cd40a3488180462202302c3f10c090436013810c8f13203c3c443ff90220ffa48bc819234523f6197914091af20648a743fd87d60ff2202c3eb08091e4e40887928f2320443c847f1901a1fc23f9c80d0fe5100e1f5840288030fac200478f90221e3a3edc80f0fb507160dd81c488470fb421141c9837607220e3c1bb038d070e0dd81c281ef06c407b40f3836203ca37ac8130de905060d78140827b06bc09e413b835e04ea09fc1af027d1f7640787dc8fc3203c3f047d9901e1f623efc80f0fbd1bc640986f0915b235c45648ef924623f2464c92311dd2216491888480132324004486591922192423c8c9108d21e648b887890c7245c4314845922e211247dc94d11f523d64a688f4916b253445a48a9929a22a2486c9691219230e4b488c291e725f447948c792fa231a487c989121d24be4a0895490ef250443b484b92ba212a492c975126921064ba8840923f25c44a9491d92e224ca317c92f0c5d1836492860c9237247c3064919923a1832469c91b0c19234648c860c878f234c1e3483191a20f1a004c831001120864108008948b206c02988150dc913ae1f784ea89df0fbc2774a3d87e242ca0cec1ab033903d60d880f483cf06f40f341e5837a0792212c3ed0849067e0d5819e91bb205446e4835902e20d2515c81922b520de0dc8836883300cc20c473f87e21cfa38dc3f10e3521ee0d8887a9453204c70e4a0f87e228aa4c3c577231525de19791a092cf13648c6495f8056441a4a5c3f122a924fe0179136820f06e408341018372040207fc1b901fd04160dc8104882f0fc420b41038372040a0c4c1b50311069e0d981a6834706cc0d1470390361c0a20ac3f10829106e1f8841a89f70fd427d44f987ea13e2209c3f1082511061f98440887b0fcc21e443f87e610fa27ec3f509f913fe1fa84fe8f4f20643d34809902a20223d2c8190f491e8e40c87a28f4320643d0479f90321e7a0d2c1b30349201e40a8806900b20544024803902a200a400c81510011fa640b87e888eb06e423a493192ce0282494c65f2101233e1e388cf113f25a444f48d5878e18348ba88d4924f06040b948cb91960f1a473c3c711ae235246cc65d095600f422148af837a42d225cc62f210a24fa259c4b90c2612ca03cc07f00f1226e1fa91428da71c4c8a140d38d3a1b4a050c0d30e2e0fd4050443387da10ca449c7090c7921864c488ae90a300d48e64551a1122222069d0cd01a510ce0de829c81a7034c2a840a188660282413c4cf0c1a247c4a6894b1c391efe31f86908aa321843df8e4e822b0a2c01d80e081430284575811487cb0d741264115822a37ca08cc49721c5028620f81150aa2189c4288615095e37cc1fa87a907ca188c30e83d10e2e0284169855909fe13ec2d18827034e04640b6482780a60f9431383e3051600ec06e824503fa004404c805f020d028638b83f50c46187430a835d0141154643086230c2a15443d481150c3a16746f98c030c4e214430a84af181a261c5148d8f1c960a2c3f68b7a90170a2c01d82008f7f188c30a85511806187430a87a90b3a2054413835d1c96224c3f68cfe822b045420fd0cd1c9d073e34e87ed0f7d045671081150c66206440a8053083e1de417d88510cce41fc0de81cf06ba42ea0e8c66f17bd073e31181150c66206440a8053083e1ddc30a87790aa614b417d88510cce41fc31384af0f5218d40de861d0b4613f40e781d11c8a28a48d3441f822a18cc0f0841f1015199e34e8e4483a318cc0f081bd084a239c48b88991c82199c10181d103ce) (ReplayFast.packedGroup 6 0xdf416948d7866e235a664c8a704a9331e2f883af0ee62012357c2c3020d107e1048679083e079a343c6870d5d33160c28cc380520472634cc69027933062c087a6997f19140ec4cbd8e1a447a65bc28d15e5300e2458c02995f09241d2824a994b1bdc3298ca107661b92650c6530dee1ba264ac5c10b8e13f2643c0ab014a321615d8104990718640c3851d024a047c198912a988f1bdc35b405380a6311a1a7c053069d21ae029886a9847014c8be48fd80a623f2607c053232d18ae029862a87cf014c1f34c058e060adc5ffc25b04912f9e029824903fa080412d832907cd24a64948bb49687053c5a14bd780f643ca4abc90712ad20ae00f84031056071a5dcc21b03fd2e76127824896eb142c4b84ad3961a04a45694b7196962e940a68c8896c7166c0b74b5195f62dd40a98b7095bf13c42cf4ac9840619e254ac1bd1771291610481e4948300bc0ee429d837a150c17e829c93fb2d8c5eb812b15bd24b641184029253326c0a68b5891071c2c31e40c780fe031a439d0ab038d216600f8400897312e406948398a16100a3b6c03f03fd02863b680a0903727f464a4819880620ac656481784e2092240ac029030204923dfd07d031609c40704751831a01fc0b188730269189e0de90b9216d188e1ae81748c3b14f44964615806a312221bd0ab086d113e03f90e8880b2e4c5c2812d15b10f8e3d68b9c87bf148c27d43d1809214fa0e8c7171845046e01f844082231d1c3f8410f804a043a078c3f30c7902863f6875080a7206c40b86270c3a046c078844500a639048668e4f01421acc35a82670486123c1e8888302222ffc3d781d08143028407880531c821924706844d0cce35021ecc0292271043601c810c82fb007c2024127840e0792088c4451032205c564866f0cd6303a087c21b03b5014e078844500a6206c40c87be81e3043c07881110141043e40d88170c4e1874078863f0d6a327435940f19c82046c029881b1032205c40a86270c3a19a40be8b51089e049c0878af707b2123c35986330ef241dc07843d9821e05f422781270cd20f44078c0f11c9d0f465a880a10236014c313861507c60f7c11c824112520a2c0f6845b1071043e0be80a1021e046c029881b1032205c40a86270c46187412186b910b21ad431986490ef2123c29582c501420fcc1f183df07b20f440148123002200e48a5444f8142043c30e86150b3a113c2cf4839896a10fa3d5d0f703c9107e878893a82fb05f420f44f585f6042616b82d081e303c4084417d89ea19a408d86270c4602843d5817d0c92102c85447ab87e645ec0088a45195d04260848a95107113de01c890a81e3206c40c881701e22a543d68ca1194a19b45f340f1902e03c427b866d180a1ebc5f044f79032205c68687af193113d627a8cbd0236206c40c8817102a383472583eb0f0a2d445208cc9199637743d787ab003e320c3178243104632dc35c44f58142192408d881b102e13d435a8243190913d632483f30f52046c029881b102e187430a863d0d6a090c643859d09ea13dc8c1800b088132f672380a107e632f2642ca95102e20546424cbd8c8e1ea408d8053102e205430e861510b218f412187090b3a321c54a8c84990f205c40a8c7f19861ebc6604c85990e1eb46424cbb8376007c5e84cb9a12a100a65bc47b080132d649f842499671e143a840c7831a031a658c06101b532be1f183d1007a00fc14c41278236206c40b88150f96049c31990c2995714b44be4bcb84ea07925e2c07f21e5199e1f9866689d3142c274493180721102333c0392399046e4988e4501420fcc33380530c7a2bcc31f8b511262046c1ef83e300a600fc0fe824107e6189c30a8bcb096a2f125e5c3df07c610ac1204bc5a37610fa579c2670491046e08d80a115e637cc13a8d8e95e700f41f186270c2a0f44215810701b20f940d1442b807a0fcc8e6411b81420fcc33380530c7a191c31f8b511262189c1f18bc5007a0924133811b0922037421f842b020d046e1f183df047239040298819102a2bcc08d84270eee37747258df31c8e1e141039096978b0f8c1ef82390c4e185425a8ddd17962f125e8d1b508052f2e72082071be52f1640d881517a22f2c3618bc498c7192c31e41d383a60b4a616c27311a5296661686788edb21748564667814232ac0888633102e206c0298667007e07f463186b507c60f7c130824108b61db2333c81b102e18cc35a86b30c4e187464e89310e2a1c5c3338a591be5199e3338e4e94b302840888633102e206c359848b037a206c40b86330d6a093c6b38e3d07de098434d909b14b23772651c1bd12551db6220876d194532b600f81c49957206c40b86330d6a1acc313861d1939329e35f862e9947188c30a87170aa9327e444908303cd3276133848e992b43fc492867894b342ac52c4c9388f61ae2648c21b18f9322e42b8c81949a050218cc319078d31f601b81fc98f308542104c778dc6202263ac32d0f4931ce2e58c7186fe0622637c5bf0b4531b638a913298cf00cc20b4c63807e080233ac7850ce93186222869498bf0ad40834c5b8a72109262ccdb31b620f9a62bc2731199315629e84ea98a70bf40f34c518a5a313628084fa9897194c31e4c4987ea0042623c38305620f9a392c7d50e49311632e843e988735bc6b583e68ffb0a543fe4c418f0a))))) (q (q (q (ReplayFast.packedGroup 6 0xaec08350cd80fe0022865c293049943260de8008a18f11042698442a18b1c140b250c38e1a1f4a85fce530b1a455a85dc7070fc61f4285cc027082942d649288888dab1b5426a8702a16719442908a0ea163116c4984d1186ba00bc17682cd05a618cc1f2824b03ba0ac41d5825d1a2142a62808124a14f0d7412550a58bf22012851c28f05060f9a850c2d3064e0b520eac6110c26110c0ea843ca13f192c6e44d2d8746077c69691c888330fc420c509d8042423284dc655173d425e14780f907ce050c037509387de4312848c03d01b5422e32b84590c861a52843d0eb120142160dc81b319f9420603b8071004a08e2734c0811cd141fe32f828d0dd141ee2858e2909d141de14c91169f1f111410186969d3b06e40d990f89ce31c3c8a14b6795c204ac5b34e6d8c4a06e431481b700de01dc013846e99f743dc0e247ab8f56363403f8e6c8f5706e40d987ab01b6036430b86291a060a4c2578cfb1ac601f4736cd091b8d33ee1ee81b9036a0f840db895f19f60084037807108c608e267dc1b9036a257c6ec8df104e234f410281e5112242ac736824319f539b60dc81b512be092c1278e6c8f5706e40da8001001600ec01a803d1a1239c4125824d049e09c46e38df11a7a01f46b1895f1bb208143d581c49ce306e40d981b51b8e01f46b180a312be093c738473d8f2a1cf274bc65b0e1e18f2738c24301be12441ee83e1046e37c469e8e1f1b4e3764736820515ae2222736cdf11a7a29fc6ec4e6b87ba0f841208037047139a60148d629ccf04f45268a4698d30edc1dc8c691665399631286170cc619942ac4e638e160b4265cccb911c1398628081209a6f11342238d369cbf1c541a487cc9cbb0cac0ff4e5b865e0c9c0ff4e21889a1e142018e210cf1395e01590d68ad30bb42b442f784ba0bda56fc5bf0bce2b7a729c58d09dd39461a383e69c9f118c01c843e95332aa40948a98989718fc62546f3855e133c379483b87e61b6426a84ae8ab70c942b6813f107603d22abc55b0c22155a725c4c90b662462723c329056607ac11f4e458bf2069a720c3eb204938f638b8e3d22520b5271ec717075a349c0d285ed09fd13b62c684ec9c6b08040ff82d105aa0e94159832f05d60f9a718c5770ade1102717c665007e16942d185e90a92110a2a3c7810ef2151c3d3426d8c1e186c25a426984d209b41f34e2d89d638a686484029c4b0e1c41a4e21904624e270ed15f05bd386615b8ce91b6a339270bc6632291384e2b9879e9c1b14ec2754e0589c20412700c21b004a00dc3228659186e07740878dff83fe0eac506c32700a5275612f824a939711e4220499f876a17e40d249998a02048a4c9c99913aa272c4c94999941a266405f899e941b02cc4e58a0c9bfb0a241f34dfb84c2192c35b42318c8a00941188df984c2076a6fac32d07cd2a163868c62950719548a445118c9e144252fc447080128d651a8a850f5e2a0a52dc7af0f7629e250aca5f1bea28543658a5a9beb1b143618a0c9be717ac3e388049bdf0ecc1d4824c94bf297c54286c7143137ae2be8579083137a61d5914c9bcb17d46f1c3af100937762fa83a9100921ae2f3886a9baf098432586ba939702dc05a89ca9b93002c125824903b6077c6e2837b1b91373632e86e89b97092c1248dc9874a0acc1f34dc583be0cbc0ed4dc385e636f6012822d03b936e622684009b6f15bc2ac4ce5807e33926dac4df0e0536ce012821b1b4936c601d865f052e08026d7c02f03ad36ae2e3862a9b4b076c1c181dc9b4700fc2214d9b84ba092a5adc02516b536663bc87810ae61e9a6cac5f5100d364e13380a69b23134425a4c778bea31da6c7c5752255362e05989ae9b0f00dc11181f89a1b1e14673867883df07bc1248d791a1a0aec1f34d7f888e100a69cc28b0076197c69c81169af309341be82489ae70a0415e82489adf0a341244d6b84ca092a0c1c18302d9359e0dd81bd008e0c84467c8cf041935861138c7c9aaf197c3764d5189c60b0c6a6caf3020524de42e893690d715c44354d47865a31d43d3875d02c9350e132834d869a092a183c30707cd35064f387af13d134a6332803f1a5134e60fe8d3584920e8c696c3291a2534a60fe8329049a0e8c68acd150499349e1d68d1f8be6069a68ec5ed034d345e146865f1a2e338468dc3a7034d345e2fb85f90dd934561248d1385720df41f34d1186520f9a687c21d0cb21a5a686d14d03f1342e12b824899fb00ec67e4d07837206dc01b80251a0d34260d981b506ba05b2683c21b00dd340e0dc81b319f933fe67f8d01805e06d40db912e99ff06ec6ec4cfd8516036267dc029014533e686484ec99ef14ec8704c01840a0794600889095af06cc0db9089210610940f3812d025e2b5a67ac031023d33ce0da81b7023d33c6162816c99df1c5c27d429d87da0a72676c6b50d6e0e1c675c5cd0fd133a626a86dd056e1c0a673d0fb12713396332843e99c718c435d86b509b61c0a670c28d049911a601186490a42283c8c184fb09fa11a42f3886a99bb04d4212886511d1336e32d87f70eed025e04b804f1082212266cc71505a505ae1d385ed02d6068a3a6d0832112108c3a681e69033007c40c4cd7820e0ad41244cd5865a30643d3875d0eca450a669c767183133462b987a4999f15bc2788554999b194c5f84ccb8706) (ReplayFast.packedGroup 6 0x18940d48565159621f42988047149a2f8409e88d7031e2cb440883c6924706e455b887f182a023415381b715ce06cc5ca81710b7a28c4596856d064a248c0c78c6894631c640dc8ab710fe30541538a31192e203c0a581b715ce05c431283dd03521e9c89389170d122f8463f8321221a0f1a43fc719029606e455b81b715ce06cc5ca81710c4a0f743968929101e16f40bc83c105560abc5f08c97122e1aa45968c890ada13240478b33035a21f40c88a4d027905e639689290b7a06e455b8a31192e1aa464484c9011e05e443f46dd8dba12d243fc1b9156e1cb44948a31192e1aa4644814b10fe05fa518c5bd101e052c0dc8ab7036e2b9c0d98b95146605c431283dd035206d403484cf165a1e9c89386691452253c4a88c6510b6239c8be831717c22bbc46b911b18fe03342b585e512351cb60a581b9156e1a9c3588c971912023c2dd872d10fe2cca396c1b9156e133c0bcc8f50901052e0b881b3172a052c0dc8ab7036e2b9c51983dd07ae187c1f083bd077e0dd40bc837106f230546278c9b0d4e325c5188043008e01243968be118fe1c640e587e904821c543434a3183722adc26781b715ce189407b853f10b6159c2b6894f191e2cb437a866921a51cb660a8c4f03722adc0db8ae7146628c467f83dd07c2010c0238049008a2f8463f90f30396223412081c30d0e1cb46f351898fc213246164113855e133c0895175836a06e45508b3d02e20a9c1578b210d4e2d5262ec617079e201c4028705223d23ce352873291a7132404788d311e612023ecc171230e42ec38c81b3036a06dc4df8c5d019a44140d981b516060e842ed81b9153e2b4431283dd036e0d5439985af0fb225e44c0916718ca1fc43f987470d7a1e943348a29167e1a2c34491751631461e85d871902e218941ee81b9036606d40db815302b22a744dd8acf18ba03343dd85d9072a354c58a836d0fb625e44c0916718ca1fc43f987470d7a1e943348a2916221a2c344917515f1354e0db81b522092ec60d981b502e242ec4e28c5d019a2c3c1c98add0e3206a419e8b430e622cac18e91bd11992d560d981b516aa05345d84abd836606d40b88617079e2014066862507ba1e9456e81b9036e1bdc345868900ee46146a98047009a2af28c2c1b3036a2c740a68b6aa2f332648bc517d808e0c8407b817911cd45e631283dd0f4a06e455b81b715ce1bdc345868917c245d603b80471aa7354c6a787ed1a91326631483e10e0a1e5488f870298bb185c1e788050ebe4312596c171165a3262494c171036606d44944bb3872a1fc25c2c261048d2cb60d981b517652bbe0b881b3036a31745c2814f16591aae3558aeea2e31f443e7870d18ed44563719114a2bf18fc8af516184e2037a8afc6f71896456c3e086b29953194c5cf4171836606d40b88dc68f7b1ef43db8ca8a2b71bdc32986e6a2af1c3c2a684fea2ab0abc3784953855e133c4a94bdb8ada2f6a732c3f50c7a399427f514f8fda1d5a8a6c70b05e20b4a41ac2d3106a13f28a5c4cf01e92ede32087950d211ed632087950d250f8e1f187b50f5e2eda1f1c3e3172932066408918a2831d6c31e5139836a06cc4dd81b7159e15842b68b0d18322c4a89bc871028144be0d98427171619ac71f4e678c2e18a4257854d1c71065e0cb84cf055e23541e3817b10b6032c43d818d0279065e157819680d30abc2b6832506f201a40cbc1970322399a034c3790b7a133c157856d064a23540c78068a24f28cc0d98b95036a0e841cc80cd22363172886c0cb0ad6441a737c62503660c8418e8b6b17061cd446b4ccd8c4a0f740d9898d130a1fc43a387a30e321cbc8864c198c4a185c1ee83cf0ec21e9466687a28fdf06cc4ef81b5071e0e545c487dda236033218cc32106311bce0d981b5029a277c88d80cd03722aac267836b0c4a0f740d4882f0f4a30645e18bb50f9e19a438c8e6f0fba26044c18c6512421fbc379511b8c4a185c1ee83cf0ec61e946668c18a22b185c1e79111901243e4403510d8fba2ed2883c049028139860da81b71cc14416398872f02410c6602382ab063144060218476a1f31c343e850f78e6a2d3a87ac1b3036a05640a987b5162943be0dc81b3154a0abc5cb4cf3836606d45cc814f16810d560d981b506a92d660dc81b3154a133c2618b970db22e3a568c1b3036a06dc568814f15b12d5e0dc81a9036a06dc59e8b5916ae2a8456a8b55067a0cfc4078325055e133c47389510de12ece5ab814d17652f0e0a685bd17692b760d981b5036e2b740a68ad4973704a418b8bc3033d2d0e0d981b50f761ebc4944733836606d43d6835596862e6a1a4c30d0e220b44388830d0fee0d2432f8779235a446419990f721de1f2c1aa85e719e643d4399863d001e0fd42cf82010c3e0a1c1f34cf38bce0ccc2b9865f03fe07ec005803f050e154c1f384f119e543de32f87f7061a1c4488c87790ae61cc43d390f503fe003c8a150f58cbe0c3438887f70ef244642b987a721de0d541a48db10d0a245c110863d23560f9c8c783f30c5212c2877c30d0e220b521a4c3491cbe0e1c16750ed864e0c3a875c3b30dc20a6433188088fcb17043f24347868e0b4a874c3450495272e86389caa1cb18e484650e18bce154a527c3ed088e293a86bc5c5031133364028ccd101143562f981a2a1a70ccc39a87a6a1a3)) (q (ReplayFast.packedGroup 6 0x185c1e787a90f5e1f5c0bd80cd169a201c40280b50cb643146cb829301bd065e0da8069167a24a41b6880f02fe06cc5878393036e2b540dc8aa1138a05c40d481970f5e03340bd8b4d016a178c5cd8bdb1662446c596417b8f52185c1e781b3036a05c44948069167a1ebc0668805100e196c35e89c50c4a0f740bd90c516ae1e9c3ac8c4a832f06d40348b3d06da203c0bf81b3161e0e4c0db8ad5138a05c431283dd03521f7c4bc8983130a459c4738317064a0c745988b2d1656446c06685e50fe224843a3856721ee1e8a0bfc1b500d22cf40d98b0f072606dc56a81b9154227140b8862503520f8430486030992133c2618b7116aa2d3435486a512522c8c0bd87df130a239c1908317064a2c745988b2d0d161b546a3417b82e2185c0d981b5079e1ea43d7814b819a1b64403406982e206cc0348add029a05ec0bf814b07720cfc3f78b2d0ada065c4948bc30f1225fc526814102e201a40a681b303722aac56e817b02fe052c1dc833f032e2f0c4948789130644345d0898118ca0e445bf838f1712010c0238b6b1c8e19a43468a2916a9065e0b8806915ba05340bd817f029606cc0da8395019a0e445bf838f171206e4555836b032e2d54267831916a21ac43568ba5011e16ec1fc894f11ee12021fcc1b903662aac26789df0c2e0f3c8aa83c38d7a201c404877122910c66267808d04aa22ac453885b128e03dc37a8043008e19a47238b6a832f06cc4ef86170c520f841e7869f0db61c0c4038a83101105fe0dc81b302e201a40a68aab036a204c4078b55176a1a943538ba50152023c68c417b837206cc0b88069029a2aac30b81b5079e0a9c15082af16a22dfc5aa86a702f61b6c888417b837206cc0b88069029a2aac1578b55036a0a9c5a886a9174a1a9c5e1892906d60f8c3c489830a6205fa0a5c1b302e201a40a689df06d62b740d481b507ae187c0a585fd0c0215842b3856d0ad62ebc5d68b2d1742306473780cd11ce33343d48b430e5e1fa20a5c1b302e201a40a689df15ba06d40a58317064a0c745c48b2d1706446c066817912522f0c3e78b430f12260c4bc916702f6177c5d78767157a1bcc5aa417b837206cc0b88069029a2aac0d48921099e1fc45aa8747157905e631283d70c3e20bc39890c30fd1052e0dc81b302e201a40a68aab06d62b7431281a9036a18a441888e7119a0f1c47a8c65130a444c065910d1742052c18c817902f623545e185bb0b6e2dc40a08bad0d4a010c2038b5508f219a4089417b82e201a40a681b316d62e840dc8aab06d618a41f085fb02f61bc45aa868d0e06065c49487df07c61b6436d884f174d065e0dc81b302e201a40a68aab036a1a9c2b28b5082f717ec05681b302e201a40a689df03722aac30b81b50c520f3c35e8499174e12dc2138429175e177c066880710121c343e886ab174a023c2404179835201a41b588cd0296239c4c2883118ca34140dc81b302e205345558617036a0f3c0bc80f30bf602340478b5116e21ac4354892916aa1f7c8aa87a907c61af4403414b837206cc0b88069029a2aac1b581b50992133c5b88b550d522d440468cc880d305c40dc81b3035206d41f081b714662e545738ab70296181c1e183f9165a20442b680690c8e42ec62e80cd0742065c64b87370cd205ec64686d5110505ee0d4817103662e540dc8ab7036e2b9c1fc8b2d102215b41e1814b036a01a43238a332176317406683a1032e325c2f28607098602d40bc82a7182a1a9c49485bd1242260c3f0417990622354682817b01e501a60db8ae707f22cb42b688110786052c0dc8ab703662e545198171035206d41eb861f02f2325c03482af099e065c64d83a10326063c1ce83990fd203342ad8c2b15de1f04021804700922f8463f86871c8d05e60d98b95146605c430b81b50c520f841e7817907420e740668c2b0db61c0c403880910fb1954396c70d228505e60db8ae707f22cb42b688110786181c0a581b9156e06a40da862907c21cdc33487030e5a239c0bc8985182a02346bb80a90d4a24a42de87e08e5b06dc57383f9165a15b44088607029606e455b81b3172a05c40d481b5054e0a8460a8c2b0e5a1aa436d8929191203342de87e1099217946164737902225043c98c9b12de1a9c47382a718290fe61e18607029606e455b81b715ce05c431283dd0352449c1fc8d210f4e19a40898c97122e1a245f08077008e352a1fcc171224e0f0c303814b03722adc0db8ae703662e5451981a9036a191c85d8c5d019a20341fc8c97055e065c47386010ace261464787e10e5e326a1fcc1b3036a05c43238a33217631748bc80cc8787181c0a581b9156e06dc57381b3172a28cc0b881a9036a0f0c18b8325063a2bbc5968c4f223603342f287370e621cd44948c8f0b7a159c3f083f9130602340478921182a2dc426786a9192d1cde0db8ae7064a2cb418b8aef1466189466a4607836e2b9c51986250e32181c18b832515de3354596460783722adc43f8c15054e052c0db8ae702e206a439b86070c0215b42b28b2d0a62449c1e3473787ae187c38c892319361fa40dc8ab710fe305404682a7036e2b9c51981710c4a06cc0da86290e6e31fc43e86030b7616dc29f8b71191e010c023840717c211e429587130d0d21f60dc8ab7036e2b9c43f8c150e6e31fc04682a70e32052c0d98b9502e2) (q (ReplayFast.packedGroup 6 0x2b413a829915f905ee0da81b903662a7426681b7159e15ac30b862910b6232407a8451015a107424b84b71611056e0d981b7036a05c40348159159e06e454e8047145225144a7916702b644e406687bb1765056e0658321028103a60b8806902aa0f7431287d90f4e19a40d981b501d2235c0bd81591376056a0bdccff037206cc0d481b515a22a7c4de8b03167e2cd40ab85db10260abc2678a290ad601244a7885b1192248407b84530b5a16ac00e90da82b70f7431280690fb21e9c334817119fe06e40d981a9036a06dc0ad8159153a26e45678b11160a204c15784cf145215ac024894f18ca216c46480f708a6007400488df02f2246c2d68c1c82f301a40b881b3036a17642ea80cd18322c320aac1b3036a33cc0ac8b12822301a431283dd0fb21e8a074c0690c4a0f740da80e916821f6448b40e980d205c431283dd036606d40ac8b13230e245a034c1710c4a0f740dc81b500d2271459e8aa102220a9c15582af16422c745aa86a301d22cb448b868b19321e92074c069022205c40da8b3d03722a841578b5501d245d449482a716421aa45a585b909921a8c1558b1d05422c9c1e083c503662c3c0db8ad5138a0f740d483cf0ada055409f8129025606445988b53124207ac4c1830f07fe2cac16387750c790556034811122ea24a40da81b915420a9c5908171167a0abc5aa86a9169616e426483bf078a06cc58781a910d2293413989190fbe178c0bd8b4c81d706340ca91c7027d03a60da81b915420aac58e82a1164e0a9c59081b715aa0f7431483e10086012407580e9168e1a34120823f0e0609bc14b8d54822306cc0da8069161e06dc56a81b915422cf40b88111063202b40c680b3016a2c9c5a6833f02aa0ef41b38b2b02f22cb42b6813d036a01a40888319015a06cc58781b9154202cc59380b5169a0cfc59e815506ce2cac0bc8b2d02e20da459086a716aa033424c819502fe0e4c433886d22ce31942ad86f50cda46120aac1b3036a05c40348111063202b458781b9154202cc59380b5169a0cfc066880d093206540c68b3d072606dc56a862507ba06a40aa83c7165a065c4658a4722ce29343f8813f0e8e159c3d1872f169d0f1e2b68325157d0cfe30b86290dc612d20aac499036a01a40d98b0f03722a8418c80b3164e05c40ca80ad02222cf40aa8393036e2b544e189c519fe185c1ee81a907c2010c0238049008a2c745a390f3067e2cb440883251196291c8b3916f078e156c06687c121d61a1c63182408ab706d41f083cf0fe21fcc3a586bd166207ac14c4499836a06e40348aa103662c3c18c8171031a044459e8155072606dc56a89c3138a33fc0d483d70c3e1ea419e87e90c8e3174066880d0f722ec4596856d064a291c5268499027d0c66088817f036a01a459e817103662c3c0aa8393036e2b540dc8aa11386271467f81a907ae187c18c87a9067a1fa43238c5d019a20343dc8bb1165a0c944188d0501ea12660228c0a863306d40348b3d02e206cc5878155036e2b540dc8aa1138633fc18c8043008e011458e90f3111a12641b483671642071459589770396045c6c14499836e06d40348ad5022206e45508319008e2c740248b47067e2cb41928811167a05c40d98b0f19fe05544e1804521e6010c1c989c50c4a0f740d4862907c2232c523916722de0f1c1fc87c10d0e11dc11f82410cca318a1fcc7150fa50f1e0db81b500d22b5458e8b47067e2cb4192856d12722cf40d98b0f0726270c4e2817119fe0f5c30f87e90e32191c62e8793019a17943f98ca70ced0cfe0db81b50c4a441446b4319822205fc0da8069167a06cc587839303722a8431283dd035203d442d8319067e2cb43d18197105e42ec5958d2306ce0f1a19fc1b5037201a4550817f01ea216c0888b3d03662c3c1c981b715aa189430b83dd03520f3c40883250ab60f1c094812b06d20d9c5988b5316422cac18785550d5a0b1c7324319836a06e40348aa102fe03d4429916710b62cf40d98b0f072606dc56a81710e8e0c64596855b025204ac0c88b3116a61fc43b980cc863304440da8069167a06cc5878393138a06a40cb833f078e0da41b38b2116561ab40bc875906310cfe0da8069167a27140b881b3102620346918b55019a1f0434f83198ebe18f20cbc1b7036a01a456a89c5062e0c745988b2b223605e2088c17f036a01a459e817103662c3c0aa839303722a8449481970bf616e42da8b71169e0c6419f80cd0f9e0fe42b280f510a612648b381108acb06dc0da8ad503722a844e18cff009201145a38bf90a63101c70d4499832e0c640da8069167a24a41b6880f03662c3c1c981b715aa18941ee81a910aa216c13983c70fb60c9438c87a316590fe619f87cf036606d40b88197063201a4587818d1b750cfe0da81b300d22c3c0dc8aa1067e2d341fc80b3222a2c9a1fcc069036a0cfc5a68929032e16d45a781b302e216e45b885fb167a0db4407817f161e0e4c0db8ad503722a844e281a917362cc488d8b2d064a20c41e38d05110a03d40cf8043009204ac5a38b53084e261a19fc1b500d224a40cb85b5169e06cc0b885b916e217ec59e836d101e05fc5878393036e2b540dc8aa1138a06a405a8b9b1662446c59683251062341447d80f5008601245a38987083a127218cc929036606d40348b0f03722a8459e89c502e2) (ReplayFast.packedGroup 6 0x133c15789bd0bb6055c0658ad1064a15b44088cff035206544a9882711a2183458c86690abe20f40a580eb008a05e459286c1181503ae07580f482f301a40b880cb15a20c941ee83e1008608fc72381e115de04a417f414b819605c40348ad10ada06e40da80e9029e2a7c0888b3f099e20442ed81a90c1a20f44138669064a065458c82af03260e741cc80f5164a2bbc0218e46822306e40da806902e203a40a78a9f0bb6032c56883250ada204430b81b303520f3c0cb814b16320444306891b124220f443888f5130609cc58f82a704262cdc352817906aa2c8c3d487ad11aa03341ce88070db62c92139c197037206d454f8ad1064a15b41ee83e10d4e0d541ff8b2903960504021804904821a3459a4213837206d454f86250c520a9c04880f70906010c02483f7166a1a3423c4179832e06d435486a516461f7c1aa411180d205c4074814f036a052c58c81b9153e032c5688325102206cc26484c3099a2cdc59c8b350d521a3458f8111054e03341d0817902f5052e0b88069029e065c0dc81b5153e176c0658ad1064a15b44088617036606a41e781950992130c59b8b390d4a0d5410987a90f5a052a109c14f036a06e454f81a915a2176c0cb819509922cdc35283550d522c8c02382ab02f61f7c0c7897f149a04fa0cbc1b50b5e16b41aa86a5166d065602382ab02ff03ac306883d01e905ee0dc81b5153e06a430184c9166e1aa43528b2306aa239c4c287de81d3032c0b8806915a20c942b681b9036606d45528b030b6203a45b2804702fe05ec26484cf171a2e5c0c8c6a916a20dd40468aca82ff06cc0748b6503722a94065806902e2185c1e7817f0992133c5ac8b8d172e202440386a521f105fe56881b303722a9402381b5160616c44e983250ada204430b81a907ae187c1e79137130a2544306858b0bae1e245c783550fd21f040aa8b9702221b648a18655101105563368a2881d306cc4e981b9154a05c40da862907c203a487782a705422d445bc86a9171a13240bd81550db61c0a074c069036606d458185b103722a94065817115a20c942b68811035203a406685d902762e2c0ad817902f6132426784c3171a2e5c5c786a90d4a33a45a8835516f20dd43ef839f18ad05ee0b88069036606d406681790bb22c0c2d880cb15a215b440881a907ae187c49089830f120d541fc87e882f30f5c30f87a90fd21cca0adc1b303722a940d486690d1a056a09dc049099a3202074c069036606d458185b113a606e455280cb02e22b44192856d102206a4074813b0cd205540adc827172d055630b83cf0dee19f4404872d100d04ee0d989d303722a9431281a90c520f8409d8b970e06044435e8b590db62e3c468860d16f223e44389137016e12848838043083a11dc5c5413b8c2e0f740d483e1079e133c4a9860d0d7a44dc404880700861c3411f82410cc6318a074c1b302e201a456880cb0c2e0f3c2ff85890bae17545c78b9301d204445cb813b1cce202209dc1b303722a94192856d0c4a18a435e912f22aa253c4a8910d226e44045c541118c520f8436c870281d306cc2ea8b930bfe274c30b83cf0cd203a437a8b970dee19f44048769228503a633481b30bae2e3c2c581b5160616c44e981b9154a2b44192856d0c2e0f5c30f83cf129e251c4a4910d04e645bc5c587890f221a041aa87470fd21aac63b915f1011032e03481710c4a0f740dc81b3035206d40db80cb029e16c40a98aa515b2274c5cc81110276235c3d38917171619a40748b970ad6204c514894f221a248418b85d90fba2bba09dc11100d205c4065814f0366054c5cc89d30b6206d431483e10e32191c85d8c5d1aa603341aa85d90e660de43f0897922ce04ec1dd90ef0fe61a2c35e870282771c64065817100d2054c0a781b31732354c1aa83790b621f844c08c6512f2459c0da86472176274c62e80cd0e66176408881b9154a18941ee813b07721fc43a387a50cd21a2c07486f5172d04ee38c80cb02e201a40a9814f03662e646a9835506f216c43f08985130606d432390bb13a63174066880d022206a4473813b07362bba09dc1b313a606dc56c81b9154a18941ee910d17161a3c3d287651a8d044603481710196053c0d98153173206dc56c81b9154a16c45b28321008e044438c8d5306aa0de43f0897f149a22f44768b910e6a0b745c0411182e201a40658153036e06cc0a78ad903722a9402382ab1732274c31283dd036a1e8c3d3865501d2044407b808d011e2d445c686b122860d543ac875d0eb61c341f184051b7504460d981b9154a0f7431287a701d219a40db8ad9008e0aac190885710b629344a786f5172e1a240ad8b8a81d3133c2668b970d122e2a065c06902e218941ee81b9036a05543ec87a701d204445688a9f019604ec26784cd167e1a2459a413b837206d454f8b19008e0aac0bc80f4819706e40da8a9f1632011c19081b316060f7431287a70cd206340bd8b3f1452253c065813a82f706e40db868900ee34aa0bcc1b9036a2a7c58c804705560c841ee86250f4e19a442b885b149a253c37a8b3f0d122cd40adc56b028104461ee862500d21f643d3866902221d1c0b881b9036606d40db8159153a26ec567817915f20c84155804702b62c4434486f700ee2c146a4856b099a05ec451821302fe322c07a417f83c206cc0da83e1079e)))) (q (q (ReplayFast.packedGroup 6 0x133c07988bf22a904462d3860f0b4903de2a1842281df1c2c3a040eb8b861fa2074c1af063a2332066c367062620c2065c7c7011717ac40340698c2e06cc0da83cf02e201a4045815302b203a406680ef019617ec2ff85d7161203ac58a836d0fbe26046329111036a06e40d98a9d0d7a1b648aa8b1081d706cc0da817101d20334034808b02b2054c07780cb0bae2c242ea8b0d01ee26ec07587c10c7a1ab412540f78c2e0f3c36f876f101103ae1eb861f01d503be0d981b502a605644dd83d70c3e1ea487a80eb8fd2191c62e40cb836606d40b880e9019a032c034808b02a606dc0ac8acf0ada06e454e88110c2e06a41e780ef076e0e3c1c88b0115fa03dc0758b150fbe260c49084cf09862c4458486db22e2201a075c0cb102205c4034808b02a605640d981b7036a2b3c2b680ef076e03a4066838f16020e4457e80f701d622b41dd81b9153a26ec30b81a9079e0444583811316a21a9c3568b110786254a089c09104a90446358824a81ef06cc0da89bb07ae187c2d785ad0b562c545838b0b01ee1b84355872b0fd103de30b83cf100e20243b886aa81df06cc0da817101d2033406580690116054c0db8159159e0c942b681b9153a26ec40886250c2e06a431483cf01de254407b8b5106d20a9c07586030b5e16b42d58b15160e2c2c3528b1102261bc4334866b0d7a2c144038809080e1aac330846e81d726140d981a9036a18343ef80eb162903de0da81b903662a740d480f70c1a13242678b070d522c4207bc1b3036a0442077c0cb02e201a40458153036606dc0da8159159e0c940dc8a9d102206a407b8b5101de04462d785ad162a1ac458340ef82e206d40d98069011605640d480cb1022054c0dc8a9d036e2b3c19280f716a203a4066856d1376185c1ee83e1079e03bc58a80eb1236319435386ad16220abc4a9882702aa235435e866915f20d9c403880915fe1f040e5863d0cc608e207bc369054e239a077c0cb02e201a40458153036606dc0da8159159e0c942b681b9153a20440d4836d0fbe239c4c182af054e24845888b5109921aa458340e9819605c4034808b02a606cc0db81b502b22b3c192856d03722a7440881a90f7617641ca80e9162a16bc1b687df1306261449088e70992133c1538b0716221aa45a840e981160e5403485d90f76032c0b88153036606dc0da8159159e0c940dc8a9d102218940d4862901d216b42d58b0716161a943588b1116a20abc1b4811311ce19a4335898d160a1fcc3f884070d861d242378b09084e2c32074c17100d2022c0a9815901d60e542ec87bb0fd6032c0d981b7036a2b3c2b6881103520f5c46891670fe21d1c3a48b0d01d2189430b855481d706d40dc81b3153a13242678b070d4a2c42074c7170fa620d2045c0cb102201a40b881b9036606a40da8ad10ada0c940458647217603a40a785b1154a274c62e80cd0bb204ec03481b3036a05c40458647217603a40a789d318ba03342ec81b9154a16c40658ad10ada20440d488d300d205c4074814f036606d404586472176274c62e80cd0bb206e455281510b621c640658ad1064a15b44088b8d01d606440d981b9154a06a45cb84cf190103ae0d98b8d171627440dc8aa50ada204467f86250c52010c023804516ca43cc5fc815b01de11e44b2840722d6144c5c840e9811642ec0b8806915a233fc0dc81b3036a2a7c4de8b0302ae03a40248045166a03ac2d685ab0b0e2cdc5fc8531167503ae0348171036606d45818cff03722a7c56880e9008a055c4de90f30092011c0458647217626fc62e80cd0742176c38c80cb064a15b440881a901d603bc4b6896f1242239c26484cf166e2cfc35486a5164503be49c83250ada204467f81a90f2619dc653895281d706d40dc8a9f02e201a456880e900922cd40238b1903662c0c0458647217626fc62e80cd0742176c065856d102206a415782a101de2cfc59288d10d1a157c0bc40e9836606d40b8808b0c8e42ec4df8c5d019a01a458185db03722a7c38c80cb15a20c942b68811035203a40758b3f01ee0efc1538b1f0d521a9c59b918906a903de0da81a915a206e454f81b31606176c0758b3f074205fc264817b11e62cda075c2af099e05fa074c171011642ec03485870b0a143c72c408b819605c40348ad1064a15b440881b9035206d407485db029e2a7c0888b3f055e133c0458b1f01d605fc2d785ad06aa1ac459b40eb836a01a40b880e9029e022c58f81b9153e044459f84cf0bb6032c568856d102218940d486290086012459a80eb06aa1ac459b85ad104e246c33488f508f20fdc23e40eb80d205c4074814f036a2b440dc8a9f008e2c64021808b163e044459f84cf055e176c06583250ada20441ee81a907c216bc413860d029619a4473824106e6072c594408b837206d4034817101d2053c54f815715a20f5c30f80eb0b5e16b42d5858506aa2cec3f4808b008e064c58c408b82e201a4074814f036a06e454f8111167e133c15789bd02ae032c56883250ada33fc0d98195015a063405980b5027e2c9459c886d067e341463280cd01ee1bc435f808b1815064e0da8b37137e26f40dc8a9f19fe01240228193166a2fe434384070e26383a0cac1b9036a2a7c26782af0331064e0dc81b5153e18943148043009244f459a40eb837206d4034817101d2053c54f8111167e) (ReplayFast.packedGroup 6 0x1ff615a830781462c5c05540a9828e02a4183475986661e9a054c7590c661ff42808af706be02a2406c3311b1d1ff63fe8f768fe711343f947fd8c7e0b5c31a8f550e4200dc7c08e89088e1fce105882a8fe306d40dc80a28fdf05dc0b047e186f6072a34cc6ef0d311d6639687588fbf211444647dd844a07ea3adc01f0eb5176618681fa880b080c0e343e387060dec12543d99c1a00642248e28860f051c18384050a02176431980a989f613f42f3826715ee0dec07580a906ba168a054cc950b8a1ae405580a9004211d21a6c207038e0d34444432585c60f9a183c72d0809061e1d58052830b112441541478c6a051c1f183d90c7e3984280863300522054092809f030e0614192872d09f613f42f385750b4618ac18385588fb723a421147d98052061413180a28f8b18cc31887d88ecf1f143b347d98a8a38c427d476787021fa21f1c76707c6051a3ebc20b0b691f4e2a18f5e8edf0d443b743e380521ed431987d2860f0c1c31a86330c622bdc5798721019607cc3bc43078c6618c437c87f707c61b9c3bc8287060d1f4e0cc82d106060c243b747cf806e07fa3e0c3b1034d1ed60db81b502391e4615a81048f13134421f4771851a35e23b7c3450ede0a041f3476f868a092412c83e68ecf051c3b387588ed3111408d4767807e18d4390475f851a15923accf7f1eaa3ddc31f87591e911d7667c84028eb3007c70687591f011d6e8559095123e071c20186710e4d1d662238e288e6f0a3488b4733920a3832398d0dd02651bd618682d08d130a340fe4147828e1cb4280863309f6205427e85e7005204940c386df0b451a060dd8af5219e1bd20a3c681028e1a2434e86df1f111a263448f848dfb180c57946898d023d542028f6507d606ec31788230c7e007c7c082070d1214b42a68f870de63d2237ac20514fe1aac4bd4147828e3e0a202cf55080a3d92340c1471eca3d547bf84051f061a0434e85d91f111a0600f81bd07d618cc318862f15ea16c441190f10a5a1a247c0868f1d120b441028c3c8cfb14e42d844058cfa3dda1a6caf32106180a0a3cf851eaa1bd41a686811f0e1bf4202872d1cc21404319802909f6027c092852d0a9215140c38f490c56051c7c0872f840e1bca396cf850a163dfa202c5010c663df428584051ef11bf673085010c6618c47b68f630a163d9c01484fb024a13f42a48545030e18ac25186f90dca084c57b414789460f1422e86fd0772051c89583390d311bd67c2834d1eaa1a047bb8f871eca3d2417e801f0c7e3e0410386f303ce14b444c88230d111bce17e81e7187e1f22343c63108c21a0c31585eb0dc91a067aa834d0d021a1c280841d0c6610147bf46e3908e24ea343c50b1f091016014840509f51a06343867d8c7e3e04340867c8dc331e420146df86be066236cc24904e2079236ac4490d63100c10a84228d5f081453f81e50d57093c40b4687803e18cc7b78f6d0c7e3da422387850806236c4ad82d105f61d542a18f468bab12441dc4195888e0652202c12309fa15d42f38558869b18cc2ea8f55069a1a1c1a684051ec91a8e2df862a8d1318c4201817b088a24c474444058c7e2bcc13382711eee3e047bf854d080a307c093434d8c7e18cc2de8af304e20a441a6850100521a22202c5bd003e18c40be840308f61114220843b001600e42518105014d0d362de86331b1a3d947c08207080a0d347c4868b1e9a13b434fd12503c9101629681e507ff4494275434d880a0d346fa83fe8d1f00e423184408d0f14047bb86871efd1a2e1ae82d28d1304941689177060a303a343c54d09f51a061388af28c03071c38f86788bab18042de86330ba919f600f8447024e182660f84028bab36342ea8f7e8c0f161c57a46018bb218047c2460384e2049a300cf550c7e2bdc00f835d1f123d247c08f4d0a76111c2c6907a8bff111c5e8434d84c60d322fec9570e4d17ee895857f0aea10ea2f1c11d226204922efc90909d917661af8af68bab06641688351068a0c141f345bd84b20a1412445b993fe206a2dac0191c4107be0dc81ee812f005404b45b187de25d2050c69d014104fe194813e8b5f0e8c72845478cc2151a1c7c1b11acd05fe325817e819b0e3c06645a78362392a2d2c64f1a59162e0148c828b1306ec5e441598ca60562089c2af0225161e1f690c88b0b434466b45659a5244d22adc2811a1511fe25e847e83e30fb40f845318caa2eda289c6550f69132601d8c7a893319340188529230508f638b84fe847708f41ed823a8907098484f44819a7236c2229c5e7199d11463228d0e880b1c3488c43ff8e1a336a1fcc28d1aad0f8e32f87fc878f1c5c89943c58cba305a0a3c1b7028d0f0e3258ae481970ea406543c1875a43521dfc57921a50ef63328da2877717d441d43b98cae393a1dbc3b521490e561da8e448237199408d437987da39021aacd071c010cfe2be88d6864b0ce4660431987e237aa14bc57319a509ce27186ae84ab19246014213875237ca0e5c71705a906a63288c6683331c5c16941978e9a19e20cac50b032730e429c893e8323160c29684fe82ff09840ec81df004a092472382d082f70064226840282f307fc1008219042e37f20b8c4d70205056e1f986650c79056637b869282ab111c42c4153892e09d45fb414b868a428a09fc3ab061d04ee2d984808227)) (q (ReplayFast.packedGroup 6 0x23429c8a0704ae3d5a641ccff1a220f940dd81bd05023f6a640c35d048931fe388911e98f70b0c0814c799aa2264a63bc4e31a9928ce1a8834519fe35cc519834c98d306ec0de8fda98cf0d441af88048b4b16941694c618e1213ec005864d10d531762be879e973318fc5cc45ff803e06ec1f585fe98af18fc37b838b8d6e1acc1c58c4f8b921fa261ec5bf0ade179c315486ba306106c43584fc986f460c20b856f1b5530be2c68876910719044414c2d831a0302615c2f923910c1e0c0830683ef1124102843283df07dc0f74929837a24a209fc1f5027d0e3e155838e95fb00dc57e4b0f8cae2c3a45fc663117d2e9e3228ba68e7b190439e4b798c822de217bc02f05ed0d3632f834c983b1c3c37a41598c7e05624aec02712b92fee3848bfa8d1f195c3474481a10a120260cc021212d10162028696982f19848624c158b0605d2601c0370e412fe61f9909897ef0a3432f81fc97df0a141f34be180be22125edc7070c8e056a5e8c7e30f952f266098bc5983e05ea55ec44515792f0e3239146974300bc5d048558cc621525dec207162d132e01584ca9773163443f48ab807622aa5dbc4df0ae211c25dac24f0676091257cc64515f12b7601f8adc8f9f196411387ce976709c42488ca097630fcc3c34bada25618640c44ba7801a003c57c4ba180463a8a59fc03f215d1cf6382873c96732ce459f4b9b8fc61aea5ccc6f70d212e5e29c8b9296d73ffc7aa8b6b1d49064e2238192967f42248418421167e07925cac50b16892e4e00f8e2c9723111c65c8984971f0a045ff4b8d9132304a5c5c447040e10ca5c4c7830d2d2e0e2b7877c970314e42754b7f888e24b4469494f87d600744a74af98cb22be25bcc7050f2a1cea5b8d0f10d552dae32c822709912d962c6904e96b3420c85586aa96af14f437949bd937a43ca5aad0070d3a40025a9c1bd03763eda5a8c2650696092a5a7c2bf02092d362f88800969743742754b478faa1e143914b4389c211e25a0c6f70d292cfe1018c6092630fac49849bd8a7a26f259ec3b5101126f64318907137920ee41d80dc967700647554b098d3a2c2259cc6ef0da12b9e3f18ae721752cde46d9083216d22e63f187428b27164c45c4b358a1616d2599c26110652cc610e81da965b09846b74b2b8d3a4152594c07f1efd2c9e0c68162964b01fc7694b238d3a3f6246bc2d711ae1d024e1c50b13852c8628590928ebb16343ae4b1f8a1613b258ec82302f52c667da869d1f5d2c5e64f81c4962b219c88b824f04e2254a355c2070d552c4e2f88806937b26f45f14b1180fe06345858828961f11843cd869090ef01fc0c6887710510ffe5e3853d07fd24c600e893095871e0c5614b0b97ca04d2584d0ad160b21748a74afd9a0e2bf2581c7050f2a1d02580c25f10652bfe0c687ed13d12bf66d98c910436043c0ff81dd05620eac72d83e695f330dc10e81dd1bfe076a577ce5b00a52b9e3e58ae58752202256ecd030516159256cc7430e760ccc66848ed837a23b256ac24f048920b60dd820710592b4600e8efc959f1d643be4acb888a14042014abf85f644d2518c01f14611236243848c957b11ec42c4ab7849e02341248271018120b64168bca955712a4252862a954b0cec6704a31837628c2550c647203112e634e84b8953f01f47974a8380fa3b42519c30307cd28c61f58c0a93a70fac86d487790ee058a4e8c90712c1271648488df138730bc20149bf8a7a16c24dec15709dd26ee19687a6923719243258fe891eb23d448d49b99372417c3219036937319043269032931b142c2d84985888e1cb24c1c29315e526061f68bbd0e5925fe31f8fd092f318fc323905e922f0fb448b4975803e007477d496f9faa19047e84923831a248a4b6c07f1ddd25962fb81a292af19247894953840e33ec09349518a1638324a7c07d0011252639690df1c1924fe29d850b127e1cb24a3c6491dad25062858d7e926301f48794593921e164a494c3ed092e09d403c49238a8604d2490c89920f9246648e8678922f46d452f48f7840a23ce64f81c691db01fc60548d78f0619e246ac3ed1789234e103888d11321aae0e286ab024d2346100832903f923261f690cc917f0c345dc48ad81f2028a0a0c7f70dcd04c60988135062e050243fc53b10fe1cb2455cd030c620a2c40584c91a6a045a442c1fd04020ca41204601841618023aec50b0eb921fe86f84ee90db1124285883490d31124210486786be092a42bc20704163ac242ac30d1015214e29d8424909f0a4c12448478a76421c70646e189221b8241ed0d902f520ee1d881a2906b100c10a872d8a76108a1a6c28d0401051e13190e88153051c054872d06991236246862a905f17a4637472d807e1cb23b7c52d07791cb63188e5b0c6a1cb473480108e5b1dbc57b434d8152051c16b86330c7e1cb441a850109f614b42a685450f3e20ec00f882f069a18fc7c0482f8c7e3db47b48f6f0f0a00a47b48635105e004411d8e87085e082c2268bee907718d47a78f5d1eb23d7c7a286f3041213dc7424835828e02a416b8f551eca20bc31f88348e5b1cb40a380a91eaa3d9431f82d7107620d641a882b1f021134744483b8c7e0b5c01c86311f0a3dfc7c082070eb620ac47f8c2e906b081c1028e8c905f18d427b4827857a0b0c053481b8c660d4416a83ab0499) (q (ReplayFast.packedGroup 6 0x3d3c6c081cd00ce033406a8cff031e06741f383110606289409489b506720cc419a8a75143a27dc128836706de28bc1218a0684a306ec0de8831119a291c45091631186083c16d8785060108460dd83730e3a38720cec0e70376188c7a589db068a28bc0a689c1071243a2073c1cd01aa33fc073825106060f9c1f180d5039a33fc073825106060f9c1a280cd03d627dc186828d00ce287418d8211068a28bc1b281bb0c46276c0d5839304f22334463819d068627043d4838d1006296c53d42799b8206346cf4251839a019c06680d519fe06ec512822d13b60e64128834504860f9c503831106d6231446088a122c609e450e82a586de0b6213cc311073206ec0de833106660cbc4da8a7513ee04a4408820d041e0c84021866d134e11d4539425181ce08b44ed8623019a0a340e680d504a1094e3888715100509465178cff03760b5416687110e2a200c53d82e307ce0e141c389c114b605347e0422d839a035467f8253059a0b8c17483e681cf073406a8cff01ce276c116825107ce0a941ae8278854b28940dd81bd05aa0b34388871506663f8c1db8a750e9629ea128c345045a092c1a28a2f07a628940dd81bd1ba6373c0e68067019a33fc0299165143908b60e680d519fe06ec0de8d27047a29a47ee822d07ce0d14108d199042108b60dd81bd060a3e3429e8fe2842305cc0d040e7837606f40c5862301cd073606681bb037a0ec4144862311de276a073c5e116a5019e06681bb037a019c4d382a7140e073410882891e9e039c1338ef48423019c4d382ab13ee03341538a070486073410880d519fe06ec0de88fd07ce098c16681eb1e9e039c77a4211865e08b20e6c067134e0a9c1308a0680cf03544c7806714e60aa41568a0713ee08440e6825f01fe01540084211819a090c67f821103d60a2447e82cc8423033412180d5042208dc4bb822d86520b32108c98f00aa017c008406781aa138c0818af708ea03540668cff037606f41ae834506a2090c89483e7140e276c15289f700ce0ca4111822d136a2894079c1291f19033650980cd05460a845398251134d0336509821101aa33fc0dd81bd01e6269c19189db016609dc459889f118603341a2835107ce0c441b58a2506520cac4fb89b5008e08321b5c311037a0bfc180812f02521d1c53489b5067229d43a58a7b0be2319a1b4c5d115e60622066ca13037a084407989a70646276c05982771162231c43086230362035467f8a2f033a27041b4836b14f2203c1b688cb062203341f3436987120912066ca1304220c8c4ed81bd01e6269c05982771162231c517819d138222d4430862303620f241b48a25145e0dac53c880f06da03344658a1d062e042c4da436b8ba22bdc0c443699426084407989a70646276c05981bb037a0c245c28f4e8647094c126427987960682129c35d225108461cf8391073a29ec51789db06ba267a079c211142606f4079827884a3035463b421181aa445c1088a1281e7284c06a911701e608461088c7714e5084635e86c50d8e29ec52b8def1b2903ce430894501aa03cc6a6419d829a0dac1a040f38976138c3788a7281ab0f3414d83d501aa03cc4d382bb190208440ce81a113b506766408a13037a0e7413c8af30339084607989a7058629cc06a8a13079a1af436286c714f6295c88b8d94833b281c0dd88b1114e06744e0837504a5067650381bb0312174453c837704a503ce06a8a1307aa0a6c0de80f313ee0ae41608a07190229cc25089db01660e7413b88b710b621ec040808d0122270452485cf031103ce06a83cd033a06840d38395190229ec12c80f2833b0f6c025820301aa284c14d81bb037a276c059839d04ee22dc459885b113e06747a78e8501ea08441068c7d099a19a41918663147628ac53a404b808e012c4da419d81aa284c0de829b13b602cc1ce827710c206c412b8a070ab636247a3819d144a04a418a89b5113a232a0ceca0701aa284c0de829b13b602cc1ce827710c2080c0d880e31b1206741628a1d06de069618d88ca833b281c06a8a1313b60e743118a2f06d2067206ac3cd050a0ac426180d514f6219c403419f9fc63f943f68fde833b269c4fb81b1037606f40ce8a1d05da23ba06ac3cd09860ac415a89a7056627dc15b8a731026429c0d289db0742281c06a819f136a04a41c78a2506de0da44c58a1c833f0ac415a89a7056627dc15b8a73102606c450383db053622740ce8a1d0096067c18a8a25058a092a0cfc1bb037a233a025c043009615fc51d419d853606ec18d915c81ab17941d089a70362281c14d81bb037a0c844da889d033a287418d88cb1062035445088a9033e08340728250833b281c14d89a707420c844da889d0abe17941d081b10376023412888a5114e0354466819d062a0534512898b858a28ba44ec36f06ea28742afc10b13810c860dd81bd008e0c841c7820d06de0da444e8a1d145e157c16282ff1449130e64182b5134e0acc1588281098612844ed80291316322617681d6931706ec0de88ef96a63d3c2f0c18d1f19130e3078a0707aa06ec0de81891382023477a82ed1b5d12861e681a081e70f540de860f0ba617dc2f98a57047a29a46418189138203cc5098281050a0adc1588a73140e1b0c0468f0881e7130c14d81bb037a02dc1cf86cb04f222dc45a885b11de262c07984a10bc2) (ReplayFast.packedGroup 6 0xb547ee870b0e2203ac7f180d7041a14f45138a710252179c2aa8575136d083e12681ab037606f40d78fe5035e093438a8211041e0eac16a42118e2a33fc142829105aa3364193830f07ce1fdc1c38e5e841f0934045818f035f0934144828119fe35ac1f38303035d08366a089ce839b0b8418182cc83570bb416682d30c6624d4520408b800a0934068808a833f27a44db812b14e1022e14590cb19fe067c0d5820d0116035c38882d5064e0732106c28f19fe1c5443380f3941a0b52045c28f011603ca0d5ccff1b360b8485140f393d20a2c67f81bb037a0f8c85183270662289c07989b6833f0a3c86582d304a61c2c319917719b20b3414581bb037a24d418783d306220cb419580eb033e27a45498a371442280454689b703560e4c407836d04221c741c782ad1fc2408c4d78a3513aa36f4139419f85a618cc8bb8cd92196290406bc1bb037a067a068c24d000a33fc2f683b1041a034468881a281a3035c068828b21960ec42f68cff037606f47ef820f2146428431b87110e2a1c5c1298f8d1fc63f947ee853d0fda29c4117c5570aaa15c421f420f841e0f8c166420f87a60a2c1d8830f07c645da106c24d0762347400241af85c60b320c7c2990562092a073c2bd00cd03563f68a191b1627a2033c1bb0bd217ac3758993142a3d6a025c3ad05a900160259123009600140338cff068a0d440c780d501ce06962ad83e6831f0d441a28cff060a428c68583e681eb03644b280dc81cf00141a8830f01ab0d7c0738a1301ea0e7c1ce80d481eb001419489f701ce284c14f832b136a06bc1968a7510220c441628a1d068a0d7403380ad037a09dc108886114f2232c1b483711381039e0028329058a012c066c2431b5d012e002806719fe06ec0de80cd01ce0d441af804b0526052c11783051fc5012e00280e7058a28741a8834500ce02b467f818f060a0f9c124829b19fe06ec0de8d1305760af44fb89a714e60c6c02584cf041a03d442d88a2831f284c00280e7058a28741af8351019a019c05681bb037a3f8c11786bd061e06ec0de8311065a0ca453a89f7053e09ec459889f117a083c3c282de81cf03340028067037606f48658fdf01ce0eac1d7830b222e0942073c0cd00ce432c13c82d301ce001467f832700a6092a073ca2f00ce432c0dd81bd019a374c6e78005015a33fc5099117048a0e441178fe3060a039c4fb829f04ee22dc430885b031e28741c183e705760af44d38a730096452a0c7c3670349039e06680672196091413c8cff11fa0b4a066c06705160934033828b00760014181830910aa120467f81bb06ba0d141f380cd1f26403407383c101b20afc0f784c881cf06ec11e8a690a7a4022066c00506120c0c67f834507ce0d74033848110aa0a2c88b880314f6284c36586c514ae29cc161896519f900160338cff03762894066818f04fe445c15580050902215489a814d049a09241a88d130aae200c19a8a6914f626d43a7812d1f2900160c782ab144a09fc509839700ce445c50e8313019a06ec0de8fe51fba0a9438883e5049a3f8c5a9833b06a208bc07388b31186001417f42a5837a03340dd818f05563f74033827f222e3f9434582cf16a63e3419d8351054a1d1c11780058a7a001453442ab8e2e0b42002c0ad037600140de84e5217e155c0c58c2909560382117c747037a06ec7f28fdf100608ba152c18f019a06ec0de8fe305471c44168427f831e0334033828b051e0a4c1688279837606f47ef87110e2a094c128cfe31fca08be3f68a7a831f0b8c0c7806719fe07361f190a2833b0d44126418f819a019c0c7832f19fe09341a88d14831f28945098397015a06ec0de89f7053e0c5413b88b3113e230c1078301029a0b8c17887470cd206ec0de87a11fc21e1453a414d807607e2066c2ed0199035611789da819b289403380ad19fe0734166835101aa03344da819d1166039c0c78a132146090c19a814c831f33fc0de8277031e0a6c1f3419d819a26d451282cd01aa0d7c50e8313037a230c1808747033a0ce41b58a7513b61d2c117c3b714f5067651282cd143a0c4c45e8351039a33fc0dd83e704ae0672066ca25059a03541a88a1d0626073403380ad19fe06f40d780cd21460f9c509829b04ae09dc503814d10c20dbc16088cb102629ca066ca25059a035450e831300ce02b40dd80cd118a230445a916301ce063c5098243033b0a94503418f87b606f413b829f05460a844fb8a73134e08bc271870281cf019c05681bd0d7a0a4c13f8a1281ab0d7c1a88067072e0e6c1cc8a1314f6276c14985f9100d03361a8835d037a0dac17f89db025a068c2f98a6880cf039c03380cd05ce0732066c0e705da019c16680d519fe0d441f380e7019a090c170864b218105360ec80e98c660b42033c0e7019a035467f83ab045a0f9c170832900ce0674517406781aa03341d58cff01ce08b41f3832d14ea20440c789db05c20cac4da8a1d00ce0d9c1c980e9029a231c1a0422d868a366a0e6c345059905364ed81ab019a0eac073806701aa33fc1f3831105c20cb41948a1d14ea084453c814d033b090c1658cbf02fd05364ed8623145e27540a689c10ba206220c7c3ab19fe34440d040e7837606f40738f4f031e08b4693830d047a29a47a28f5f0a7a3d5a0c7c1bb01ce3d1407381bb0c463d2c4ed8d85037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ea002c05f000a0d7c6368c6880bf05fc002871506be33fc02f828905020f9c18182d480bf445c002c00519fe06ec06680d701e6073402f82ab03960d44068817300be06ec00280cd01ae07340e58351068a0aac0798cff05020c92068c05f0376001406680d7039a072c2c1806705563894079865f0cb20344140824319c5034606680d7037600140e680d101e6199432f9001034a12cc02f81cb06a2198c401819d18f228520d2c1bb1ea9034602f81bb000a033406b81cd03960aac06880f280bf06ec00280cd01ae073438b858309fe019c2b783f5033a03cc67f830303b20a2c24088ab0076038467e80110bde069426b81ef095e18ac26484270a360afc02f82970d2222120ecc1bb01ae03340ec8fba841f197c6b986e683b306ec00280cd01ae073438b858309fe331c079830d00ce0fd40ce820f1f223d540c689e903b21eec3d69001139e279c32f83450e56313a107c1bb019a401a0ecc7ed200907367dd819fa00e16347fe419d81ae03cc0cf819d051206820cec0d7033e06740d0419f81e6035c06681bb090221541db9001033e17dc0de880b0c6e045c06882d0837b0c240d141a58902135456e84ae833f00ec240828b19fe285406e84e305861c0c32c81171af20d445f3418f957214ec7fc417f868a35aa0a6c35122a5034614580d1029905ce0fd88fd049103ce0668c6881af00142c18cff0c46035c0b980f3075a0f9402990a682e70b8c06bc35d000a160c0b98623019a33fc0dd81bd059a0eb41f2824b05620e241f383031fb5033667f8d11019a0b8413080d7065236ba06bc0cd01ae0b8400281bd0556022a08ac0332329035e0d281cc819b33fc066811522460d141a883e704ae156c0c787e90e160bbc06b822b02fd063e0028583037a1724033808a822b33fc68840f3800a160c311835d19fe0b341f2824b0762014a066ccff019a095c12e83e706a206741d582ed059903361168cff0efe092415b8caf07cd022e809901d0b1a3f0a033c71709f90016033808b06be0d441a2835d000a33fc08880f307ce0b841558329019a022c1a8834519fe03cc1f3800506ba0d7c088806705c20aac195824904be435c08e802f00cd03ce08a808b00ce095c002835f068a03ca08acd0b00cd03ce15982b701ae03ac3bf40d785de193c0ec4067837a06ec0338fda81a30d4467f832f02963452033c08b000a05ac06b808b06a20d1467f80d1051633f4033830303de0f9c15f84c880cf035c0688cfd022a135c240828b00ce44d425740d781160d440028cff0196084c146865f0e220c340fd8d15065e0b42068c08b06be0d441a2835d000a33fc068828107ce0c0c06b860b007e396c155811081af022c1a8834519fe034414083e70606019c1af835d000a035c2d080e785c60aaa06bc3030c3216fc088871709f60aac2ac833320f10346033808b06be0d441a2835d000a33fc068865f0dce28cc6b9800b07ce0c0c0fd8335065e0aac57985a121ae45fa068ccff0aca035c068806701160d441a28cff0aa6156438b830d183a198c3bc81fb066623f46e540d780ce022c1af835d000a035630c85a281a3019c045835f06ba0cec67f81bb0356034424880e709aa135c269811b01e6035c06a8f5f1f2a3efc227818d13d21b144f040f38376275c5388a1114da268c36280b31eb503560dd80d701e63d1406a8f9681e706ec2a18fb91ff62bfc7a940e78aca12da068c1ab03760ef4073406781160d7c1a8834506ba001467f81bb0c1e17a42f585ed0bce03cc10780670556034408a8e2f07f206ac18183e70502039e0c780d7142a35444c98f530fa63d1206bcf93201a150c7fb40d181ce022c00285e90bd617b4079820f06a20d141ae833b19fe2d4c12480d707ce052c14280d081af022c00285e90bd617b42f380f3041e039c124835d16a6019c15582fb06be0cec0dd81bd060a0cac1968f8d1fc608447a7829301ae067a108c751031a27a43a489e281cf03cc04580050bd217ac2f6820f18d2022c12180f300ce0aac00285e90bd617b41078351068a33fc08a830307ce0aec0734067811600142f485eb0bda03cc107861306a20d1467f82c5042e090c47e8211022a0fe40fd81f90cb200dc6028c8500cd084667f8211057a0c9210bc2e3011600142f485eb0bda03cc1078351068a0d7419d8cff07ce09240a58285050203445a94211837606f43758a151fbd083e1768351068a33fc0de82ab04c236bc19483e705660afc16080df13261bac50a82171ed506961a8834519fe156c1f3830306a20d1467f855b07ce0b840d281af8c6e0b420d2c351068a33fc0bc800b034a18cc1648dc903ba090c10c8d14834b33fc1a2835105a20b840d241ab8e220c343318780831f06ec4eb8a5114e2284436580bf1eb503ce045835f06ba044400240d1837606f47a78fdf04e20a6415b8f8d031a113c4f486c313c1022e002824d01a2022c0d7820f01e6063a0c1c3e3033103ce14882850f5206ac0dd81bd1e9e33fc7c68211031a3edc0c1816d04960f9c2e280f321423f8c106870b1fba03ac29e859d0bd6179c5378a710f5e28b2108c1bb037a3e3414887a9049603cc7f1820d1fba14f44eb85e70aaa18642ce420d839643b40cc40f399fe1c440799176831f06bc002824d01a2022c0d5820f031e06ec0de8f8d0f520f241d583b30396) (ReplayFast.packedGroup 6 0xc6c03e8261049e1c1c0a483eb036a06dc6ec844f05ae0484291835f03490c6e3238b9a811f382404781638682358a0b0c01f10f9023e684808f00fa371a047cd091b8e21847048d090c2e187c2d1831b0d5a06e40d98cfd011e00741f58e4d0aea05843ba8e3882c3369c0d981b70b1a1f6c5d2812b15d9023e6d3801d07d606e40db8e4d0aea0e1c43a87751c7216343ed816102c6023c0958a9a8eeb37c438b8d011bb2234c71f8c4b0bb2390a18dc6170c3e168c00e83eb1b4e0c6c6e38d8d031a229c0ae871709fe024c29684b91a020bec6ec82d105ae1dd218dc01d07d60c6c454cdc71b1a229e71c8da70646393218dc6170c3e168c0338501003a0c6a452c53b0fb5228e29e87da914306e40d981b516e62bec0478aa290fb34046ad48618676185c30f8069036606d40b685a28b4301a430b81b3036a187c0b685a0868300a40dc81b506811eae00587f08f430bc436f46ad87e61ab23bac01b089d0d0605283410fe11dce14684b48dd7192431e442984c23222022c3dd037206cc1f081b719fa011401a8e9d10c21bac3b9842921011bae4308045006a06e40d98cfd07ba0f8437583f50e261dd47368c6304711dd633380448ee7011401a881c8dd70d7c3754319837206dc013846b00e1011602283190c5f0fcc32b86198e2a450a18cc1b9036633f46f881b9036633f469e80450c320c643b9803d037206cc67e86250c2e187c684835f0c5e01a4330859f0a9a28f44e547739c7e358c00a8b151bb10c6631483e10e060f7411f81b9036a257c314861f04c2192c35b81db0066123a022cd3d037206cc67e83dd036a0f5c1f083cf1c3e228438688a3063236843b9823f18b2112c1048aad163601146ce895f04c235640468bbe808b34f470f83e1079e0f741eb83190ee6316422581b911421c3445181b319fa08fc6d08209155a06dc570804516291dce356887d11410c6643083188d5b003c40e43199a7a387c356844b07da06e40d98cfd07ba0f8411f87a10eea0c646f080170ee61eac1c74773837206cc8418ad703ca12448b043198ee60c623bac31907ba0f8411f83250ee700cc3288df88d5b228438688a31a7a06e40d98cfd07ba0f84430823f0d5a219c3b9877504c20c923bac1b3036e2d9a3b9c1b9036e2aec574804717d91ab638686250c2e154c1fa887b0eea1dcc1af8867225a1ab43e6486191421954386835f00d221848a148a38c4a18a423b909b08e122860dc81b319fa0f741e7830f113f1c5444ec35f05a921ee1af81ca8b4b0fbc2d2486187ea0d8c430487786ce248240ec617037206cc31480db103a0362430c6170c3e0fd42cf41c3840e070a42dc501083120f603f81d8906301fc2c687da9053357c00d8dd4904b1404677482187da203c0f2481d852612ba407d083071d0c9640783251bed2046472885d0f911e866f687a11a61203e10282091bc11f6e1f787da900742241b447e1803e071a3edc6f509dd1bc61f686f08fa7191459847bb8cb2450a3d9c1b5036e148467a47af8cb22e7a3d0c44b1bed1d3e062911d03c91d2e2f081c6830b142c0c24749840a0792395c07d03b11c7622c894a8deb002448446f180121f6a375c617036606d430f806902da167a34dc53b0a86395218cc69b0632380a34dc3191c22112c699467d8f9221741b9462f8c2e187c1e78069041a167a30ec421001223a230cc1b9036612ac84843638c2e06cc0da861f02de05b41b1859c8c1f0fbc71c460787da387a2f0c3671119176634e8396800b00145eb41d9800a07622e8c0050cf9173e002898c8b9300144a745b1800a2c222d2c005137915d600289308abf001430344d5800a26fa261c005164112ee002861c8973001458844b7800a4332250c005122d113e002908e8793001446a43a1800a23221cfc00513010e6e002883c873300145274397800a302a1c9c0050b610e4600284b88143001405041cf800a073a1c7c00510410e26002881c870f00144124385800a20a21bbc00515e90dce00290ac86e3001434d436d800a24aa1b5c0050c5d0da600290fe86cf00148794009800a002203cc00500f10d960028bd482bb00140ae4343800a21da1a0c3f7067f18a430f8c9c864b082c1048dd08647001461743218cc2440a18dc00513a50c6669b8d450892389a06fc0d901be00f425742e18a4a149c315421986320cfc22c8759022906be3858c3281d3086417081af01d2077218ac6430d2d0c4e2f7855481df14a432680ee8623112c33c8ce708450c0617d82fe80971c5c1d3804a85ff0bb415542ef861a1f8460e42df8bd608f216dc6630bb10b66331830d05910b3e2bc84fa859307fc1598200855b00fc14381fd05823732152c52301dd0a7e37384a71009039e18180e6853715d42bd84fa85231c4483c81ab0ae61d620d7c00b035e07fa13fc7110de909ee15f810684f30e1c3f442779f962d94822425d856601ba129c3a3061d094632881da845b138c63d422b8e160bbc2d24217858a1ecc03342118656363a0f7c20908960a720ecc3ef21e506ee3858639001e38d20c3c32710ce061c88b41a58fc642ec3e685eb0b7e167a0cec30505c60b420c4c63b05a20b4c1948c0e823b047409185cb031105fe38582d282e7195c31e40f38b7e17ac31540d7850e08840fd40d180fe2c9a066c29117dd017e7e390310b1a)) (q (ReplayFast.packedGroup 6 0x49223bc571084e11da461c0390a82116c6134103856a040a460c5e9096922f638484fc916f0ecc402459d8c861c7485e908b00160cdc5d18baa81e3197407844cd87460d8a1e8c5eb0b3906be26683d0808b01140d74793866e06d21efc70907bd1a36160868d1b6911c618f879283ab11c425481d48aff0ce42c0912a834717e40d1406380c615fa45ac05b0afd22ce2e384d9036d22c62c083390f450f462b5831d07a122a6387854b09fd0e961bd83a50369229e320870b037618f21a0c28d049a197c1a683a306810946019803f0cca07f43b6811504a222861d5860690fb1bdc372486d8016071c20182d7133121ae00f8b7e90c314540db447789a611da417c3ed100630e22d7c51f0b5d20a600c801d1ce92076329863f16811fd63cf84770fe3153c22147b5a03e082c7ef47b3900610823d5c4a3036d166e401842286c300c4290860e842f166c8d6821706c11dd6562868b06ba0f94171877384960eac029475f8bd207523a1c665077a431c2f481b68e6b17b42f9823c8da741f487e81348c4f1a7431346ad84b20a0412246a3843e088c0da446589a2119420b469f89f620bc27f469b8a3e183a343c3f50da518ae1e9832f02390ff622383fc8c1f183c27d462983ca439c2124625801a18f230fc2d505a2456430bc37b036908ae10485b4808b011411541bb808a06ea307c04510d5181e0228aee819b011406645d9808a30da170c04505c116be0228c60830f01140c340f3808a03ca2d0c045187915b60228ba6891b01142464565808a2be22a9c0450ebd14fe0228aaa899f01143434179808a05e20a5c0450295120e0228d1084d301141344469808a16ba1f3c04509050f8602290a287bb011460c43d7808a11a21e7c0451a290d8e0228d12869f01142b24341808a2f9a029c04500a50c96022834e84d701146114237808a46920dcc04511f906de022862a836b01141f341b3808a18c422185e9218e13ec3e286a282a31a741b44129803221b2052c66512c224e43c280a50d7e19d43398203088a1db408d80df85f614b43e440a58f0a00fc3328961127232cc3a9852d05f611043b684451591024e13582c104a1022684a8370808b34240224071888a460a034c6632205017632b9108809319443fa404580e2387c6e386170c3e02242d180450c4a01c42ac8069047a369c34d81b3036e01245788baf0252037c635404980e2181c30b861f0112168c02286250ab20f3c034823d067601744538da70d360f740dc81b3036a06dc6c68cfd061e01245698b2e809301c430386170c3e02242d180450c4a15641e78069047a0cec02e88a71b1a207401a81b9036633f46f883dd061e369c34d81b702a2053c0498b8715b62aa402482fd1a9d0226044835f00d1024e02e8da70d361bc2046c3f10dd50226044808c80e334040db808d0372257402286250c2e0f741f083cf012615541a0830f046e0c9405280711b4d0d0630b8625008a024c2aa81b7011a06e44ae81b30c520f8467e8665007e0ef45f4877311090c9630b86250aaa06dc04681b912ba0f741f083cf061e08dc1a080a5864a190c32b84591756029434b800b0e161c7439a82d0864b0c946a28d2f040e34c21a0cda7036606dc4fe407180e204bc096913a80e3369c0d981b715c604a45b4404580e202341f880450c9232f2022c071008a02341f882af8c92385a022c3e1079e011483b40df858a037a038c08d07e20abc881808d07e20abc04985a118fe19840388dc6867f200c4294071868201f419d833f00e220746b182430f550d0602e834107da0e144828e391b4e14ec7298e4c868301747118e331c560fbc2ec433f8c1e0174454431987e223aa157c6490119037e04680310f69024e3d9808c8113185c30f87b30b3d0176046805d0026122c04940718c2e06e40d9862901bd017602e8013011a369c3128617037206cc0da81b71a020cfc00d80151a5e1ecc4ae83191bbe20a42a9803500e214ec3da8d83055e06340448cf11b7d0cfe680808d1b4e189430b83dd037206cc1eb83e1079e06dc6ad80171a4a1ecc4ae8319179a00dc2358c431052154c01a85011aba01dc29d8d550406211c70688e30d3d02260dc81b5165e022455942af9b4e06e40d981b5036e04bc5698089153101c66d386250c2e107429d8553067d01766808013011a369c312861707ba06e40d983d707c20f3c0db8dd90036005c6b88d250f6625740388c430aa620a4222853b0e5a2384472891d17ca0174554813515b60c5c1578203040e01bc01b8d5c855f19dc33c84cf055e15b429f405d836e02340dc8dd90036005c692895d10520f3c1ee83d707c21ecc6218d711b4e004c03884450e5a23a4878853b0c4a185c2a9805d011a004c1f8801080bb06e402e8037006a35746aa8207024e02cc557433f837206cc0da8aa901122c32038c1b9036e01dc7358070814b195c312861707ba0f843d185550d2e1a3c08d8236811b187c314808d014a123a0b1c7170a4605861788742814b0234014833f0fe10236704808d002600740b08093837206d4052408f8a760d92046c08f036606d40468b6306c502366e3808f02c60d04022807d1b4e0fac31281b50c3e06dc6c6818d011a22841308dd9089e0b5c09086df0a5502360dc81b3036a024c583808d154d024e0dc81b3036a024c0488a9c8683) (q (ReplayFast.packedGroup 6 0xd643e6824d0766014a006c0730fc61c1c00687cd02d628ea006c0730cf6003c32387e30d6a1c1c39d88b906660eec0d18395001a0c9415b8c30801b01cc38386470fc61cec18d86b509b619ec3f2800d03461f440b385f914f101ce38386470fc61cec35a88b900e60b143e887cd0bd60ebc3b188090df60baa04ec5c10bce06da039c8b90e0e191c3f1873b06660c6c35a867b013a08b4039409d87ea0fcc26d87e30e0e08e404e87cd056a17a453a84af0df60c9215ac00f01c2036c15a83a4813b136c1f885c1091e0fd400783bb0bd61f1c06d859f013a05b211cc00f147642ec1dd837b0752038406d82b5036908b61fa83f30aae15cc8708761147501ce18d86470fc61ad426d87070e76185c0398b790dee1e6c57385c1036d01ce33d800f0c720c6c32387e30d6a136c383873b11720ccc03982c104721c0c51382010db61f32039c7070c8e1f8c39d831b0d6a136c33d83f307e208b4007800d00e61b5a11cc00d0c8e1f8c35a8945047108b62be846e80e701cc03a822d0b02123236bc67b07ea0fc4006831b0c8e1f8c35a84db08ea1b5c2e0848f10da167a36bc31b0c8e1f8c35a84db0e0e1cec45c8333147642ec1bd83a9036a1bec60246178cf618e418d86470fc61ad426d87070e7622e419986170c221fe43c087a48c2f191c3f186b50e0e1cec45c83330e02185c2f587cd074a092230bca3b21761ffc30b467b8c8e1f8c35a87070e761b5c33d914289770fbc25d46d797860c6c32387e30d6a136c60286d704911fe630887f894f306dc2c0811e94eb17042f4859e9007125c34e8803084929ce330854d087529c65fa8a2e94673074186866314651dee1558717047a33bc3bd87810caa0efa06ac5e701aa15621f1c327058a0f8c066824c830f21ec0c386de918f0d741f288c70495203640684fa8c2b008c30a42eb85ca0bac0da4a1985e205fc1ef85230a1e048404f8a190b8a31c24e1c823120e270a269ca0f1776134c1704229836a09a411481d694df1c443ba4a6d807a3112534c35d059910a601a80f901e90d2e214868d1bf5098e1e9826306950f0e01f866503f909be32883c309160954137868d0d6d21b60c080a28b3b195c22c86430d222c3c3cb85790b39054e2a182fd02a520fe00c883f21564254028813710d9176622c85d894bf0fb41cb483b9076036a52dc3f51d2d295e1d88d1e8ff715fc09147f98ff21fec3d283db0e0508e616082388f6b295c3da8eb294af08141038ec894a315c42b98b98842b297c10a8b60949f122424281b6894b129401e8455087922e638386471171292610388f28ef7072c3be877b0cb6032a523c00b0bd217b40704a4187de0dc251dc70717a128de24b8846867f0fbc19f4a35855628ce51381ca945f0fb41b5487d8ca621f2516c4470de106ce31981b2859f18fc31a86330c620a5c1678d468ef31df43bc83a91625289e16482011cb60e92512c64306c12886322802f06c528760c08cc2943313c40b48120942b13fc27e8a138a9214640db4a1180621944176836305a1281e3848a06941b11ec18d4a078c9a0d82500c0330e3927f631886370e811fc633087f086933074186834905aa032c14848ef888e23bc5b045d98c86110421f84650c861762189c441062610fa4fbc5bf036d22d601f8643116927a638b836093cf460c4f1c63309f51eae25387aa93c314f45a58be293b700e48588791087d253e318893489af08744a740cf89ae033a4ebc2f11cc527561f98eb893a70bb48bb48658f9204d40f9c86512c5076e31b863303fe07740fe81f303b5273e07482ed05a60b442f1855b181d2706178827e935f006400f89af1d4926fe3318a84937b179c2d149b787460eb40b649b587e62cfa3d9c4470f6526be130801307ce10a44a28010934f111c61c40e9860603a24d1c62122d1237638a88dc85b31c440ce803704fe198c18682d905aa0e94100499f80162666330854d132713fc27d898f8886431c2f485bf1c6206da4c6c69d06d50c5e18b812d0279262e2f484d1036d1e8e2be87a293030fbc1c745d98bde17624bbc643004e1a3c5e68541077215bc2e385ef08ca06da4b2c6450ada45120b9c3f302e50d8e1d181df03ba0ca41b1495f8af22e0a37ac6f509d507a61f881e88283196c0a048dd86be1dce169877305a922d65d58bd308b21e462f789348ecb01fc0c6853b217d19fe19687650cfd0ce6385864d0e820fc4018849902460ce445a80108cff19fc51540cf819e1e42466c4d7036d1dce193877304990b1e16282c711b9228646681e483e707cc0fa88a092bb19943b6494f805e30aa4a2c6351289131e13084c6928b092c12481df1b8a0acc1d247df8fbe013a49ac031082e460c26882e089c7138c26e86b88dc3140437086e4926324c42238c3a92632d747e6492d80ea01bc270846e924f00a40c0892717f2346c0b740c98df2128c6e688b7019124ae226820b0fc242d433c48ef8a5a3134201434b849609241ab834b11dd248610387e0922f304c20f88990e3e24b247ec517036d23be14081b491d7165c60641b3836613fa46acfb30a9a3e92406c80d023d233e0488a88919b02dc02747fd8ffa028a465c24f12a6404a464c2cd0372092a463c2d32142014a462c715235a061c34543b5856a38120d1c3b5034509e61608329036903ae0758279071a) (ReplayFast.packedGroup 6 0x24fc2a180f70522239473f885d006e1a143aa4103821218cc31881510622191c00f867312f23c947a084471dc6150c37082150d62223449c847b0a0213ec27e85e70ab2188414d85711026080c1058a7b020631f2409c01f0c66071c656867705ae093c37782d30ae61ae2339c31102a204243398f270c7e3cec6be8d7b003e0fac0aa88ab1daa12dc4638ef28ce718fc1888109102619cc76f46e18c6643ec4118a9d084519ce76c84470ce643ec41184230db614b44124673888e1e1400f86311272258451786790ce6082c3778e73006e1f4417d87c90ea614b43f586bf19de1b8477048138c7e3cb418881090f0a3c7c2a1844716c22384472891d10ba19e43e482fb15351d6e31987d105a200dc16b87a51cf51a1617d87d0862305440848a85128e192478d8f0f0c7e3c542a187850522200c73c410380ee22ac081429184160c420a8c1090c660c3460e82ef05aa05441a488a910f60a42278cedf0fe639ca148c1090c8e18cc18682d50c62206c15688070ef20a441998685036a0a0416d434989e206ac15680ca82a318cc27d8647021218fc0a8830d183a0b5414883a914da2c4a0a8c63309fa191c319834882133c0c5578109040e204c32386491e4a3c3c0a88f2103ce142c31988991122241c3ad82d705a6231c1af8eeb09da3ca20a8c151115d1be61a2817d97fe06d20a8c6491e1e0fac10386331122225c84190ab123a217465687e1049e0b5c1698ab91e4e06740a88f23049243a4066415186be054479440f38c8e18cc3188cef09fe1ddc28085170ae603cc065817d0df2324a55cc6491e1e0fac3238f250c6618c43c287c90cea1d4c1b4852d0dde1fac35f8cef09fe3c8c28b85730dca160435c4ab7918e3ba2409c109155e2a9c4578891123a42ac44c882321e2081c32384470fc21b6c33b867910261c7c6ba8154956709c45ff410982122abe31f8f2c82133c0c17d8633040e2abc00f8f1f1566222408481c69567420c0f28271124a42243198631088e2d8421086790cee14b424887830e9a1bbc363877d0dd23cfa557c2fb128e0bf43248a850e3218cc7878f1b05a20fb41718aab8c660b4416b82d506f619a43188d99075206d45558aad86be3c7434e8f17019a2ffa555c20712f60ddc13890cf173a070a554c6491cf127464be89d10f912a9e3248f1082ab237c47484470842108c0aa86db0bba12f409d85b30aba23d2551c4b91da52a762968c4d0db529460118a50953718c4101820b03fe00dc73e4a998c6a18c43198c631df52a4e01291d4951b081c17e88f2950b191c3248f1894f7191c7404a798c8e3cc219cc2f1067129d62248b9494b314e451789071ca50ab61868a6d18fe003c1a6429f998e296213cc631036a0ab414381fd04f20a7a536c28d0c660c3416d82a305aa0cbc1a883ce94b33794221434785d20d1a528c6352119276e2a681b2933f0cec3b9498b911a226435745e18bc229fa183c029060d231e319881b118d1c9629e8b74858f0b5c39282c68fa318cc318860b8fa20b4206fc631007e23dc06f81b283db07b421d803d0cae00e4305823e930f0cac895494586520cbc155491789ba0402443c63305ae221c48b487780fe1622369c63f188d161e3518c7c848f18cc195833105a101ce03982d08373091c0dc82d2817b0d440ce81b481770fb405d86d3026a33745f280bd070902ee1f6858711d2109405f80bb10ed161e8788587017241f2493c631061a23de01f82c90c66187c72d82d0917f19943b14791807e199421f8791088122f624b81f087a30c0c0da416d876e05b40ba85c507a122e6223861c916708cc0da486d8e3e1d52153c4570a8a1102041c083054e3852414c3351cb9205e8418817024d203600d8ece8fb3433c5b843a7874e03621eec3dd01f21f62404c80d0249200e31a91d68fff1e1452c87c88ff3198401f87e584fe0c343e8ca2705a9065e2258209124a065a3e6c01711ed07562be8407130e00f40ea47438b7e38c43a1476d843a1db23e3c2d306c60a8a266c02f0c8a0bb44e98569054613340ef47b580620604493816f0c2617dc643843b00ba44fa1fec44707fa314421147a58416005c0e340eb8b8603aa0eac61303a918761f6861c834b069400643dd85060f720dfc1bf0f691e6e1f6880285230c34148432387de0c8a1cdc3eb07351d9e15c91be8ec7116c4ed42cf8c8e0b3a19cc52906710d063b883408e8700fc3a142ad8cbe0ab2039c32f00e51d863298a508df7147c45e44c78c96131a37ac01f105111963218464812700cc04946db803e100a36bc65d1841083e140820e8cf7194c5cc40ef85e203ba06bc65901ad185e0128afc8c03190458145f9806e22fa266c329099917662558a6c8b3f1c3c4cf45818b82262a2bec577116515ce2e187668ac319646b0455f8bf22cf2240c4811a2d136e03d8ab6899f005c30043dd806a0f72246c3ed0abd0e6e00c839a88df1174267406b89c201ac5a743bb9c320f0a1d9c3e700210ebe29d8398869700cc1a581a887070fbc37a43258cae176218bd08908460136841885f026601340f342c5848208ec1949134856f17bc2f886ec856b17bc2f886e48473158418b422d8be22b920d1c03501c105ae268898b046e28ea039c2b92301003645c800d0e0e191c3f1873b066601ca0b3c2bd0e0501ce1c1825b036a)))) (q (q (ReplayFast.packedGroup 6 0x1e8e00f8ad08f27191426546e1948a29ac370478982ee02523adc6110bce11e421d440185fa314c61f875681130fac04484008e871d0c00d80151d411d0e77b80171cf11c8e00f80191d4d1b8610486768bf70cc42fd46bf840a1f82230c461036d0a5e14b832d0f461102339c2b90f2517f63968b6f1c1916d638b83f311ee18f2147c3ef2061014e141828f00a60e94125459780c216122acc6331bc6319c16a45518072276a07dc1b507c203ea2a3c2070d71064631984b903220d0a07dc03501f603d2271c9451165114e24b80c687c7161c0dcc633068a06e2167c281068a06d20b4c50b0bfa25f20abc6330c6232441768b5b04860b4a089c02f139d040e01f874281e70bf42a180af90222d82031ca9902062abc03180af150a191c4938f0b040e007c1f580f302260bec18581e7162e22641278367118e43a41248ef1036a0a0c59241138c8e19a44938f0b040e18cc16a82d10a8e0dec16b83a9036a1f8444490831566049a079c633033902be0318aaf0206249c05780f312ae044c3338aa882270fbc3248f01040e18cc00b819d02260bec60987cd162e420c16b824f06d20b4c8748aad0179044e3248f010c8e2aaa079c0af0c92040c55786690c8e018c4938f010c6618c48ab89db0b3e153401c8cef155203cc16787cc81e718cc16b82ab05a60c142f1816918e502be0818aaf00c6055c1f180af0cce03ca057c45312760a6c103801f07d611340bd8677099e0ddc44490ab1082420c02781270d820e24057811281e7055c1f1829b040e191c33486330c6239fc2a68cef01e6222484188af059f0bec168895f159d03ce3198cad0fc2093c16b82ab05a60b3c0794453a19e43c403b43e3803e0fac49386331e0a455c4ed859f0a9a00e401e8cef1cee3b34280817b0fe6237c16b819d096e0b4c2f181691dcd055e333850b02ae154414dc8db11be420c867807682af249c78140778c66081c45784f50fc1018e3238aaf0206018c10580770cce3a0203bcaaf00c6081c1058077020618c43338e83155239dc3c2801f007e23dc73982fb0a7a270c4b0875480c7040c3338a7900ee0fbc3248aaf020618c40318f1b15523b5c29e872f1e0223dc17d87c912c2218c4838589026a13bc0ab8ab680c701dc28586490c8e2abc33481030c6a18cc31883e31d060a6c22687f31e1a2e4c16b803f11ee14b400882d3060611044e580631c6204845c78c0e87c7142c3248aaf020618c42da8e730a7a13ac2ac890107c624944ad803f11ee0bec3ff407780ee3caa0aac91d2156113410584cf0b69037e00f844d110e24aa03bcaaf020605543188077040e2a9c46380df05f623dc78140df8a5a19cc781407782aa114c799863309fa14b432480770b2e037c2718f110ce70fac00f8edb1dda12e44558ed089c72abc0aa84531e66037c29686490c8e19cc79840df820618c417d88f71e060bf476d4077955e040c0aa8f330a92151429686490c8e18cc31881b701be01dc17d82d105ae138c3c286e11e020fac3f0892b111242ac73b892512b60dc401c845f0cea32cc21f86bf09463c22370caaf0f0a18cc17d82d105ae040c31882fd128e1f8449586b9111239cc84189250072117c0938675087e1b042518ee089c73b8c17e8f0a80ef037c08181550a9215140db8aaf08a63ccc31984fd0a5a19243238673150a3b8c785801f18a62a3458b889911220b5c12788232156247415582d3074615cc18784e3048e0ca403b885908f6204a03bca85088a113403b8a7a8ce718cc3c287c912b2258c855891d21e219e40f38f01089a1f8473b82d705560b4c440825281bf040c0aa85490a8a06dc55784531e6618cc27e852d0c6223dc17d86730a7e128c37080df12b2247c46385a3058f0b1c36f46e18c8e2a147718ed307d6007c25c86e1042e3bc2339c631020623dc17d803f02aa15242a281b7155e3ccc296864719ca11142708723150a0fac463801f0ce51c8e3c280df126e19e2370cf430b623cf235cc3eb06e20ddc85590f10fc21a160f382d705f60aaa229c1030cce114a339cee31de220ec55144538a02055429686490c8e2abc2298207053615645428ee31d022f146294559955e1cbc4a3822b1ce5114e79981550206114c28085490a8a191c7988aaf0c92040c31986310f0a0f8c01f80df12c2256441190ab123a247c39187d50aa22aa41058a89181a19d433c824f036e1bbc22287890d7115460bd8e7c87c70f8c7804155820619243238aaf036633bc01f80390a0205521f1c7d71ced0a6e78d8f411d06007c22688870fe505567888f311cfa3c0c1158f3282a30b4c1f182d48213142c29e838282072abc081810902a20a6c0aa8957128e14ec2a8830d0c923c6a2a8c6330fa20b4401b82d7155213c63d283118aa22d7a0aac29b02a2040c0848647088e055479b8f41061a3b8c3e88985006e2384740820b107d055614d81510206042431983111ada35a479c830d0fa20b4401b82d71cfe1e9486781548623111c334850b127e18cc772830d0fa20b4401b82d709e10a6e0a88103021218cc7938f210c8e19241868f251e1e1f44168850b006e0b5c3f98e7a82a3040c08481511e42191c3248f251e1e3b643c2850b0a7a315448088ff12b642ac3aa82fb0eb5054655381030212191c2238f31042a054476e42158a162e5a0a8c785088e) (ReplayFast.packedGroup 6 0xfac14781d5008e00f422084a9129d10461f781d507da41141f5828f08ae122429f41d587d60fbc1f681d5208a0a3c01e8bd320a61044222845b008e3aec1de84432026198482c8fab05fa107c3c2833920ad10461f783ed208a011c21e43b78b82171c27c41d587d60fa41f68411204a011c67783b712ce15dc84e81d4882310441f48011007a22aa208c411008e33ba1dbc03d08790e2e38b8772856700e421e41ed856607b2097c12b025e26444cd857b130d02d64d28a53016a27621bcc52109f10b862338934859308ec08042b5800e0394104874e854b26ac4ce866b135909ce0058baa84a3082c1048ffd04a2404a137c8b320890866318863706c1085e072899a83e717142fd419b8c9a1c2456c85c30df505861f5828f005a009c495410182022a04521866f13fd040608089ef0cd627ea080c6710cda28fa06dc4552306104c00580da81db0ccc5d140db89a22f6204ec7ef024901360148bf8808f01342b783eb01da14b42b7804d07d60a3c7cf854d2072011c04e903702021e1406d81f30cba0bf40b7803f201d04061f5828f0e260404819878503e60bec17e900f007e1f440ad41018cae1a1a04ec3eb009a0a3c32380470ade153481c8f9f0a5a275c17882fb03e61e0c1524047809a0fac147809d008e191c384851b0fce0582023c04d07d615bc02380eda06618fc0b9804d00eb0fac38b828e808f0fac02690370ade0a3c2a683790cd21e7c07680db0e2e0fac02680470ade17647b8865d051e153481c8785148615ac04e85a9026e3e7c7038e0b0a5a01d4807803f192a05bc5258865098a066c47a847c81db027402683eb051e032638985951819027609b8047009a0fac2b7828f0a9a40e47cf854906f214b40db809d206e03b481980c90e2601d48078ce50cca00fc29f816f1ee221940c682171f8d01d6023804d07d615bc147854d20723e7c1f4852d0e5e1bcc7f482030412318c75a8439004a01d2064c04d07d615bc147854d008e03b481985490192036e02683eb207640dc2b7828f0a9a40e41bc9035169a1fb406d40ed8c7e195c37f8ba881b719a43c2879f151d02761f5804d051e04dc50c404787d6013402386470ade10b41f48893051d011e2b7804d07d60a3c7cf854d207210bc216816f084e14b481b80471d6a0ee48198c5d0f0a219452e818b013a26b405a80da813b01841f58c49051d011e1f5804d0ade0a3c7cf854d207210bc216816f0a920de42968043008e06dc2c5809c808f0fac81b844520721174270903318ba1e143e481f3135a25640238918813b0fac0268f11008615bc1478f9f0a9a40e4217842d02de109c1bc852d08f218fc34380ed013a04020b7c3eb051e0bec17e900f12ba0b2438b89450c3d040602683eb051e15bc2168687084e10bc08080e501b7036c7b84101809a0fac81d856f051e153481c899b198e21f44d887ed206903b6083827b04e60f6c5f5409d87d640ec81c818b076e04d443e8863206a25848a7404d8ade0de41f783ed0a5a086423d84890916121404e81b70ba6153c2f785f10be6204c2a48f2b1f5609bc82b804d085a116422d896720a6317475d878514ba29dc54789e505c229944a385ab142e163c62f8913135a23ec07680b5093901361f78f2b000e000c672901305fa0ad401c803d1d7604047bf892b132a06344ce8fcf009a05bc4248788856b0fbc672901305fa309482987850e5e1bcc0f98ffd0406082409b803300ea3aea137c49907de15bc1bc8219090a12240db85491f56153c1f6881309161924217842d08b2116c4b38ebb04de0ad4385873a856b15bc1bc8219090a12240db854907de1164829854f07da204c04e85ef0be228ec82d842d1f5610bc22d8ebb04de0b843c5848b12ce1c6471d8e370ba60fac35282b520aa1fb45308a7d14ce2a1c2d584c122da1432170c3ef14ee2a3c3d687ed1516415435286e484df0fbc82984450f0628ac63a833703fe404c17e841e8433192450786490ade0de4018841708aa284c29482190ade1924018841708aa168422c842d126e0fa41f7905705c209bc8a08e1284df0fbc22c90530c92150475d8081088a0fac1f6862d14ee297452585ad0bae12f423f88f111f2243c24d858f0d7a1ea41378ffd041616e4346838a85c315bc3248031082e11641f7905308aa1e1482c854f05c108662b786490062105c22a85a108b210b449b85410fea0864170856f07d60fbc1f685d30a9e17c440985491e563aec82990570f0a29dc5478a5d149616b425e894708fa285c4788c5f11f226b4072849c8feb15bc3248031082e115422c842d085e111449b854106f20fbc1f6862d05c2153c40985490fea3cac7fe8ebb20a6415c10587850cf2292c2dc893b04f6433c46789ac928f0fbc13886ed0d96415249bc6490bde134a495c3ef1e563aec0728f7e8adf0fb41f7856f208922ce1f683eb0a424092455c3eb07da4094443c64913d115be1f583ed204a19241bc856f0a42293c507456f87d60fb481285e70a42019a0f9c13303e61d521bcc5710ade0de4018894c86f30fac1f783790a8a40c2409d0590a924132408c033098d1ffe1c98b6f105d13fe17d887a8207199427d810309fd118632b90c708c211023ebc66322ae153408184fa8bc3005c2f0476b8ed6378a2fdc1250bf6047a3eac2ed05451e9616a837b05a1)) (q (ReplayFast.packedGroup 6 0xf0c80782751ee200f435e80750abe0384254810280eb0fac81c809104e20fb481281010786403c13a8f71007a0fbc81883e900ea08f46778187002216fc81d8a470b461fb42308c8106ba280c81981d3040e3fa2080c3eb07de40c404882710202403c13a8f710e2e0fac1f69025007a0fbc81883e9047a33bc4a28187002216fc52384610b4632043b3868a82072b94126410187d60fbc81883ed204a025e38b810281230fac04883ed204a40d408080971ee104061f58091206a09c412683e907d60fb4812865d07de40c438b863d07ca0d7c080854d0aa2455c677869f0b7e31bc21d846f0257184c3ad410187d60d7c1f283ef20621c5c7cf80ad1c7a04042c18047047904061f5903906763f1c0c683ed204a19741f7903113ba084c376869f0a5a10d40b78750818715dc2b88cee816b0fbc29090448123011c04880b507da0fbc13740b587da0fbc6779044812309c402e83ef012a024405a80b70186115c0d4812f008e046c82a8ffd0166215c32e85d90dce04044fa857f1f560e544d9812b138d04be22b8541007242e43188e30818702d40488095008e04bc061840f04e20fbc82a917b1b99030e05a82710122053c02e83ef018641520a7c3ef029d04be02e80c5016e0fbc0d4811b047604040978417001611040a7c65d20a904be319864d0eb21e9c19682d0818b150431890b0816f0fbc82940b580ba024c05a845508b602dc319840f081a13ec27e8549036e171440440c381861ba205bc52100ba283a05ac05d0126024404a81a90c92150420984170a3e002c2cf879f0166040482e865d0dae284c22040b3808e046c11d40938a2a115c209841500161f12048c2710166025c04a805d008e12940b387030c920b0416180930a820f0c80081bf13d627c44cb80911e5e00b441340b3816a025402e80c5008e04bc01c803f08ea0d2c82e8ebf202e08247c1823b132e02cc05b89c713e617dc02581a6825f086422190c711820de2062c0c50cba04bc0238440825f197415386d708b6034c2538477036e146467740d3808e46a2062c05d0016148438d40b584e202541f79055012e0314005803908ea092415e83ef20a609c41f480b507660b12062c65d00ba011c32484430187129c26940b587de3aec1388251132e2bcc4954097808e236204ac05d0c86116420b800b08cd01761f783ed03aa02d409790451efe011c208809508b22eac02e8be90016404c38e85c7012e09d482a84a7036e15e433d409787de0fb40979045012a02d4023845900ba190c04b9055094e24d204bc12f07de0fb482280b5008e02545f4901300ba124431680970a6e09f444a894303ca1b4410186ef2115025e1f783ed025e411404a80b5008e2eac005871d082201740ea86bd1182195c7d584910d1e3dfc00380c5018e24ac3da8fce812b011c1f781d5025e3dfc1f69045016a0254858865d0cca198482a901320b209d404b8bc71f55025e1f783ed025e41140238095016a116c1598411216219740ea84b50bea184433290131efe415413a88c1092218c401391830a02198482c826d0c6e414c4488895123e2a44069905b02d61f2c5a39056812b02d424583ef025e3aec829804707da411405a81d5122e24ac04b8203012a1bbc16086a90186111408d842f0475030e00186770dc6013a04bc3ef07da04bc82283b7016902560ea8917008e04bc49589a5016a08fc20389a10aba102c204844513560fbc7958ebb20a63dfc71d8e3707da411423d83eb000e000c101804f012e210c42282a9109614dc49c80950cf216dc1ba82a5077a124413580c3018a26a42ed839d029e164448a891111ce24343c6850c854b080c09783ef088a3aec0ea892b0006013c4228899000e11ec7958097049e1b64809423f83aa245c097892b13560fbc829804707da411405a811b133a0a94337899704760cdc3288033083208fc1df82b903bd104624280b4876f09444cb412f816a011c0978047016a00c429089e685933ecc7d687851f6104be2038cee816b02d4268804707d60fbc81883ed204a07541f48717047a33bc08185e90b0223042be85790cba44846258c6308821a848198039059102d602383eb07de40c405a83b7025e08f4677859911f904be1f580b507de40c4023841107da409401c81d51ee204bc7cf8fc7031a10c421d84390c7e0fa48e24439876e11e489f8611126510c61f583ed204a00e475a83bd201e197432b8431206a40cc13a8209139a07b44e3441187d6011c1f690250886195c31b843d016a0fbc81883e9076e13ec247890b227d04be1f58f9f016a011c1f583ef20620fb481281d5072a104409790352352197401c843b10fa1bb423c86110f811046330870f0f022bac2f688a8825f0fac0ea8f71008e0fb481283bd201e09d41f7903120720bf439a812e816b0fac02383ed204a0ef480781d51ee20fbc818861309b229cc21d90390cba3e7c17e903504ea02d4097caeb0f82282a05ac3eb07da409402384d908763e7c1f790310c6e13ec1598eb509ba07547b880b5090e3c44072812f1329075602381d507d60fb421c9025007a104426883e9076e1c842474467808e2eaa21cc1d509a2011c2088439095a119c677841088cf171c430443983aa011c208852109a213e427d85e90b0218dc257803d054d10be61a897288230fbc20883ed208a) (q (ReplayFast.packedGroup 6 0xfc3eb852d0a8a152451a8fd705f60c2418181a91faa19f43e4895902b6247c0aa8e99037e03140648279199643a20dfcfd71fa60b1c59141b39f9e3e2c38b816f1fa20fd47e1863d053606fc7ea81c909f606cc280803902f63a620e4c52d0a9a1cbc7eb41bf9f9e06a638b83f502c9069e101856882df05bc7e741718d72061c591416f8e2e19a40b5c97f02e5059e01f802f0ac905861558363033104fe00181c7111a222c855897f120e24bc1b884e90e521ec431e87151fb104367e1874707e600bc17683c705560e8c1878a2106563f440918501002208ac01c8e98820b1c3c3eb41038c8205ca080c5211f8d034e33d887d0f062552067c0030a7219f2062c039036e1eac22f8c448187124437040c1944e0b4205bc1e7088e182205ac1b504420c3a04dc79708da1a4203acf8120ba125c823406b800625ea02ec5450a7d011e0018cba800f17d43b540038006093c1f583ed016a4094035807500ba18b400386310c6e197433286610cae40d480790392066033c83e8891112a247c548809b0d9e1fb481d804709f6140418d86bb168e40da04dc6310006093c02e80958dde1ada003c003049e0fac1f680b5204a01d40038095007a00fc7b88f9f201e033c83e889904fa026c060818d214e3f1a04dc3eb016a0fb481280391d6a00f47b8800b0006093c02e80e301ca029c788409587d60fb405a902500d6011c2218441218e33bc11e80c30189000e1f583ed016a40940358003201e011c04b400387d602d47cf83eb016a000c7f4804700ea033c1f6902507d202545058a050562097c788809b1d6a42bc01e8f71016e085a04dc3eb07da02d481283e9013502de07f883702e20aca001c04700ea0fac05a80cf20fa224485583ed204a000c05b895314fe40cc2318eb4812b01d41f580b5019e41f444890ab00d6000c04a86df05ae07241768fe8812b011c0358cef0e2e01d41f580b5019e41f444890ab00ba000c04a868b05ae38940e48dd71fd102561f580b5207601ac023823d19de1c5c03a80cf20fa225454883ed204a18b47e3869f18de184c30887350bd6034c81a8101088610f43f886570cfe40e481987ed14361b3c09f8094820301d41f580b5019e41f444890ab03c20fb4812803d00723dc475a818d14fe27344e48fe90756095c14c40d387d60fb405a902507d219748d486e5087600e431e868308f1033e1f583ed016a409403580cf0a9a034a067c3eb016a033c069d03905fa3e7a067c2fb07d60fb405a902500d61984387878119de21ec11e8ac50bd631ba062c5e913ed02de1f583ed016a409403a80030236403c4a98a7f20661a3c75a40b5808e01ac02e810081671ddc4dd8780812b02543618a5d0cda27ca04ac0b5140501ae0818095016e02cc346806b01a502ce02e83ef07da41141f5828f008e033c06281a90165034e1f7805d07da41141f5828f008e031408180d302c2364c49540d387de01741f6904507d60a3c05b8047019e414c0628ebb04060254001864906961adc7fe80b3049e11143ef8a88816f025408183eb051e0fbc1f6904500ea017405b8ebb008e19241a580cf1ffa414c10589ed01a61adc1588267125603fc4cb40d387de02dc75d805d07da41141f5828f008e033c829809506963ff4105810308ea0eec4cb8105202502de04a810307d60a3c1f783ed208a017446180c5025e043413685ef119902561f5828f07de0fb482283e9012a009c3c3409581a612441f781031efe0fac14783ed208a01d402e8ebb012a011c06780b702ce404c11d82b50ca2132c795416787de0fb40a7c5532089033e1398c10812b0fbc75d83ed208a0fac14780cf04a2025405b40cf87de0fb482280d30946129c08183eb051e01d44f686dd019e0a348458997202602dc082c161029e24aa069c3ef07da41141f5828f00ba034c005810508aa1cfa082c3ef07da411402e83eb051e034c0058c11016e230c75d803f2026082432e8075020a092437489ed0d4e375c11d410580ea0fbc1f6904500ba0fac14788c31d76040c069800b182202dc01f9013148a2264422820900060a14082814f1256013c4cb8445008e07b20a7c07500ba0fbc00180a7049e097c4a98ffc81a70fbc1f680d32089040e1f5828f07de0fb482283e9007a040c84c84ab0526176436b8a3d0b2e0372081c3ef07da411401e83eb051e119c1f783eb051e0fb48228047094a30141f5828f07de0fb4822807500ba000c82986491bf62b7435b88cb1ff9038685590f10d5d02d63368a8e81570ea44034091805a02aa03ac10300ea0fbc1f6904480eb053c081805d00ea011c06280b501c2422c13883c301221af41f7905320263aec10489fb0d8e1b1412689f314060ea43e18d94829f01d432480b500ba1aca081c05d00ea011c080409380621484080841508b600c404985210a92105420d8455084e10b43198a1503e606da080c0310a42278c20d40e184e20d3c04883ef020200f4081807500ba011c06280e1182242cc11d4103a02609d47bf410180ea017402380c5175608ec02e80910d7a0d2c03a40e1801600cc5d5823a816b01d4018807500ba1cfc03a80910d7a02d422c8ab31b6902d602e80750e360fb405a8075808e0fac1f7903107da4094048827107d204041e1900f04ea3dc401e80750b3e004203ac3eb012209c41f690250202) (ReplayFast.packedGroup 6 0x3f1c59987190e8e3a6400c8fc3015e3eec4eb82fb03e63f442268bc9177a292420f850306de0c7c3c788bb05b907ce7c58e990e2202bc10e83d903e50876280821385e21802099ce991f8604cc7eb41f382063f2a0edc0af03ab0e4c09cc53d1f1504ce7e381331f7602bc09c8fd50a1608ac7e8864503a63f2c0d981db02e61c545918fd30f260f9c37b8261078a07520edc00302723f54057850b04563f440998fbb06d2420c0d381e683ab37ec3bf85cd091d074e29c8a74827304cc5998fba8267000c10280af00323e2c29e82fd18a610043e68b171132420c1b78863120e0da45f1813318aa25f427785e50272141c16e87b70b25073e2248214839306a47e9865d02c906a638580af09ca2c8c1af81a48337196c7e941018ca63f4a057c0af1f9e192c064c02f035102be0808fbb015e03247e58fcf19de08f4280819b1f8606fc17d81cf1fa2081c29081c91f8d073e7e781010caa084a0dfc23d19de072c3bd85eb01961fdc637419b861a0d240e54101837e3eec0578fcf19de04047eb8fcf015e33bc28080c91f96066c7e884470db6236c84480f71f15066e0018fd703a63a647e780c91f9619643e782fb03363e2c7e98543039d074e7e780af19de040400b80c91f963f3c0578cef0a02112435885431f1506fe7dd8fd71f8602bc0648fcb1f9e33bc28081bf1fa2081c2908fc70366072600f80b6837f3f0c0018fd71f9e06cc0648fcb1f16150c0cd81c91fa5066e7e781618e2e03b61fa8c4a8183112436d40af84da066c13581610a5a03247e58fcf1fae06fc7ea80af1f8e194401980c11fa21f244b090fb16be3a6410d803703b60d82060c19b015e3f1c0198651037e058432c821d0fa604546d280ed0d260af40b080c106120f42057c1bf1faa3f5c0cd826b02c214b40648fcb03a60d540578fd083a706fc7ea83f71fae066c13581610a5a03247e58e99135e112456086b111ca140442e87c9005e074c7e886450cb208743498bb708a106fe599819b82c214b40648fcb1f9e3eec0f98fd1033608b416b8c1c83373eec0f98fd10a5a03247e58fd703363f543c282911d32000c0b080370a5a09ac7eb87c912b2247c33e8fcf07ea1c5c0608309037e197c31e828d07c61a220cdc1d5033509be1488ac309e107562968fbb03e63f447eb826f1d3205840ea8fce84df03247e58fcf05221e147ea870902a909b6060830d02c109ae17d80c0845b13c474c81d587ea475a0cdcfc7140e3f3a0aac447003e0a4427886b10f060b5c28086470e8103067e782ab05da3f3c15582d702c214b40648fcb1f7603047e381d51fa213c474c80370fa227a2060c0031f763f3c0e582ab05ae1c5c0b0852d01923f2c0aa8fd503e63f442788e99006e28cc0608fd70cbe1e147e980a1033507ce7e7871702c219a432c81f2842f17142d141f383e63f3a0aacfcf05560b5c0e5871702c214b40648fcb02aa3f442788e99006e1f44060865f14663f4c0648fcb1fa2111c7e78717045a085c2808adf0e721b6c3e58823164628ba10bc71700ce2b642f385c322e507463648fd282c3085c0e88fd11f8614b413581611f7508fe32889e882c33f3c0648fcb047e05847eb871705da192c3e3426b9f9e14b47e181d11fa2085c38b80c91f96081c5c584331f8e112c1eb8e9884330fd42d7801082c33f3c38b80c91f9608647dd823f008a3f5405787c91f8e2564328891f0c1e05842808b48847f00940198e991f8e1134104843284333f3c38b80c91f96081c5c588af08663f1c44b844b10ba3a643e480271faa193434d42179f9e0bec15582ed01923f2c2968fc303a23f4417d8fcf0556085c7e382191f9e08fc7eb81d105f63f0c155852d1fa203247e582171f8e0fd4128c649220508fe29681d11fa20bec7e18fbb13ae3f543978f8a842f0b5c5b088e1215624841768fba83a307447e381d58c8627a47e741d183a2000c2968fcf03aa085c32986551fa607247eb42179f9e1c5c322886e83c7422484184231f1e079a0eac3011f9d07467e18fbb03a2194c32a8fd300063f5c2968fcf0392000c0aa8fd701923f2c2968fcf05f60aac07681d51fb22c8c3f68a7106d21ae4222893d0406078c34c86ce83ab13fc7e741d183a207547eb42138cd21c3c0f9c3f512fe18f20eacfcf0e1e07520f6d08d1e99075644d8fce83a722c4076812283a33f0c2968fcf07ea1c5c0d981d118963f4a0e8c0031f9e073e2d886871fb106ce17e8f8a82ab055432986551fae14b47e7852300063f4c7e781b305f607262d881871fb106ce00180670b063f4c0e5833b039e066e43d8fd882df0be430041558c823f3c384886e821b2e243aa40c9821a03247e38fcf0cca0fd438b86ea821b3f0c7e780c91f8e05bc0e882190a9a3f5c7c5852d1fa20fd406d8fd503921bcc7dd82090ca23a6431e84f317bd036e2a685490a8a193428f819b01b606da064c10d136a0322086c0c902de3f447e78fc3021a055431886611fae0f7c7ea8cef0a0208ac74c802503530bb40b041718006203c85b41559fa233bc11e8501131e16fc01c803d1d323d34226817b02aa236c13a8517210624947e987ab0dc104360648fcf0a9a3f5c599810d1fa905560bd8c1f1489017602e843e81933f3c7dd816f1fa20324332865d1f863f4c10381708193000c7e787171f7605bc7e881b3012e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc706872d0a0211145f94233869a3f4a077c003015e3f5c7dd80ef1faa08cc7e88371123a1e14036864904a63f2c09a8e99004e0752129c045117e3a641058679088a1e42119c0af1fae01b432181151f96076e29c80310ffd075629c87fe81df03bc03641a9960a2392077c04503d203ba08ac8b5008901b67dd8fc7022a01b20c2c5531fa501a6493806882371a247e94115808a02bc08a820302363f54285819b1f9617fc7e882271d32061416b827e833701140a2c663007e048e38887e4823704047e586470e0a0454101811b1fa2111c001837706e2011c867891d0a02235c3f0411b82023f2c08a8203008a089c74c844900060ddc02390cf0a021f8416b8600822b02bc7c581151faa046c7e5853b0b9d046e022830d12b904567c581011f96046c08a8fd082370ebc0574115800601143318f8b015e14ec32387950d2e11142cd410187e6305a05bc0450cbe0452036cfd700da3f540ea80ae80db000c7dd81011fae007c32380b71fb2046c74c806d1fa6048c7e8837706e2433c48e8cad049e09ac7e584a1088e094a091c045044e066a036c003015e3f5c4c681a906ee43ec7e890cf0fc20b5c11980231fae011401b80af09ca199413e81db0a02048c0a2806d062509f600183c312ba09c417d83910b6212443b7411b9f763f5c08080af02363f4c13e826b1f9509f651790fb04a109ae2a980448237000c05b8fd90c8e02bc00f898d06ee0dc487d8823219e2474656824f04a23f2c08d844d1b72094e33b809588f60252128c5391581046e0018045007e3f4432c80af06ee433c3f0836d15220dcc42e80b71fb2263442287ed0e32007c12882fb0b621d4c296852f08e2110c08d896b0922111463286cd1452013a128c00306ee433c3f082d71cc504060578fd702023f540eac50b03a904061018045016e3f640808e99006e09445fb8fd282ff0bac0bf4251800602bc02287ed131a0dcc1b690fb10ba2a440d48fd103a208ce7e589851f15074610183c312ba09c417d888e8353000c02280af0f9e0bec2d8852d0a721a3c7e54101816e3f64101820b1fa204047e9819b903a11140228659015e20bc7e58115807e1a22080c0af0272000c4c690fb008a16c456082fb12ba3f2a05bc0af008a2f6c0068fcb0a021742022c0b710220112038c7111422274a022c0b7022a3f2c32480031f863e2c0578fbb00e23f4410380b70202009c02283f1035214048c184450e5a23844749089123a43c41b48677024e1b040cd910283533e2c057853b1f863eec0388fd1008a02dc1f8839309d632d448091032106196c0e88126822b199c080cfbb015e3a647c580711fa208cc7ea81011f96112c29d894905221c7c2784101808a02dc05cc3f10cc20942038c0b70c86011432a83f1220501167eb80af1f1614f403880b70172009c7e182ed046204540228fd104061bcc7ea40719f7602dc05c8027015e3f5c7e183f102023f441038f8b0a7a0bf4629872f03e622647ea89070c9a06a462a8fcb0a0201c414e41339a1a30e2080c0b9015e3f5c7e180b708d62f344bb85011f9614e45c08cb51202420c4ad8f8b05fa314c1ff87550eae080c365878302020c5205ccfd7026608cc7ea8e991f8602bc05c8fd104122d5c7c541a78a72112c6868b5e81733f0c05780b701723f2c29c81a71f160bf418b829d1202111442d84ea817302dc01986511f8602bc50083250a0200f47c583ff13c23d3429e80b90706132c00a8eec846703bc05b41a98e1606a413e863c843b014c12641ed82960d4437c41c9892e09d43144133816e3a647dd80171f8608140578fd701de3f540998f8a826b14e414841338a7a0bf462988f31132225c483885d10da3152077c03101de0bc429487fa816f3f0c09980b7026a02bc7e382311fa2199c7e58447166605ce7ea893f1f1505a6398897c826b3f1c7dd86671f9605cc7ea801f02d23e2c057850b12a214ec05d884712023d34248885f210600d43df813482d302bc0b98fd50a16007c0b481b384d63f420b4c2fb0caa19a405781731faa007c15182d712fe3e2c4a8853b127e23fc0b4844521561e0c20241a38a763e2a0b9c7050e32007c05782f1033a275c8a682fb06163e2c29d8b8b1fa225bc32a8795043a1cf441a8381088a06d41198696816f3f5c0998fc7015e02dc7ea817304623f440d181951f95068e0128bb082e73eec7e3801f015e02dc7ea850b1fae3f0c09981731f9614e40d982fb1f16211c1ff89e101761244138818b03463d320d9c0231f963f5c057853909ca3e2c2ab82fd0176288c0f641738cce04ca05bc133016e3eec0128044816f06cc7eb8fc71f8605cc05b8fd0836704cc280802305e2094c4eb40b7840e007c0d980b71f960fcc38581c903e509f632e8fd282e73f5c0998fc313ae05cc280802305e2094e8a681230286094a0b9c70b0c82275c17d81731f9602bc29c84eb072624040d4895b1fa61d54329878303c509ce0948f8a84db0f9c1f990ae84d72e447c5416f8a0205ba116c3d30bc507ce0018a9482d71404300413382663f1c74c8fc3015e07cc7ea850b02d63eec11682fb179213347e8422d9d3205ac3ea8fba82d702bc2858711045a0bec7c581291f962f240b58fd0845b0814057850b0e220a8c16b86bf030a22344458fcb120e24bc33087270f0632ac3be41f38266) (ReplayFast.packedGroup 6 0x17820c8c003032109b6001887684d7000c3a5425180062db2119c0030cf9089e001898c843f000c31340058006001210dc0030685085600185b08403000c41641ff800612e20fec00311d907d600184b683e7000c22741e380060e420eac0031945028600180a08367000c2c441a580060e3a0d1c0030711066e00183868327000c1c2418580060dda0bcc00306e505ce001837082df000c1b6416980060daa0b3c00306d1059600183668013000c0044079800601e20aec00302b9056e001839682ab0bec0f1413f927a2ce209ac64303a9038647080e111d104ce018894b0cf620742928c0880bb024c38b852100ba443a049c717012614848878c9519de15242d1411b84062e2202bd08b00ae1674604410d80060ddc8678205002e002c06dc4f5038d02de40e8c070cf502be0018680810f036c5fd406d849e207455e86d280bb03546774049807a01742204045840e07ca006c7610625002e10281f2800f02bc022806d000e002c31886590cca198c32f8fd11f963f5c7e985391646156c26582611dda043c6718e990fc6112c5af80151faa04cc4708203212a01244a08fc6801701140058087061a0032043c00700da01145918b2d1fa5003600380871fae3f1c006810d1faa002c05782fb1fa202dc7e3410d9fae3f1c0068007008a02bc272864f0e0e25a430b815b1f9624c423985390aae28e2006c007008a02bc1aa856d17e23a644d78fd50a1600347e585390da900360228167000d002e0038045001a002c0868fc707e2194470b410d821a3f2c00380450016003438689651fa202bc2238173000e002c288800f001a001c0228d4302f104360038045001600341f989be80170034003800b1f8e021e1f8865122590036003806d008a2c8c7e983e70699002e0578fd7000e01140058fd1001a3f2c0c985010a163f543278707005e0d6a006c00b1fa2001c02280af07e625744b4820304363f5459a8e988017001c02280af06aa15b43b68bf11d323f2c1398fd4800f01b4022800b001a001c32f81f51fa6445c591400d80160c34022400780160bec0068fd5010e3eec0578fd7000e3f443c2810d1f9614e409a87c91d32258401390fb120e2e042808f8b0e5a11144a641158c92046a086c045007e0c6404340078016021c03680450f5e2f045918fd3051a001a005c08707e23eec022800b1fa204341578fbb00163f4408681150c6e227208ac00d1faa002c7e88fd70f0a3eec086808707e2011405781151f9604d474c80370fa244b208acfbb00163f44022808707e2043447b912c8017021c0228659022a2f040228659001601b2006c08707e201b4022800d16463f4c32f81398e16059208dc28d0cbe00fc45f829f0786083c1624007a2b6001c650400d810e14a4006410d80da01140578b231fa636c465b828d069a3d347769135006e006c03d8fcb1d323e2c225839e80172c8c7e98db10dee0a341a686e90dce002c23285f50961021e0228fc7010e04347ea8139061a046a09ccfc7015e04347ea850b1f76021c0cd8fcb003e06ca08dc0af03363f2c02287cf04e63a62086c087008a0c3404380450cc6043400790c4821b3eec7e3808703363f2c0228663015e08040d1801f008a06941194087815e3f1c7dd80451fae055417d811b1faa142c0438fcb0a7208540e78b8113a2111474c89011fa2089c401895b0cb20432043cfd505f63f5c05780871fa202de09c89d0810f011401f866507e602bc28582fb1fae007c33480b704060ca41848f8b016a14f40b48725027e270c1c1813705ae22346628cad010e3bb205bc16f016e3f4a0b7c669008a19941f9806d164625fc896411b9fae055417d8fbb1f8e007c022816f1f9607fc7e881851d3200dc0fe8fd3043e197c08d421f85f607fc7e881851d32008c00f80450652087c057914d05e23e2c60790a9172107f603680af164609440c9411b815e14e4022811b03f90946280800c83ff02bc29c801f008a19640c28e99006e089c2b0811b8236069603680af09ca2c8c383800d034a14041218a0d12e10616057853900da0944472890510ba13bc3ab85830fd61edc51d8fd882df01140c2806d008a2f6c59141559f8e3eec02280af02aa275c7ea816f1f9608540e784471d32089c7e8416f80da0114332803f11ee056c38a8b230465055602280af12ba3f2c0aa8fd5042a073c2238e990f9e3f420aac04502aa3a6401b802303fe18e48ea4155815e01144ae8fcb0a7205bc7e8844704a2055410588e10c6e20fc0ff416f808a19640ff800f110501b60b783f100da00cc1d94253889620ba0b7cfc7000609ac03680af02de3f541b9837106d6241484a82531f9625447c54253815e142c02282531fa205ec2fc8e9884a7011401f8663015e0d544d789c282df01b413582531f9605bc7e880af075e3e2a0b7c0450cc6193c30b8e99089226bc057816f106a3e2a135c003015e3f5c1358fd50a160dcc482826d17023f2a136c003015e09ac7ea8371212a142c036804507e609b47e8817b15263a62136c03f0cca0d543b689af052e20e4222845084d702bc7eb806d04a63f2c29c826b07323f42135c4d70089094e136806c81df192445f406d800602bc022806d01de094c0348fcb1fa20dac87d8f8b0a762d7c16c8e9880d30fc40344253800601b408a8fcb06e60dac48290fb1f16)) (q (ReplayFast.packedGroup 6 0x1c5c0df8775003e197400380c5202a3eb40fa830111be14b409540c58cba007c0f1807f0e8e1c5c1f98201040e18f414b81391f620b2406f8e930072264c3e28549018a15640118c0d0a3a171408f8125048e0b5c1748921019a2224373892502dd080603f801f0e2e0fcc7cc81f51462237c4b1812b0c7a2a842968cb30f721edc10d41e380fe3ed480e839520c506fe32e871707e610747cf900f05fa18f41c2809882e3002c0c381048017103c0054097a06a085481d400b800e002c8008f551f223fa404b8fdb02e240142a683eb037e00e417d8ea500320c5a0b8cf91012e3f6c7f483f305fa0c5c1e3842e812f3fa41f98665007e1024217890b135d002e0038097001605c47c181131ee23e1c46e86610a9a3e24095869d053505c6003807f02e2007c0f186610cae419c80d820120c1078e00f8007083a078c7d78fb311aa23747cc81bf02560bec59b41e3803e01fc0fa88df030e04ac2a6906720360c4413a831b1d8601e42ea906082571c5c095417180fe40d481c900f07d60c4401c8eb48017025c0b88f831ee23d2446e8f651f120bf434e800b14623a241bb836e82e3025c21c801f03c6195c0c3817107723e6458c85471f590ee603f81651132089c21d901683c7007c38b83f3030e05c421f8faf1f322c6413a86b9021a078c1038e9309220ee47d6443f80fe059444c8227202e450c21dc2fd115e41720b8c07f20d23ed40b8901c887340d47cf900f11ba10cc81d4097883a199401f8a33012e10e47c388d52072007c2044439812e00fc38b86650c160bec29684391f0608540c38f888873025c01f87170cca182c17d852d0872007c0ff8faf042a23747da4439a06a085421bc8dd207510d6217801906ee3a92035c2750d3a01aa219c2fd043d0e1600b8384886307d40c2442f92ea3c4400d8fe8878f006427b8ea482273dc400f8f5481931c5c0648113078d1036863840d139510b67f680191d510da61b4801f1019107e3338eac88332cec7f74025804a131a20bc3f30827195c8a143c78e2e032417683c7005e0b441d1830f07a6251412381d7005e0bb43ba825f0239104614d840280af1bdc02b41998eea021a0c8c54d0e2e0fcc63f87750d3e0662095c69f0255026638b8775000e02640c843918e2e0fcc625417185fa05c2173cb1d02d106668ab870f0a9a13ec2df839082af2bdc1678af282a3156c0da82e7068a0662089c1570225041601f87170cca182c08283f302a10a1e0da82870b0d04ae6778acb0875021e043812a881f1c5c3ba41d18e2e0d745628de9041905be3778674814305bc54887850fda02840e8852d0ed23102206c6110969102e01784c6881300fc04b8a350a5a101e17d81fe82c7191c0b142218cb2088205ac329016904ce24c8132817b0d1405e44058e221f1a200c3350c55026e32a809a80af195c02b42cf85120b3a1f7c6650b690fb62f3875e87d71c3c4cc42998caa0a62091c66302450fa637a8742833b1c440ce40498a8a01220dcc165044d054633281b90c79037638b83f506ba1a2c566801081330cec0a840618cba0fcc84c84ab0bb20a4c01e86e901ba092426f8061013243421f3cb430a9220ea1f1c04d1e5d0f7e796909d1d790e762ba80068093195c2a4804881c3262c0708823073901b600488df03e601b413543d782ca262a1e8c3f1152d0f3e03e8f10878b00244e243c38a7214ec7d140e181c22b021dfc07b1e3d0eee03d8f10876f09c4035428f84ea125c14743b58316305205dc53b01750a463c282908767112400b80090de2237c1cec52d189a03021cbc5430e5d0e561038297852e314a1c8c46f14e50d863248360871f150c17e88648713007c81843878a763e7a1c2d0250cce3ad2036c20300d90e0e1da80a686f309640da413f892e09d409f437787e613da1bac27117690dce40e86730cf50dc616b835f19b10dbe03f8a8286db0074516436b803a056a1b4cf51003a3b2a1b3cfef003a3bfa1b1c07d00fe3b2a04ec50109ce02721adc65b01190d3e87d890706910d2e0b2888c86932e045b78c388687007c10288690892228219bc54306010c7e17e8922863701fc100431780fe05c218ac29703cd0c4e21b81728623005c102829717950c0617e81fe85eb081c22584f109ea10ca16dc16511a50a8e01d83188433009c10c421d83da08740cc416382c6143c1ef87e7137902ce059886884830c3438882a305aa0a941998351059e0f3c16d41fb848207ea097c45b2162339418985ef1b2204ba08ac03f022a0d32177c28d1942456c6ee8ce085d714ec3cd42dd86120f3a163c5390fb50ad615a84ee858b1bdc35a42c3802e056a160c785041619e215fc31115110ad6482817884430c3417782ad03960a941a88799036a0b3c11082da85670c3444f427999fa0a2c26482bf17c200420dcc309060600fc1468689037209e2158c491088a034a122c099068a0912157c98902cd06de17d8214809306dc22e80488553122c8e842178e1e00c4290910f09f620242a58216816742240b34087810e1534387915709f6145463785eb01650a9e388808c854b1c443bc82d4853b16f40a3881b03690a6e84a817285330fd4738412b8a9a1c3c8ab869f025613ea14bc165113104ae4c78c6f007204aa147c13f02cd0a160b38b5902e509fe17a86008007000c3d942738006) (q (ReplayFast.packedGroup 6 0x231c02e41b7935e00dc485897482ab0a648024119a0023ff446e811916aa06dc53781cd0986055467b8f9082ab107410c8f912006215429d80c71fb613bc32a86410f2a055448041b79f2214ec80281b7039a12ea0dbc5cf06ba401c801870b036e0b5208cd0011fd2237408c8ffc8353150c17e81a903e105462a18150823309ec3888119083a426c063427b82323e44802853b083a401c0638fdb0c860bf48a78031069e258208ccf9102322154388830d04322b140e68cf682333e44151841d0aae401429d84b3043204648038583039a1fb4311855f19bd09e632a813e848b1c2c3ba4233802a3bea113c02d09160954133838315e5086624b8f54823304647aa4211888e07ba106c019089207be0b390890846314420841e3807607bc802854315820e644728fff10ba078a100c0671b6e08f20f7c03b1465078e8a7865905f628d20aac1550549076e24b8364837b142c20841ad944a031a0cfc6590c31066632181da8323198c1204163892e316a063c0c71fe503ce1ae8af6818f031c7ff81911fd203cc46e8ffd088e401c0b190050e221dd40d14163888e269c29c88e5172a24148018e5302571c2c0ea40f39ffe3fa40cf87170eea001c22380f314b6067410e829d12ea04aa079c7170eea058c8018fff1fd23f6c80280f31f210646063819f03223ff41fb83f11fb63ffc48d8c7f200a0ce480181a71d4a03a40d6800703323e420d6c3e516a209c40668f9105c6220428083fe83230fdc0c841a78412069a0cfc8dd16a9061e484834882fb01f40de417b972a24fc29c8f9482e30bec534415f819a05f2063c0c71fe5033e77c909d1d45031e0638fff02be3ff40678fe9075e3e42067cffd019e06fc80240cf9fb63ffc41784450932400c7c882fd019d057e7ff8ddb07ea1c5c0b88fe9088e05a40cf8003073221e441184bd0bba14b411e8cef0b0614040bd84111d4a0004217801d213a3d543ba8007030e3e44068818d200e14cc19e815f0b7606b20eac775000d05c638b817106b640120b8cfdb1ffe05c4752821920061484677852d04660bf47c840c38896030a0e8c07b03b106fe388835a837b163416340f1860a03c20cfc16921f6208c1fe4199831a0e3a061c0c30841031e7ed80c71fe640040cc8fff09ca067c7f4844711ba068e0e6887f1f21067e8008199000e3ffc1f881a309ca112c7c8887f11ba067a0cccfff03323fa4223882f14de40120cccfff07e206640d1cea5004e42347aa8f91092e0cfa0ccc209076e0f920cbc49700fe1872063c0c7081e3ff20c8c91b13d1031e7ed8ff320023ff400381911eaa3e4413a8497018e14dc0ea41919fe6001c7ff81971fd206447c88ea503de40140ce821c82c71e840b14191888e0fd484e8efb12ea06420cbcfff032e3e4446e8ea503de085c802419787ea2a5a095c3630255064603e812a82e3065c0b3416f88961bc2095c1a30de2425429688250805048660286b6820f13547cc4077801601dc7ee40e990a23d5206ec50b078902d62e48f3480ef154c804404b9d7e012634e8ec48017002c01e83eb001600f418c83f30e2e012c32b800b007a264c024861b0a921c8428e8c0d11d621442e280b5020e0b4416a82e306a2014c2c280f48097002c01e8c490026037446e806100ee0fcc42890af0e42064402580071e6641bc833807d03710326585819280ef032403b40c581d2031203bc71707e603742098076816b195c005803d18920a2c1f784c9037a036418480b5048a09ea06ec00b007a312446e8717047a33bc2df87750d3e168c21e873519620fb203bc00b11ba018401e852d00ee07840258007024204ac005803d1892004c46e80610e2e0fcc06e816f16320434749416f85fa05c410a8205052e01f41f140dd8e420372095d001200e05447c840f185ca0b4206ed0631f6a3cd4103812a80ef04840c88fdb00160374090803d11ba0644025816f0476018403b901501e23abc10591c282df109c0b740dd8332002c01e88dd00c21c5c0e881bf0a5a078a025c35d041a012c06e41d183320784005803d1892237438b81d1040208f4677869f18de10f439a8cb0840314b40cc800b11ba01840f1cf9f05fa025a0ccc00b11ba1c5c01e8121033206fe11e8cef07da1dd463741998242403c0c8c00b007a0fcc332828b07de132413c888507820ae464041218856002a083c21107820484171830f079a0eac08380d882e33b1410a8ebe82df002c01e854507cd054617e8214825701f414b411b830a43c417e8c5302360aba092c07d000d044e80b869d2039041665088b710f903c680b87ed2039037e03f80068017102c00540c586120542049c03f0cca10341de400b830e002c2078092815306cc11340998cce10b2043cff10032107a03bcb4d05be2002005c00b00ee3d540c38099010e06448024099830e197438b808703324012043c187020a3f6c7f48f910e2e0bf40788435013101de005871707e601dc0898f7111ba312c32e81051eca3d2438b83f31f0202a47c3854d07d633bc01c85011d12021c5e440a9840e1c5c54682d70d1618f409c800701520dbc14b4077801605c40628391030e1c5c06f877500ed021e27a87f280ef007c32e8717000e021c03f901b20c2068c0b290ab113201dc07840df830e197438b819920710316005871707e6312c0b8800b030e) (ReplayFast.packedGroup 6 0x7fc003835d0322032435683be83f3229c0f4c53d05f60c2418181ff000e0d741f280c9050201ec0da82631e3d066689a895d051208941ad417582c6004c00f8175033e00fc0cc419f8142413a0ccc53d003e0fcc1808139000e0374418906c82eb14f41fb812b007e05d2095d04f0b9e20c4095904a82eb1d1c0498431000e0d740ba83e482c714f4009801f014b227c38a82fb03fe075203ac58d0985004e03a903100ea3dc405282ad014a01d4009816305b2045a0b1c30d0e222b14003807f054a40d2052c01300ea02940cc841d0902076c2ab83c300be001c0888baf031a3e7a052c16300ea066432f80a5022d0666009841d096601d40b185570786045c81a842f006e125c52a872082c7004c03a81630332067c0edc28d07c9067e009807502c60b220ccc05f000e01fc163903882c71cdc4628007078601fc0ed9034812f2d440da407580ea07a413d407583d201d40098097051a0f940038f7f0e6e0ab432f83f102720bbc0fa893b1d76416482b82bf20a5025e03a80131efe06dc11383f1012e3eac074816320b1025e462819f000e07e404b8faa82c705a487d812f917a415204bc0970a8641cc8388ec70896065a077c037069a2fdc14683091af21a8a03ac1e900e9035e4748963056101d60db8013083a01d414683e50aae001c0778f870e6e035c1d0890911d23b0c19e8b5f1ca641d2077c737015a035c7c08e891f123d242258bb8815b14e4146848100fe0b1c1b2858d09223ed483f818d1aa204ba03ac0751f0e2374113906720de02b47994075802601d407788dd06920662077c01300ea190c11388dd01de05a40ad90fb00f6058a077c2c100f600c418d40b19d7e1e6c7624075802601d40778f87044e0cf405840ef802603bc1a48f8104a63a22077c539044e02c604b807b1cfa3cb416080b080eb231400380ef00ea01fc7c34075883a3ecc29d808f073e0a8c03a844b1d1d03be29c80ef00fe219c74482b91f0103be29c80971d1205bc7c0409783b61bc41828ebe8027025c00980ef204906de1868663055a227c12040a5806e0292097c8e316f903be1f8801b01de00dc08ac7211e3d03be00b8eb8814b1c548a8860b060606da009c013012e0fcc01f8721085d004e01f809700260c94052806980d21cdc08a40a5812e00fc03483f3025e1c840f14097812e3ddc2a980971ee2025c46e80a501de0c0411381f186de001a097c03f0cca04ba052c34902b5025e0529045012e0ab4052809711ba07c4816902f1f3a14f414683e510623f120f8c1f101af197c1468ca90ee209341a882cb01ae0c3a0f8c28d07ca0d0401b8d6f049a093c19d8277000e086c03f8fa703e23a42006c03f0cbe11640068be8814b154c04bc097204a025c82281e9012e237482780a102d20a3c0e88f1e81431a748244097828a237405088b520623e7c81c903b0a7a40d404b827d05f6089489a82cf05122322050c14511ba0294818866507e604e481c903520761a745208167123a40cc81b895b0141029646e80a501d206141198301807e19941ae8b5107ca092c5c782890c0e06d41818a6883d70b5c1278a6903d63202052c03f11ba029418081b9a0ce06e4837430180f628f479940a591ba192445f822707e6199409c803f014a0c047d7853d11462604004895b030a41a43db905d19664192052c3f30cca04e4052817302ce056c48e895b00f63cd479680a11e61029634e82c1009241b4831807b03660292180ca3d06010d6e16788c8869f237c47488ee869714ec72941639e5e058c79943499f121a747c1433d8a7614e47d9431b8012061a090c26702410c0603d8300860f099c1834311805a122c62b871a830f23a40c3422d8dee1b4c35a8ced19d60e34116430f8fba06d2182c44b20b90c061a08f2e85d33cd403d834105cb076c83442df80f6076a16ecfaf02c63eca158c53918b60ac461c42bb889205a487d82bb0e5a3eba164d03b206a0e1c3cd42c38d3a3cba160cf11050e3cba058c16921f62114105844b009e02c421042bf88960b0215dc49710d10ae612782be855f3b14224903a854b125c0478f9e854701fc0ed9066851f089c812428b800a39f2143c69d044e3cd213dc22703c508be1618ec081bb01fc06e41758016295c0ba83ed045e155431088c0814b02940b4423383ea001a111c07b00fe3baa10cc2331d4907e603d896c83e30d2c54441e38036005c73e41b79a860a1a0d6c50b1721045e00f80171d6903a6595905a80e7008c4148e5b04462dec4408577125900ee145803b01d206b431b8659022e09246bc835101ea0aec0da83031b0e01cc0fc41ad851600ec40584c911a20b720d4c44b14e101be07c802100dd0646234817e819314f406483b5114505560fa85de823318dc3ba40e985160f92056c07b0371000e80088dd015a000c08c841d032203a4063900704323f6c7c881a902a903a61fa81b71fd102b6001811907ea004c40f908d0e2e10740638ea5003228947f4400391ba107400180c7015a2d548038f551fb63e4407489290caa001c463828e815b06b47f48b55015903a67c88fdb02a24012056c0ad02321c5c1fa820d01d23a92001c1ad03c604647f48b5504321c5c1fa80030f763ffa0f1c119015a21548028fe916aa401c7c8854303c60e645b541ad91ba064608c8717083a06b408c819113d2)))) (q (q (ReplayFast.packedGroup 6 0x3fa428580ab06ee3a9400c8155015b03cc00340ab9fd2142c803842f02aa001c1f28a6f04e240141ff8f9081370fc403b8ff301361c8401c8226813702ac5aa803100ee3fcc0b48bb1013502ae77d80771fe60fdc1f8803f0cba02ac44c891b18fe1d8c75280e500ae3a940068fff04762914104827107ca2ffc0e6811101fe2ac2055c09b00720c6203bc03f00ee3ff2052c35f229901de46e8077001a0294001841d018e401c80285390e161dd40038e53120242244ad82b0815305a487d842307f60e4a052c00300ee1c14052803f0eea001c0e6807f015210bc2de80bd229902a64528f90814b003403b8003083a031c050c70b195101de46e807681373bec10c8004812319240484097a1f6241c2fe4091805a122c57b82670836024435d85cb06fe1fa2049c711213501de006803f00ee024c7fe8fe90006196c20e80c72006401c31f86f70a161c448818775000e07340888a6302aa315c00c85c71d4a026c2954093837e000a03cc64918fd01de01f8ffd200a01dc0068003083a400c29c8fe9018e2e540e984451d4a02dc30889a3020901de006841d007e3ff40639005000604cc188844508d63bec61c821900f642244c0403f807e024a03ac19d053901a6878834e807f00340094037801a3f6a009c0030e2e002c1fa8c4b018d00360098075036e0032009c03700f201a400981e1012e3fd401f86bd00ed025e01b80130127002c7f940378026000c03c8093006e076c0014093802601a47fe407981260c34388866300d2004c1568097039601e42a5819d138221ec11080ab1b31025e38887f91fe9024e00982ad000501a60db84e5007e1cdc00980691ebe139401f8f5101263d2c7a2853d1ec2163472989012112256c04b90e301ee2614248844501a63d6204bc0690026139401f85531ea501a600980692009024e27281db007d01a6272803f03b613940098f910026001c03481cd007e14f4277890310ea2a94068400d80263d540098ffd007e076c0098f91007e0fc432f80930c8644b40068013031e155c00381cd022206342408bae8127004c7c8803f01de01a400685570026063c01f865f000e0734088818d175e06841e583cd0612024a034c737007d003601f800d00d100fe0098f550026000c04b86670026000c01f8ff2812f004c7f9403f8602004c7fe8013000e00fc1f9809711ba073439083e900fe3e444519004812f004c0018ff3007e0c6201bc737006d024e14a81fa806f197c38b800b051a024c06a803719dd024e005823d056e080201bc69f006d01e618681cb047a032c0d54013802601d61c5814d068a2e3c07381b480cb046404640378b7e168c2f583f8802700dc7bf8013006e3eaa009c03700ea004c1569058802700dc009801f00ca01d482c90550e220c3424b8ac5000e01fc03c88b90c3a09c482984490ac23aea03ac0371f5601942a18075006e004c00f828d03b6001c03f83650de212442238ca120a501d601b8fab00ca00dc09790fb00ea03a4517407580ca004c00f85430149019601b9045006e01940a2905880cb237401b8013208a053c82d801f20aa03a413e81850406433c0fa81c50fc207ac0034037806e3d2403a8037002601947c382d91d1204a44e08f8480cb01d401b88dd1f12004c00f806503b6001c2c688a5196e0dba03ac0371e9200dc009801f1eee199401f81231f0e14f446e8f8900ca0a340ed8bf7069a2344003820306120a7c729820f11fe04ac0da40659f1214f47c18349042a173c17d89d71f0900de03a8013006e0b6415980651d260ab458c82ba80cb004c00f8075006e0acc186871105aa0b641fb82ad067601943b2835d000d019683482af158a065c003403780ea00dc46e8fb320de107429d85570f36419c24081db000e04440324075806e004c00f80750e6e024c1568fb30cbe0ab414681db209a44d4003803f06120a7c19180dd041e0cec0bf906a81271cdc156906e80e70bec4eb906c806f1d1c009801f0126107401b873703b6155c0568006806f00dc049874711ba2c640b3908905b900de0498539083a1d1c009801f0aae029401b80ad03b6001a01bc013003e024c29c80a5014202c4054811906ba00dc3e7856106120c0c1408096806f14e400f83f7006e1e6c82e81ad229a419201bc0370a721074174807302ad02a629c800700fe20c417240a18026007c04981cf08920e7c43f807f00f6160c5c780070c460d741f283b102fe2bdc79840938026007c03a828d03b6001c04985531f49024e03f853d01422afc0ff407580ea024c7d2803f02463eca049c0750026007c04980a9209a1c4418682d5158a0cec0038277043502a6159904c8127004c46e803f0246007c0dc807f0602001a03ac09300ea199431c8013003e0464601800704463e94050c1e91146227c5b240758126004c0508fa5002623741f983010272001c58c8fb500ea3ec2050c037003e14f405088dd033e056c2e7807b2096045406481ba81430fcc8eb40938142024c3328fa4812702840498fa50c5e0c04003807f1f6a3ebc0548e92825742ac0e2834515a9024e0508fa5002623741fb83f301260c0409c852d000e01fc58c85cf045d0286009801f0a7a058c0508665033e04aa050c01302c605d429e801f032207e4827904b0142173a0c8c01f060206642038006819314f417d83090606) (q (ReplayFast.packedGroup 6 0x81c05084471282206446d824f102d028600f865d0cb6028432e865b209a142c11586370eea142c32e86391d72001c011908d02aa3dda050c20711ba028482840998a16102c32e865b006e02647fc822b1d462e8487240998816196c223817a810f01d432d8087081641647fe83971f55021e32e904480eb01d4329905280eb197432990470ca6196c830865303a63af403a850b0a7232d47d680871f0101d631c885080d728c480740678c92099c2458255024213840534027804e02f47cc406381da0104031840b085e1c443ba800711ba019c38c806b0c6a03c43208167030a02bc0fe80d12106433c077406b80ce026438887750cb618944eb82f1229a0c2c1a2806b01f60322033c16902b6241c1e7807d1e622c7c79a406380821c443ba840b000e039c0319025208a0fd406880af03fa019a031c0410e22102c0738775000e123403185bd00ea026c1fa90cb1651018e3888775000e01f40318f2a81cf007c21780e7206103c61e789b9040e0392077c6ab00b903b62de809b15ed039e1fa807480c7018c52d406780ce3c7a067c0370032007406740e5862a13d413540db9d763afc0768ebc81ab007c103834f219e43c434281c681a7002447486f70a62144c222820308422ecc4104045840e036c02240d1830a172400340c3830a05cc0b390f1123a030a065c58d000d030e84480c281730d4c16a409d94a20bdc04e40b7805e0bb405c8483016e18cc16982d1068a0474195806a816f00bc17680b909060bdc05b806a819306140f880088173395c12f81470c6619140eb8caf04920b4419482291c8d01ae035811c816f00bc179840103b902766e183e1016e092204bc50b02a901e6176863305a20b4c1d1802f03020d1c50e82470452178a035cbad0bc501a600c80691489019e7bb909d1d7101761ef8f8080b700bc176840480832374020852100ce33bc2f389e9118e00c402e85a3042e17142e0811f082a016c18c40419022010202ac3c911a5010619c8041019600c41f8805501d2415482d8fab02ce420c0578ebb211a3dfc13a8433024e416482986550c8625dc06a405580aa00c41f8908d00f201ac04b869d07e200c484681672106199c05c809d1eed02e605c8178813b09d4219812705d641340499046812f0fc4018908d1f12199c827853b146e07242808207179a418a035cb191f6a3d240358167040e42247d6864312ee3e9413c82dc80f33ebc1f88031211a3e0c32480911e5e006c03d89810326422448285fd0cce412202ac03100f2027402a8bf9012e1a7405781791d7202e648280bd069603c204bcec5209e262c324809680ab015434e8167015e02e48448e891d72125c42940b98d3a02bc744869d04ea10cc12880b91d85027658c80af1d2501e675f80dd131602440038a9f036501568348f891d8a09d4102801704a2079414381d11131010619c804100aa414c82b80cb1f5601e48228397037e416203cc20700c201e43338eba80f30fc400b80dd000e2ca414b864918fe416202cc28b1d11015606580e501ce00c41f88079083a02740648111000e16340df833d0aae394c48088ff120e422484190ab0846049c469801b04e2081c5fe80110492016402a824f15e22b1c0e182a1035d03264638a6f01a6034444c80971f65027603c80e50196039c018809d000e03fc1498249049e032404880aa8193081c46987d9038a43ec483893b11120d2c72990831d26032419e409d918e29bc06e80d11d8501e606580e5040e039c01883f100f24234333904b1f4a3ddc5ab904d00ea29bc78f8223000e006c04e407981ca032c10380e707e203bc030904b1f4a2d5c03c904c81df03bc00380ff80620244055836f013903be1038a6f01ba3b047618b571d2502762c6820702ca066c00487db04d6223444c887512120b5c0e2812709da0dd404e40e581ce032c020803107e2039482381bf20c214e4077908d1f020244796801b00f620c400388c7063503c6463800681df010482380cb037e418429c81e104763af410280dd0222001c2c6855717f9039602080e7019601847c080e50cce418475e801701ba001c2c6807f11463eb2073d06d019601048318207037e41bc5ab8fb481cb197415340d181a2034e30183e481432d5c7d440418142010205fcca10bea456a020c0cb01a60102043c9e1017e0ffa020c0e5083a0784043804081cb034c1f8864318fe00c4043831100ae08b478f8eb91eee093c03d827281bb0f941ae82710496093c60040d388d6034a06ac13f2089034e32483f118fe04ca068d0f1030d032e06580d103c2031a068c0cb006e021c0018ff2810f0a4c04340cb80622fe401b4087810e19240188ca122b612b423282e1046d02f60b380bd02f1032632d80c2817b241484485fc8083010418c40b7849a095c1ab81b48157078c10c409b8e2202f2037c03500dd026638280f0807700ec006406d803e01b2041c1b1010501de0d88e14806f00dc7aa403f8b7a0c1a01bc03f1ffa01dc01b40878c9202aa03bc08700ee3fca043c087014a026a043c09b016e1c2c8a689d706ba0bec19c80c9010e087c04c40c98206199c0648317043e3f02064cfbd20163aa403f81d9171902de04d865d07e604e2058c02903022874333832b0bc5026e46e809a80eb01d463f40ab8912149c507409b813601dc7f99003200e) (ReplayFast.packedGroup 6 0x96c04d835100e901a60b08717001601a478f8f11014a3cb2034c00b004a099c579884f04e23dc47bb80691f01028603e8b2913063caa046c07d01190256600802481230f5c012408d85863cd202ac0dd0049012638b80e0806b0d140c140258092009401a803700aa035446e808d0036007c7818091201d023602a80d51eca237480e808d16a21dd4853835d048a29bc38b82672032406c809816d1e0601ec7cc88a302121ef48078c4f0c09023606a804900aa02ac7b280bb01aa2374089800700fe01240f982d70142025404640a181aa23740898049012a028205dc05501aa3d9446e800700fe0124055901d15ee099c19d8f9922520634191821b03e6404c2c187b705ae08f45bb8cc7055502ae7b2824f0492092c85382710676001c03f8f99031a06940ae884d02ee02ec26d80e31e0600840514055881600d402a80ab0496093c126827115ee039c01b89531f023cb403d816503e6226416b907d05f60b3205dc07f185902ae024840b006a02ac05d824906ba001c13883db00aa00dc020809b05c622043338501019a034c7c090472066418400f833681a7102c01b8207024e226443180d31eee4094826807f003e0a5a069c40b006e21ac7b8831f207103362058035006e3eb47d2886b1f3d02ee127826706ba102c01a81f101ce02ac01b804903e60b5c04ac3d300460252055c40b0176021e050808c80ab102c05d804911ba18fc043808d00aa09941c082c480ab033402a408d8496093413280cc810f18fc20580bb009223741e9823500aa05643ce8333065a021c12182cc80ab02a412640498092001c853826707ca09c4853824f01ca102c01a80371d12025c73e805900f622640f9907d00970b5c0b8404981ca102c01a803700962374024805d1d763a24762807f012e0b6c0aa800900aa3af404691431d6a275428580d71d82034c76140978082045a02ac40b006a025c744404981ca102c01a803711ba0124272800b0e2e3a2406d805500fe0b6c11380aa80ab102c01b8e891d72036c08b8054812f237476280e50e2e1c2c75d8ec1012e03a60208eb481cf010421740e59d5e035601d82610c96043c596804a819f2d441b990a68177237401d8113009600d41a48037017641a402086672076067c00f8b1902a624a483780bf94de001a05dc8dd0076044c0258035069200dc34e80410cce40d40cf801f163202ec0748717014a1dd482e800705320cdc83340bb8d3a010481a80bb05f60bf44eb906720ca29bc2858155000d02a68ad83a902be08d40ac879900e900d601a80cf0526035407280bf015103965798e7c81ab00d406790cb06a20d7414980610076237404080d5000e01f45ff809b00ea031c75780ab05b63af2067c04b019e035604080a990a2008c05440cf80963cbc064c85100462bcc57b8267115a0a0c064814a817f432c1a8835d052610a201ac8dd0092008c46e8049006a004431d80a707b602fc07c8af304ce028c064c3dd05c6062205fc8dd009200d400880a98c76029c1e9877505c60252053c1ed049a014c169404b91ba012a052c71701a902560a1811c810f0b1467586d280eb02fc402915a80bb017402088dd0cba197c808805d0062021c03a805d0cb6194c32f86390c6e18c47ed901b202a02540528f030123122c55a8090814b006c18d807b10a23d9204ac5391d5e0a445af901911ca2f3c13740879022017203ac0870082017602e903100ba196c81c807500ba10da03ac07500ba025408c80a5040e029c29c80071ca624048418c531f3d029e32e805d2049029602e840b1fd101d602e865320650176329805d20a602a404a86390cb6197402e80a500ea4114223820710d61f64280893b0cf2029c82c874d111102a6205805d1ff90296205801f0f4602a4391405d8816196c31c805d014a007c1b384190153427401b40a580ba102c32d9005012a029402e865b0ca641843ec88e9067a2d82052c05d0cba196c826405d8cba0254205805d00ea3fcc32e840b0c72029432e86530c6e411c103877513ae001c17d8bbd01ca093c03f884f1eed029600f80ce80bb025403a853900ba111c4d38b4511c21404855891d014a029e490820705ae19e43c189fc814b102c32e86530cbe031a02ec8dd0ca6102c7ff8637003e1dd4329805d20c502861a2835102bd017600386390ca614e472988311202242484485c91582017204cc15b0a7202a204ac65d0cbe404432f900f010e01d432d86530cbe18dc80d90150a721dd400380a5203a394c4809089134d021e32f901280eb197c03a901300ea021c04a865f201d025632d86530cbe18e43188095013202840ca9014814340840d68f9a8133007400f801901323c1c0ca8f0c81331c842658037006a3a7a04ac65f2031021e32f80750cba404203ac65d0cb6194c2058075010e02547f39029205a40ac1038b571f39025603a903700ea194c81986390ca6196c32e8075010e102c04a80371fde069c4288ea0812b01d432d86530cba021c04a865b11ba410c31c86371f460f0c17a87751d6e3f244288f75133e1d9204ac39700ea3e7a043c40b204e3fac81e9041207e0e5c7d0407580ea415c03a865d2096197432d86530cbe417c205863120d6021c1039002810f269c470891d212a42ac223840b018e007c0e288590cee093c04a407580ea021c2858099003e))) (q (ReplayFast.packedGroup 6 0x1c64757844900323f6c0178a7108220224296850108f613e40758dd68043005c389820d1d5d00267cc80170cce052400480c901a23c0a00dc0170022403c00590110e2e06140b4820d21f63abc1188fdb003e3e640f784450036001c30a83471eca18fc0b09017117a406c0ce865500da06d427187010d29006e2e483c9004100567cc80170022403c005901102d243ec223871701ee00fc80d801f1fb6192c02d40118022221c80940118036406c27280270cce005c19c90190036406c0168167124a05a44838185219e40547cc80171d5e00c462a8501055225347818445002a133c0ad80111fb500b600b801b2036139401380310e3a1404083401b802e01c47ed819d030a192438883f1005a01947818321014e001c00d901107423d92013c067004e3aba033c0172026404429c8031035204d480a4027802e404c808806f118e009a010c0211e0500b601683f10c9231fc049806680c301847b2407d9eca01ec0124079802e4044757833905e2403c224882f20363e641d783d902d64052037c0692026001c808890700de237480e406f86963e62036c711061602e2015c02b03020bb403c81dd143a077c19a826906a626dc16640099eca4044004807b00fe3c0c003806d0a02142c80c82f1102901b600b85d114de406a004cf65001201bc1ec8eae8013023480d853b0a02142c80c80091e0600741b682df202a405c30082d705f201b47ed40098a164064280808d203601f400488e9130a084c80a407d803e2c047ed406f80fa3c0c012801f1fb601bc4c28793202901f600b836a80df23943998667202100ce03e8024804303247b240119e0601f4003807b1eca00848098011013a3aba010c0171e0601ec7b28811201e0fd45ee8eaf00164044000803f05ce0e6425087090a0214b423d84f9224615cc6eb4011802e3c0c03d8f650002004480780330ca23e6405e8bf92021004600b844d0822142c13088332031003e01080110c6a132c007406b802e29c2007c00f011e01ac0378099014203e404a80f50c76014c0a582d28143001c0508de907e60fd446e8277022206844ef80a307e63e92051c3f3031a3dda050c2fb014209c404d40a1849a35e412483a306f10266037863b05aa1e94168800f00420d440da80fd04b2028c124810b04b901be17183db00d6023c00383f50c760fcc16882d305f60ca4037803711ba0444133824904e20264050809b16c9028650f89f90382282204dc017183502661fa8b2907ea0fc41c480248123005c518408d802e0262035c08f000e024401b808d1eca005c1f8807f00d50246048808f01360f341ea83db07c210a204dc63b01360b44037c0a106560ca403740a18746008460781b506fa22b204dc0f9001e0dec04d83a5074e06d204dc331065e01ba048c09107ea02348094095801e0252048c08f000e18ec16982d5011a3f6c04683f1201e007c1f99011064e0bec0078f990a7607fc7b280f9012202561d583ad01b102460298428811f18ec3ba408d8c6a18e430b803a810f005c0444075802e059a039c01702e501a600b8168808b005c057400d808a0a6400680450e2e0fd46258f82801b01a4022800d1eca23740058f891f0e3ddc0a88f48801b0d54006406980e601a47b24073808a1c5c4b2800c80d3005c20580370e2e04347444045808a01a40208f6480d3003411f8045808a3d9400682ff008a3d94062800c808b01a40228017081600dc0b390830dfa102c01b800b1ef63dcc00f8054808b005c205803702e642ac38b8369008a3e02034c017081600dc0058717000205cc85580451ef6102c01b8f81014a3dc202bc0170625015600b8a5e8093005c1cc403f802e0842012c15b002f005c024802500aa00ec7ed901300161c5c80883610eea403c00383b300fe01f446e8f651e06260c08940178092009402a803b1fb6005c01f863f0c92231c5509015201e001c105844d0a161d744158371203900fe46e802500aa012401d8fdb002e3e64272901d02260174034803f0012258c039901107e631fc09c901b203214f408488a3201e1edc02b8cb3202901ce0248f99004a14ec0b7808f114a0e7c80a84910196111465280ce80d3012402a803b022640740128fdb002e213c1498061010e099c1f29011033a3c0c003817d203501560128043016d00fe024802500863d9403f807b000e00fc781404980820234024869d00d2009422480751316015487d8823000e21a456080c110b209b42ba84bd0bba127c885813a80d3012434e808d012a01d40128017206a262c02a8907000e09b41a59031012201f40344049811a0254012807511ba40ec46e804920b614ec094807303ed02360508095004a01d446e8017209e002c4c5809100aa026c003808d04da01347c440a1812a009403a801713160154003826d012201f405080690135028634e88dd209202340268348813701d402a8007004a005c048807d131609b404380a10b4a026c427806104ce3c7a04dc19d1f0d025603a88dd004a005c0218b191f3e026c7d2800b1f5601844c580951e9220f40038b5106ae057c1ed8005060e3b6a04dc025089201d410280171b52262c87d8845104621a4560804f00a2030442c85dd0ace169c526813d04720c743e6409580ea09341258271049e025203ac40b006e078446e8b5500c2213c8658293018e) (q (ReplayFast.packedGroup 6 0x1446e8003048a017c7cf8cf7092e40d2008c00b000640c2006c00b11ba000c02a80091ee240c481d8e071c1640dc7cf800500d2241c431840b001200dc29d8021005e00442778493092a001c28285090b0618343118871008a062c098400980aa004c001840b008a3fa2001c40b00120034001801f006e03244ba4003801a000446e840b03c200740118005000600640634023881610ac01b401d801a007420e8023002700c4009402391ba008c0138025000d009e0058023000e2ca40484025804e0e847c4802f1e910036005840b001a1c8c013802b1d3600b4005800d004a3b1c018c19d0e22029a016c1f51d1500960058001001a009c878802d004a2bca016c00b001a00ac74d840b0e4600cc73f402b80160004006802721e229bc1f28ec7004b09c45e38e94801b0094079800d00d2102c01b801f00b10096003800d081600dc00f8069107a3a22011c001214e0f94127827100ae012c04d400d800201a40118025001a0fdc20583e91cfa1cac05f402587ee102c01183e900d239f4012872b000d009620583f7004600f41f4806906ba04648a689c31d81008e026800511ba3b140798007005e3a4a00ec6670009006620580372196213c1be829301510026000840b008a00dc004835d07ca09c401390f120fa0bec16682e300a500260048005081600dc02d804d1df5005602280368013002c20580151ffa002403a84490002005400e803f10b216cc25e820500324224420908308460d0c028804f0e92079c2ae85dd025a0a840118077010a0242011c00b1b590076224802d0016102c7fe8015889200640238001002a081428385030a02112400c806b00d2009c043800900da14d44228165219e43c425e88a105ae01440278cad026e0214041809f1ac900562058003006e432c1ae800b0816005422481a2802b002c000840b000600dc42790cb06fa017414980150a161404021814106b20af40da8061200609fc7ff4015802a018c2059004802b018c283850308920064000820500d601a40138087001214d442290cf21e212f44508015009e32b47248082803701bc0124005800201040059045000a4094034801b003e0074056883d1eed007600d8045000a032475c4005a04a3c7c2058ff300b601a400e8045000a008c75c40059e3e00147bb401b88163fca009c001001b00340058ebb00160f4481880c91e56008c02d400d8816004c00d802b204a3ad47f48e0b1c0e0324037800c8057102c1e88eb91a7e34ec7528097001b01a4032800c8037004c00d80c91d72237476280290159006e009802b1d7214e446e80491d8a00a400d8ebd000e1114463811900623a4a015c01300de00ac0118069000e16947d2402b91ba009c0158023000d00ae01480b48047023c42840139d8621441e89039019218ec799877500b5003629c90fb120e30e42128b8109de158c25f85d70b561d12005c00b0002102c0f08013000200ac01a80e9007600d4000871700160fd402a8075004e213442f8023211a00343ba800703ea0c7c037903901da40d413a845280ab0104000403b806a00040208f9e806b00ac000801f006a01d4013908300760154079800715e609c483e82fb05560b8c1f081f50019015638b83f51cfa008c846800d03ea075201dc01f00161c5c01d82e3010208743ba81f100a900ee03487170d160e72015c03b0001002e38b8775001600042058ff30082409400f871700563ae41fa8023211a00340338006808b0114000403b8e2e00aa000c40b00760002037c40b01cd01b64398072805f14ec2c6802e80cf01fc01240618816000c0308ea4802314ec00840638892006a00bc01700c5019600b828480c3005c061405b802e0342023c017082100c600b811a805f005c15a402d802e011a015c017021900a600b8a588043005c19f401b802e20ba00ac0170919004600b83928013005c059400180020054809400180020044807400180120004004840b1fb6199c0304009a022006c004802080034064008900f0a1600047ed802f05da01940038031005a0b441698a21202a0e6c3338eae800300043a3806680030044807850b0002007c015901a80030044807805b000200c4014800680cf005c008900f0a16406c3888a3100b7016c16b802c80cb0044807806500ce3c0c00e8bf900f9019e01480b105a10196008900f05da3f6c16b850b00b6004480782ed1fb6007c388802920360004015c1091f3100a6008900f0e22406c385901900563f6c00d801f20223e640148108806300c438a901c80631ea400b84e50292022c38580112032130c807402980020ddc014804d1eca01fc003818115e6099c3fe4001802e3c0c03d8f65007a18dc000800b20260fcc3859099203205a44e18031201d016e3338eaf0fe6105c80a402d85a20b4c02d80b1009a00b2030c065003e00848088f99203614f48a689d705f623741ae901d000e08544188061202d019601081012021016e1ae81251e050026385800903a9006e00b9019002a404c0b4890712a23e6200ac0150036405201fc0170535008600b8eaf089210740109013007e011c28580792031008600b8eaf0892008402381690a0243ec211852d19dd00fe01f8fda80433f6c59990190042404c01fc0171d5e11245999019003206f2013c017030900860108026805b037c7b24027802e) (ReplayFast.packedGroup 2 0x55000a0fcc001840b00023fa402288511d690006003800100aa00140018f711d6a00e400783bb0035001e2058014800b00040208009001a1c2c3ba80070022001446e8003207600a481c4009801600042058009002e00da005c00900063dc40058011001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38406 : (runProg 6 (evenMask 217) (s38406,get4 s38406 0) p38406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h101 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3258,(R (R Z7542 u37 37) u101 101),(R u1 Z4 1)⟩,⟨(R Z988 u81 81),Z4309,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1735 u50 50),Z5405,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2461 48),Z6448,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z247,Z3456,Z247,Z247⟩,⟨(R u85 Z1175 85),Z4711,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5713,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2664,Z6728,Z2664,Z2664⟩⟩,⟨⟨Z401,Z3699,Z401,Z401⟩,⟨(R Z1382 u25 25),Z5061,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2136,Z5857,Z2136,Z2136⟩,⟨(R u118 Z2879 118),Z6961,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 Z702 74),Z3877,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5236,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6113,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3051,(R (R Z7146 u37 37) u101 101),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z7621,(R u65 Z62 65)⟩,⟨Z1022,Z4465,Z1022,Z1022⟩,⟨(R (R Z1788 u3 3) u51 51),Z5513,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z6572 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z293,Z3512,Z293,Z293⟩,⟨(R u32 Z1209 32),Z4763,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,Z5748,Z2002,Z2002⟩,⟨(R u118 Z2772 118),Z6796,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3762,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5097,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),Z5943,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2965,Z7002,Z2965,Z2965⟩⟩,⟨⟨(R Z771 u75 75),Z4023,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1582 32),Z5272,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,(R Z6242 u75 75),Z2344,Z2344⟩,⟨Z3100,(R Z7355 u75 75),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3352,Z7752,(R Z139 u75 75)⟩,⟨Z1041,Z4577,Z1041,Z1041⟩,⟨Z1815,Z5573,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R (R Z6608 u37 37) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3574,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1245 96),Z4879,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5781,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2791,(R (R Z6860 u37 37) u101 101),Z2791,Z2791⟩⟩,⟨⟨(R Z591 u10 10),Z3823,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5145,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2208,(R (R Z6000 u37 37) u101 101),Z2208,Z2208⟩,⟨Z2996,Z7034,Z2996,Z2996⟩⟩,⟨⟨Z894,Z4169,Z894,Z894⟩,⟨(R u32 Z1636 32),Z5327,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),Z6295,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3132,Z7410,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z180,Z3427,(R (R Z7806 u37 37) u101 101),Z180⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4647,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1852,Z5669,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3642,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1335 89),Z4942,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2074 112),Z5828,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2831,(R Z6928 u75 75),Z2831,Z2831⟩⟩,⟨⟨(R Z643 u9 9),Z3856,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1511 89),Z5192,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2249 48),Z6068,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3031,Z7094,Z3031,Z3031⟩⟩,⟨⟨Z936,Z4237,Z936,Z936⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),Z6378,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3184 u54 54),Z7498,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3262,Z7548,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z999,Z4352,Z999,Z999⟩,⟨Z1750,Z5412,Z1750,Z1750⟩,⟨(R u48 Z2468 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z258,Z3489,Z258,Z258⟩,⟨(R u85 Z1185 85),Z4720,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1967 118),Z5720,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2671,(R (R Z6740 u37 37) u101 101),Z2671,Z2671⟩⟩,⟨⟨(R u74 Z496 74),Z3706,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u89 Z1397 89),Z5065,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2142,Z5864,Z2142,Z2142⟩,⟨(R u113 Z2927 113),Z6967,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z721,Z3881,Z721,Z721⟩,⟨(R u96 Z1559 96),Z5253,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z6119,Z2308,Z2308⟩,⟨Z3056,(R (R Z7151 u37 37) u101 101),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3323,Z7735,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,Z4511,Z1027,Z1027⟩,⟨Z1797,Z5531,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3531,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1216 32),Z4778,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5752,Z2021,Z2021⟩,⟨(R u118 Z2776 118),Z6802,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z518,Z3767,Z518,Z518⟩,⟨(R u96 Z1444 96),Z5116,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z5960,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7008,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5288,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R (R (R Z6263 u37 37) u75 75) u101 101),Z2348,Z2348⟩,⟨Z3105,(R Z7369 u75 75),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3373,(R (R Z7772 u37 37) u101 101),Z159⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4601,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1822,Z5585,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6623 u37 37) u101 101),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,⟨(R u89 Z1287 89),Z4900,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2045 48),Z5786,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2803,Z6870,Z2803,Z2803⟩⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,⟨(R u89 Z1499 89),Z5156,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2226,Z6014,Z2226,Z2226⟩,⟨Z3005,(R (R (R Z7060 u37 37) u75 75) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R Z908 u50 50),Z4195,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1643 96),Z5335,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3150,Z7451,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z185,Z3433,(R (R Z7814 u37 37) u101 101),Z185⟩,⟨Z1133,Z4673,Z1133,Z1133⟩,⟨Z1859,Z5692,Z1859,Z1859⟩,⟨Z2628,Z6700,Z2628,Z2628⟩⟩,⟨⟨Z359,Z3651,Z359,Z359⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5015,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2105 u9 9),Z5834,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2836 u117 117),Z6936,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z654,Z3861,Z654,Z654⟩,⟨(R u32 Z1521 32),Z5202,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6073,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3037,Z7101,Z3037,Z3037⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4249,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1659,Z5372,Z1659,Z1659⟩,⟨(R u112 Z2429 112),Z6392,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3207,(R (R Z7523 u37 37) u101 101),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u48 (R u32 Z3283 32) 48),(R (R Z7597 u37 37) u101 101),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1012,Z4397,Z1012,Z1012⟩,⟨Z1756,Z5416,Z1756,Z1756⟩,⟨(R u112 Z2473 112),Z6546,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z263,Z3498,Z263,Z263⟩,⟨(R u85 Z1189 85),Z4728,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2675,(R Z6770 u75 75),Z2675,Z2675⟩⟩,⟨⟨(R u74 Z500 74),Z3737,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨(R Z2159 u10 10),Z5869,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z6993 u37 37) u101 101),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z737,Z3975,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5261,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2317 u37 37),Z6144,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3077,(R (R (R Z7312 u37 37) u75 75) u101 101),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3327,(R (R Z7741 u37 37) u101 101),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1031,Z4535,Z1031,Z1031⟩,⟨Z1801,Z5548,Z1801,Z1801⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z304,Z3538,Z304,Z304⟩,⟨(R u96 Z1229 96),Z4794,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u101 101),Z5766,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2780 118),Z6811,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3774,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5133,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z5978,Z2193,Z2193⟩,⟨Z2985,(R (R Z7013 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4047,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5303,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R Z6270 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3113,(R (R (R Z7374 u37 37) u75 75) u101 101),Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3388,Z7796,(R Z165 u3 3)⟩,⟨(R Z1116 u21 21),Z4625,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1843,Z5616,Z1843,Z1843⟩,⟨(R u113 Z2558 113),Z6632,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3617,Z343,Z343⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4910,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z5813,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2810 u51 51),(R (R Z6893 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z627,Z3832,Z627,Z627⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5177,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2236,Z6024,Z2236,Z2236⟩,⟨(R (R Z3020 u51 51) u57 57),Z7085,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z924,Z4211,Z924,Z924⟩,⟨(R u96 Z1647 96),Z5339,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6350,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3156 u117 117),(R (R Z7462 u37 37) u101 101),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z189,Z3439,Z7821,Z189⟩,⟨Z1148,Z4689,Z1148,Z1148⟩,⟨Z1866,Z5696,Z1866,Z1866⟩,⟨Z2648,Z6712,Z2648,Z2648⟩⟩,⟨⟨Z375,Z3671,Z375,Z375⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5042,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨(R Z2864 u54 54),Z6943,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z668 u69 69),Z3866,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6078,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3043,(R (R Z7129 u37 37) u101 101),Z3043,Z3043⟩⟩,⟨⟨Z972,Z4279,Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5381,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z6418 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3234,Z7530,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u112 (R u96 Z3309 96) 112),(R (R Z7609 u37 37) u101 101),(R u1 Z39 1)⟩,⟨Z1017,Z4417,Z1017,Z1017⟩,⟨Z1762,Z5470,Z1762,Z1762⟩,⟨(R u112 Z2477 112),Z6564,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z285,Z3505,Z285,Z285⟩,⟨Z1199,Z4745,Z1199,Z1199⟩,⟨Z1997,Z5744,Z1997,Z1997⟩,⟨Z2679,(R (R Z6785 u37 37) u101 101),Z2679,Z2679⟩⟩,⟨⟨(R u74 Z504 74),Z3758,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1420 32),Z5077,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5879,Z2167,Z2167⟩,⟨Z2946,Z6998,Z2946,Z2946⟩⟩,⟨⟨Z741,Z3993,Z741,Z741⟩,⟨(R u32 Z1578 32),Z5265,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z6160,Z2334,Z2334⟩,⟨Z3087,(R (R (R Z7324 u37 37) u75 75) u101 101),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3335,(R (R Z7746 u37 37) u101 101),(R u65 Z118 65)⟩,⟨Z1037,Z4568,Z1037,Z1037⟩,⟨Z1811,Z5562,Z1811,Z1811⟩,⟨(R u113 Z2513 113),(R (R Z6602 u37 37) u101 101),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3563,Z314,Z314⟩,⟨(R u96 Z1238 96),Z4860,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u101 101),Z5776,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6848 u37 37) u101 101),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z573,Z3799,Z573,Z573⟩,⟨(R u96 Z1458 96),Z5140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨Z2991,Z7020,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4123,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5309,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R Z6288 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3120,Z7402,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z175,Z3395,(R (R Z7801 u37 37) u101 101),Z175⟩,⟨(R u85 Z1124 85),Z4632,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1847,Z5651,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6650,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3632,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1328 u10 10) u25 25),Z4926,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2067 112),Z5824,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,(R Z6923 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z634,Z3850,Z634,Z634⟩,⟨(R u85 Z1507 85),Z5185,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2240 u75 75),(R Z6038 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3026,Z7089,Z3026,Z3026⟩⟩,⟨⟨(R Z931 u81 81),Z4231,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1651 96),Z5359,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),(R (R Z6370 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3179 u54 54),(R (R Z7467 u37 37) u101 101),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z193,Z3447,Z193,Z193⟩,⟨(R Z1170 u21 21),Z4701,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1870,Z5704,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),Z6721,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3680,Z380,Z380⟩,⟨(R u74 Z1353 74),Z5057,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u73 73),Z5853,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u118 Z2869 118),Z6950,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z679,Z3873,Z679,Z679⟩,⟨(R u32 Z1535 32),Z5224,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6092,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3047,Z7138,Z3047,Z3047⟩⟩,⟨⟨(R Z983 u81 81),Z4296,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1723,Z5395,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6428,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3249,Z7537,Z3249,Z3249⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3259,(R (R Z7543 u37 37) u101 101),(R u1 Z7 1)⟩,⟨Z989,Z4311,Z989,Z989⟩,⟨(R Z1736 u50 50),Z5406,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2462 48),Z6534,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z250,Z3460,Z250,Z250⟩,⟨(R u85 Z1177 85),Z4713,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1950 u54 54),Z5714,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2666,Z6729,Z2666,Z2666⟩⟩,⟨⟨Z403,Z3701,Z403,Z403⟩,⟨(R u89 Z1388 89),Z5062,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2138,Z5859,Z2138,Z2138⟩,⟨Z2891,(R (R Z6963 u37 37) u101 101),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z703 74),Z3878,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5242,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3052,(R (R Z7148 u37 37) u101 101),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3320,Z7631,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,Z4492,Z1023,Z1023⟩,⟨(R (R Z1789 u3 3) u51 51),Z5524,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),Z6574,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3514,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1210 32),Z4769,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5749,Z2009,Z2009⟩,⟨(R u118 Z2773 118),Z6797,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3763,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5100,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2172 74),Z5951,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7005,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4025,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1599 96),Z5276,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u101 101),(R Z6244 u75 75),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3101,(R Z7360 u75 75),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z7768,Z141⟩,⟨(R u85 Z1070 85),Z4579,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1817,Z5574,Z1817,Z1817⟩,⟨(R u113 Z2551 113),(R (R Z6614 u37 37) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3575,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1247 96),Z4880,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z5782,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R (R Z6861 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z605 74),Z3824,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5146,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2209,Z6004,Z2209,Z2209⟩,⟨Z2997,Z7035,Z2997,Z2997⟩⟩,⟨⟨(R Z905 u50 50),Z4171,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1638 32),Z5330,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),Z6300,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3135,(R (R Z7415 u37 37) u101 101),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z182,Z3428,(R (R Z7807 u37 37) u101 101),Z182⟩,⟨(R u85 Z1129 85),Z4656,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1854,Z5671,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6672,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3644,Z353,Z353⟩,⟨(R u89 (R u74 Z1336 74) 89),Z4946,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2076 112),Z5829,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z6929 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R Z644 u9 9),Z3857,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1512 85),Z5196,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2253 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3032,Z7098,Z3032,Z3032⟩⟩,⟨⟨Z941,Z4241,Z941,Z941⟩,⟨(R u96 Z1656 96),Z5369,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6380,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u118 Z3189 118),Z7499,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,Z7553,(R u65 Z19 65)⟩,⟨Z1005,Z4375,Z1005,Z1005⟩,⟨Z1751,Z5413,Z1751,Z1751⟩,⟨(R u48 Z2469 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z259,Z3493,Z259,Z259⟩,⟨(R u85 Z1186 85),Z4723,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1969 118),Z5726,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2672,Z6741,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z497 74),Z3708,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1399 89),Z5066,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6968,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,⟨(R u96 Z1560 96),Z5258,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2311,Z6132,Z2311,Z2311⟩,⟨Z3060,(R (R (R Z7299 u37 37) u75 75) u101 101),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,Z7738,(R u65 Z67 65)⟩,⟨Z1028,Z4512,Z1028,Z1028⟩,⟨Z1798,Z5537,Z1798,Z1798⟩,⟨(R u112 Z2487 112),Z6586,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3533,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,⟨(R u118 Z2777 118),Z6804,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z519,Z3769,Z519,Z519⟩,⟨(R u96 Z1445 96),Z5122,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R Z5966 u75 75),Z2183,Z2183⟩,⟨Z2978,(R (R Z7009 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4035,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5289,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6264 u37 37) u75 75) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3107,(R (R (R Z7370 u37 37) u75 75) u101 101),Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z160,Z3375,(R (R Z7773 u37 37) u101 101),Z160⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4611,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6624 u37 37) u101 101),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z332,Z3614,Z332,Z332⟩,⟨(R u89 Z1293 89),Z4902,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2047 48),Z5787,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2807,Z6887,Z2807,Z2807⟩⟩,⟨⟨Z620,Z3829,Z620,Z620⟩,⟨(R u85 Z1500 85),Z5160,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2227,Z6018,Z2227,Z2227⟩,⟨Z3006,Z7068,Z3006,Z3006⟩⟩,⟨⟨Z920,Z4197,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5336,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z6328,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3152 u117 117),(R (R Z7453 u37 37) u101 101),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z186,Z3434,(R (R Z7815 u37 37) u101 101),Z186⟩,⟨(R u118 Z1134 118),Z4676,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨Z2645,Z6704,Z2645,Z2645⟩⟩,⟨⟨Z365,Z3653,Z365,Z365⟩,⟨(R u89 Z1340 89),Z5020,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5836,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2837 u117 117),Z6937,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z660,Z3862,Z660,Z660⟩,⟨(R u32 Z1522 32),Z5203,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6074,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3038,Z7103,Z3038,Z3038⟩⟩,⟨⟨Z967,Z4255,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5374,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2430 112),Z6396,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3211,Z7524,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u48 (R u32 Z3284 32) 48),(R (R Z7605 u37 37) u101 101),Z35⟩,⟨Z1014,Z4401,Z1014,Z1014⟩,⟨Z1759,Z5417,Z1759,Z1759⟩,⟨(R u112 Z2474 112),Z6548,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z267,Z3500,Z267,Z267⟩,⟨(R u85 Z1190 85),Z4729,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1984,Z5741,Z1984,Z1984⟩,⟨Z2676,(R (R (R Z6771 u37 37) u75 75) u101 101),Z2676,Z2676⟩⟩,⟨⟨(R u74 Z501 74),Z3738,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),Z5870,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2936 113),Z6994,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z738,Z3981,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5262,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2319 u37 37),Z6148,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3078,(R Z7316 u75 75),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R (R Z7742 u37 37) u101 101),(R u65 Z71 65)⟩,⟨Z1034,Z4536,Z1034,Z1034⟩,⟨Z1808,Z5550,Z1808,Z1808⟩,⟨(R u113 Z2508 113),Z6598,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3539,Z308,Z308⟩,⟨(R u96 Z1232 96),Z4843,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u101 101),Z5773,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6814,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3793,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨Z2987,(R (R Z7014 u37 37) u101 101),Z2987,Z2987⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4059,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5304,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z6272 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3114,(R (R (R Z7375 u37 37) u75 75) u101 101),Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z172,Z3392,(R (R Z7797 u37 37) u101 101),Z172⟩,⟨(R (R Z1117 u21 21) u54 54),Z4627,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1844,Z5624,Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3618,Z344,Z344⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4915,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z5815,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2813 u51 51),Z6898,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z628,Z3842,Z628,Z628⟩,⟨(R u89 Z1504 89),Z5178,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2237 u75 75),Z6026,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7086,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z926,Z4212,Z926,Z926⟩,⟨(R u96 Z1648 96),Z5348,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z6351,Z2401,Z2401⟩,⟨(R Z3157 u117 117),(R (R Z7464 u37 37) u101 101),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z190,Z3443,Z7828,Z190⟩,⟨Z1155,Z4693,Z1155,Z1155⟩,⟨Z1867,Z5697,Z1867,Z1867⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6715 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3672,Z377,Z377⟩,⟨(R u74 Z1347 74),Z5053,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2112,Z5849,Z2112,Z2112⟩,⟨Z2865,Z6944,Z2865,Z2865⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3867,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5213,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6080,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3044,Z7131,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4283,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5391,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z6420 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3235,(R (R Z7531 u37 37) u101 101),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u112 (R u96 Z3310 96) 112),(R (R Z7610 u37 37) u101 101),(R u1 Z41 1)⟩,⟨Z1018,Z4419,Z1018,Z1018⟩,⟨Z1763,Z5505,Z1763,Z1763⟩,⟨(R u112 Z2478 112),Z6566,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z287,Z3506,Z287,Z287⟩,⟨Z1201,Z4746,Z1201,Z1201⟩,⟨(R Z1998 u37 37),Z5745,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2680,Z6786,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z505 74),Z3759,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1424 32),Z5078,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z5914,Z2168,Z2168⟩,⟨Z2958,Z6999,Z2958,Z2958⟩⟩,⟨⟨Z742,Z4003,Z742,Z742⟩,⟨(R u32 Z1579 32),Z5266,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6164,Z2340,Z2340⟩,⟨Z3092,(R Z7330 u75 75),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R (R Z7747 u37 37) u101 101),(R u65 Z126 65)⟩,⟨Z1038,Z4569,Z1038,Z1038⟩,⟨Z1812,Z5563,Z1812,Z1812⟩,⟨(R u113 Z2518 113),(R (R Z6603 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z315,Z3564,Z315,Z315⟩,⟨(R u96 Z1241 96),Z4862,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6856 u37 37) u101 101),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z586 u10 10),Z3800,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨Z2204,(R (R Z5997 u37 37) u101 101),Z2204,Z2204⟩,⟨Z2993,Z7025,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4124,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1629 32),Z5311,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R Z6290 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3121,(R (R Z7403 u37 37) u101 101),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z176,Z3397,(R (R Z7802 u37 37) u101 101),Z176⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4633,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6652,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3633,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1329 u25 25),Z4931,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2070 112),Z5825,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,(R (R (R Z6924 u37 37) u75 75) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z638,Z3852,Z638,Z638⟩,⟨Z1508,Z5186,Z1508,Z1508⟩,⟨(R Z2241 u75 75),Z6046,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3028,Z7091,Z3028,Z3028⟩⟩,⟨⟨(R Z932 u81 81),Z4233,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1652 96),Z5360,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R (R Z6371 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3180 u54 54),(R (R Z7493 u37 37) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u21 21),Z4705,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨Z2659,Z6722,Z2659,Z2659⟩⟩,⟨⟨Z385,Z3684,Z385,Z385⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨(R Z2133 u73 73),Z5854,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u118 Z2870 118),(R (R Z6951 u37 37) u101 101),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z680,Z3874,Z680,Z680⟩,⟨(R u96 Z1546 96),Z5225,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6093,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3048,Z7139,Z3048,Z3048⟩⟩,⟨⟨(R Z984 u81 81),Z4299,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1727,Z5396,Z1727,Z1727⟩,⟨(R u48 Z2456 48),Z6436,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3251,Z7538,Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3260,(R (R Z7544 u37 37) u101 101),(R u1 Z13 1)⟩,⟨Z992,Z4323,Z992,Z992⟩,⟨(R Z1737 u50 50),Z5410,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2465 48),Z6536,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z251,Z3465,Z251,Z251⟩,⟨(R u85 Z1178 85),Z4717,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u118 Z1962 118),Z5715,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2669,Z6734,Z2669,Z2669⟩⟩,⟨⟨Z404,Z3703,Z404,Z404⟩,⟨(R u89 Z1390 89),Z5063,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2139,Z5861,Z2139,Z2139⟩,⟨(R u113 Z2921 113),Z6964,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z714 74),Z3879,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z5247,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6115,Z2302,Z2302⟩,⟨Z3054,(R (R Z7149 u37 37) u101 101),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R (R Z7733 u37 37) u101 101),(R u65 Z64 65)⟩,⟨Z1024,Z4493,Z1024,Z1024⟩,⟨(R (R Z1791 u3 3) u51 51),Z5526,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),Z6576,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3527,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1212 32),Z4773,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5750,Z2010,Z2010⟩,⟨(R u118 Z2774 118),(R (R Z6798 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3764,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5104,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2177 74),Z5954,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7006,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z4027,Z774,Z774⟩,⟨(R u96 Z1600 96),Z5280,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u101 101),(R Z6260 u75 75),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3103,(R (R (R Z7362 u37 37) u75 75) u101 101),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z152,Z3357,(R (R Z7769 u37 37) u101 101),Z152⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4587,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z6616 u37 37) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3577,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1281 89),Z4888,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2041 48),Z5784,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R (R Z6862 u37 37) u101 101),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z606 74),Z3826,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5147,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2217,Z6006,Z2217,Z2217⟩,⟨Z2998,(R Z7054 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R Z906 u50 50),Z4172,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1640 32),Z5332,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2378 112),Z6316,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3141,Z7444,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z183,Z3430,(R (R Z7812 u37 37) u101 101),Z183⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4663,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3647,Z354,Z354⟩,⟨(R u89 Z1337 89),Z5001,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R Z2834 u117 117),(R Z6930 u75 75),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z647,Z3859,Z647,Z647⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R (R Z6071 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3034,(R (R Z7099 u37 37) u101 101),Z3034,Z3034⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4243,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5370,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6388,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3190,Z7500,Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u48 (R u32 Z3274 32) 48),Z7562,(R u65 Z23 65)⟩,⟨Z1010,Z4389,Z1010,Z1010⟩,⟨Z1752,Z5414,Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R (R Z6540 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z261,Z3495,Z261,Z261⟩,⟨(R u85 Z1187 85),Z4725,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u118 Z1970 118),Z5727,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2673,Z6742,Z2673,Z2673⟩⟩,⟨⟨(R u74 Z498 74),Z3710,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1401 89),Z5067,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2157,Z5866,Z2157,Z2157⟩,⟨(R u113 Z2930 113),Z6969,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,⟨(R u96 Z1561 96),Z5259,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R (R Z6138 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3067,(R Z7307 u75 75),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z7739,(R u65 Z68 65)⟩,⟨Z1029,Z4529,Z1029,Z1029⟩,⟨Z1799,Z5543,Z1799,Z1799⟩,⟨(R u49 Z2500 49),Z6588,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z300,Z3534,Z300,Z300⟩,⟨(R u32 Z1219 32),Z4789,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,Z5764,Z2023,Z2023⟩,⟨(R u118 Z2778 118),Z6805,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z522,Z3771,Z522,Z522⟩,⟨(R u96 Z1446 96),Z5127,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R Z5968 u75 75),Z2189,Z2189⟩,⟨Z2979,(R (R Z7010 u37 37) u101 101),Z2979,Z2979⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4039,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R Z6267 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3108,(R (R (R Z7371 u37 37) u75 75) u101 101),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z161,Z3384,(R (R Z7774 u37 37) u101 101),Z161⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4617,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1834,Z5597,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R (R Z6626 u37 37) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,Z3615,Z333,Z333⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4903,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z5788,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2808 u51 51),Z6888,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z621,Z3830,Z621,Z621⟩,⟨(R u85 Z1501 85),Z5167,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨Z3009,(R (R Z7074 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z921,Z4199,Z921,Z921⟩,⟨(R u96 Z1645 96),Z5337,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6336,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3153 u117 117),Z7455,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z187,Z3436,(R (R Z7816 u37 37) u101 101),Z187⟩,⟨Z1138,Z4677,Z1138,Z1138⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨Z2646,Z6708,Z2646,Z2646⟩⟩,⟨⟨Z366,Z3656,Z366,Z366⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5024,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5837,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2839 u117 117),(R (R Z6938 u37 37) u101 101),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3863,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5204,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6075,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3041,Z7104,Z3041,Z3041⟩⟩,⟨⟨Z968,Z4259,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2431 112),Z6414,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3222,Z7527,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3300 96) 112),(R (R Z7606 u37 37) u101 101),(R u1 Z36 1)⟩,⟨Z1015,Z4405,Z1015,Z1015⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u112 Z2475 112),Z6556,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z269,Z3501,Z269,Z269⟩,⟨Z1192,Z4731,Z1192,Z1192⟩,⟨Z1995,Z5742,Z1995,Z1995⟩,⟨Z2677,(R Z6772 u75 75),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z502 74),Z3741,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1418 32),Z5071,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5871,Z2164,Z2164⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6995,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5263,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6156,Z2327,Z2327⟩,⟨Z3080,(R Z7318 u75 75),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3331,(R (R Z7744 u37 37) u101 101),(R u65 Z115 65)⟩,⟨Z1035,Z4537,Z1035,Z1035⟩,⟨Z1809,Z5560,Z1809,Z1809⟩,⟨(R u113 Z2509 113),Z6600,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3540,Z309,Z309⟩,⟨(R u96 Z1235 96),Z4848,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u101 101),Z5774,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6840 u37 37) u101 101),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3794,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5138,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2200,Z5992,Z2200,Z2200⟩,⟨Z2988,(R (R Z7015 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4101,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R Z6280 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3115,(R (R (R Z7376 u37 37) u75 75) u101 101),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z173,Z3393,(R (R Z7799 u37 37) u101 101),Z173⟩,⟨(R (R Z1119 u21 21) u54 54),Z4628,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6646,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z3619,Z345,Z345⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4916,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z5816,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2819,Z6899,Z2819,Z2819⟩⟩,⟨⟨Z632,Z3847,Z632,Z632⟩,⟨(R u89 Z1505 89),Z5183,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2238 u75 75),Z6030,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7087 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z927,Z4221,Z927,Z927⟩,⟨(R u96 Z1649 96),Z5353,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6366,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3158,(R (R Z7465 u37 37) u101 101),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z191,Z3445,Z7842,Z191⟩,⟨Z1167,Z4697,Z1167,Z1167⟩,⟨Z1868,Z5701,Z1868,Z1868⟩,⟨(R (R Z2650 u50 50) u51 51),Z6717,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3675,Z378,Z378⟩,⟨(R u74 Z1349 74),Z5055,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2115,Z5851,Z2115,Z2115⟩,⟨(R Z2866 u54 54),Z6946,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3868,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5217,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6089,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3045,Z7135,Z3045,Z3045⟩⟩,⟨⟨Z980,Z4291,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5393,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),Z6424,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3236,Z7532,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3317,(R (R Z7611 u37 37) u101 101),(R u1 Z42 1)⟩,⟨Z1019,Z4449,Z1019,Z1019⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6568,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z288,Z3508,Z288,Z288⟩,⟨(R u32 Z1203 32),Z4751,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1999 u37 37),Z5746,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u49 Z2692 49),Z6787,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3760,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5083,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z5930,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2959,Z7000,Z2959,Z2959⟩⟩,⟨⟨Z747,Z4011,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5267,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u101 101),(R Z6238 u75 75),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3093,(R Z7353 u75 75),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,Z7748,(R u65 Z127 65)⟩,⟨Z1039,Z4572,Z1039,Z1039⟩,⟨Z1813,Z5564,Z1813,Z1813⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6604 u37 37) u101 101),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z316,Z3566,Z316,Z316⟩,⟨(R u96 Z1242 96),Z4863,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5778,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2787,(R (R Z6857 u37 37) u101 101),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u10 10),Z3820,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1476,Z5143,Z1476,Z1476⟩,⟨Z2205,(R (R Z5998 u37 37) u101 101),Z2205,Z2205⟩,⟨Z2994,Z7031,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4147,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1632 32),Z5312,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),(R Z6292 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3125,Z7407,Z3125,Z3125⟩⟩⟩,⟨⟨⟨Z177,Z3399,(R (R Z7804 u37 37) u101 101),Z177⟩,⟨(R u85 Z1126 85),Z4639,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3639,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4932,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2071 112),Z5826,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,(R Z6925 u75 75),Z2823,Z2823⟩⟩,⟨⟨(R Z639 u9 9),Z3854,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5189,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2243 48),Z6050,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3029,Z7092,Z3029,Z3029⟩⟩,⟨⟨(R Z933 u81 81),Z4235,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1653 96),Z5362,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),(R (R Z6372 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3181,Z7494,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3454,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1172 u21 21),Z4707,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5707,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2661,(R (R Z6723 u37 37) u101 101),Z2661,Z2661⟩⟩,⟨⟨Z391,Z3686,Z391,Z391⟩,⟨Z1380,Z5059,Z1380,Z1380⟩,⟨(R Z2134 u73 73),Z5855,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2872,Z6952,Z2872,Z2872⟩⟩,⟨⟨(R Z694 u10 10),Z3875,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1547 96),Z5229,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6095,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3049,Z7142,Z3049,Z3049⟩⟩,⟨⟨(R Z985 u81 81),Z4301,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1733 u50 50),Z5403,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2457 48),Z6440,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3252,(R (R Z7539 u37 37) u101 101),Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3261,(R (R Z7545 u37 37) u101 101),(R u1 Z14 1)⟩,⟨Z993,Z4349,Z993,Z993⟩,⟨Z1749,Z5411,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z257,Z3488,Z257,Z257⟩,⟨Z1181,Z4719,Z1181,Z1181⟩,⟨(R u118 Z1966 118),Z5716,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2670,Z6735,Z2670,Z2670⟩⟩,⟨⟨Z405,Z3704,Z405,Z405⟩,⟨Z1395,Z5064,Z1395,Z1395⟩,⟨Z2141,Z5862,Z2141,Z2141⟩,⟨(R u113 Z2924 113),Z6965,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z715 74),Z3880,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1558 96),Z5252,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,Z6116,Z2305,Z2305⟩,⟨Z3055,(R (R Z7150 u37 37) u101 101),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,Z7734,(R u65 Z65 65)⟩,⟨Z1025,Z4509,Z1025,Z1025⟩,⟨Z1796,Z5529,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6578,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3528,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1215 32),Z4775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z5751,Z2020,Z2020⟩,⟨(R u118 Z2775 118),Z6799,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z511 74),Z3765,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1440 96),Z5110,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z5956,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7007,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z4029,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1601 96),Z5287,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u101 101),(R (R (R Z6262 u37 37) u75 75) u101 101),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3104,(R Z7364 u75 75),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R (R Z7770 u37 37) u101 101),Z158⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4588,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1821,Z5581,Z1821,Z1821⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6620 u37 37) u101 101),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3591,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1284 89),Z4889,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z6867,Z2797,Z2797⟩⟩,⟨⟨(R Z616 u75 75),Z3827,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u89 Z1498 89),Z5152,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨Z2999,(R Z7055 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z907 u50 50),Z4191,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1642 32),Z5334,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3147,(R (R Z7445 u37 37) u101 101),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z184,Z3432,(R (R Z7813 u37 37) u101 101),Z184⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4671,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1858,Z5681,Z1858,Z1858⟩,⟨Z2626,Z6696,Z2626,Z2626⟩⟩,⟨⟨Z356,Z3649,Z356,Z356⟩,⟨(R u89 Z1338 89),Z5007,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨(R Z2835 u117 117),Z6933,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z648,Z3860,Z648,Z648⟩,⟨(R u32 Z1520 32),Z5198,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3035,Z7100,Z3035,Z3035⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4245,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5371,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6390,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u118 Z3201 118),Z7522,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u48 (R u32 Z3280 32) 48),(R (R Z7589 u37 37) u101 101),(R u65 Z27 65)⟩,⟨Z1011,Z4391,Z1011,Z1011⟩,⟨Z1754,Z5415,Z1754,Z1754⟩,⟨(R u112 Z2472 112),Z6542,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z262,Z3496,Z262,Z262⟩,⟨(R u85 Z1188 85),Z4727,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1972 u101 101),Z5733,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2674,Z6746,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z499 74),Z3733,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1411 u75 75),Z5068,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2158 u10 10),Z5867,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2933 113),Z6992,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z736,Z3954,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5260,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2316 u37 37),(R (R Z6140 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3075,(R Z7311 u75 75),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3326,Z7740,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1030,Z4533,Z1030,Z1030⟩,⟨Z1800,Z5547,Z1800,Z1800⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6592,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z303,Z3536,Z303,Z303⟩,⟨(R u32 Z1221 32),Z4793,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u101 101),Z5765,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u118 Z2779 118),(R (R Z6810 u37 37) u101 101),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z531,Z3773,Z531,Z531⟩,⟨(R u96 Z1450 96),Z5132,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,Z5974,Z2192,Z2192⟩,⟨Z2984,(R (R Z7012 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4045,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5298,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z6268 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3109,(R (R (R Z7373 u37 37) u75 75) u101 101),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3385,(R (R Z7775 u37 37) u101 101),(R Z164 u3 3)⟩,⟨Z1095,Z4619,Z1095,Z1095⟩,⟨Z1839,Z5603,Z1839,Z1839⟩,⟨(R u113 Z2557 113),(R (R Z6628 u37 37) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z336,Z3616,Z336,Z336⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4904,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2050 48),Z5801,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2809 u51 51),Z6891,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z622,Z3831,Z622,Z622⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨Z923,Z4209,Z923,Z923⟩,⟨(R u96 Z1646 96),Z5338,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6349,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3155 u117 117),(R (R Z7461 u37 37) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z188,Z3437,(R (R Z7817 u37 37) u101 101),Z188⟩,⟨(R u118 Z1140 118),Z4685,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1865,Z5695,Z1865,Z1865⟩,⟨Z2647,Z6710,Z2647,Z2647⟩⟩,⟨⟨Z372,Z3658,Z372,Z372⟩,⟨(R u89 Z1342 89),Z5041,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5842,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2840,Z6939,Z2840,Z2840⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3864,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5205,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6076,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3042,Z7105,Z3042,Z3042⟩⟩,⟨⟨Z971,Z4275,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5379,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2432 112),Z6416,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3228,Z7529,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u112 (R u96 Z3306 96) 112),(R (R Z7608 u37 37) u101 101),(R u1 Z38 1)⟩,⟨Z1016,Z4411,Z1016,Z1016⟩,⟨Z1761,Z5467,Z1761,Z1761⟩,⟨(R u112 Z2476 112),Z6560,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z270,Z3503,Z270,Z270⟩,⟨Z1193,Z4732,Z1193,Z1193⟩,⟨Z1996,Z5743,Z1996,Z1996⟩,⟨Z2678,Z6784,Z2678,Z2678⟩⟩,⟨⟨(R u74 Z503 74),Z3756,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1419 32),Z5072,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5872,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6997,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z740,Z3987,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5264,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,Z6158,Z2328,Z2328⟩,⟨Z3086,(R Z7319 u75 75),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3333,(R (R Z7745 u37 37) u101 101),(R u65 Z117 65)⟩,⟨Z1036,Z4549,Z1036,Z1036⟩,⟨Z1810,Z5561,Z1810,Z1810⟩,⟨(R u113 Z2512 113),(R (R Z6601 u37 37) u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3542,Z310,Z310⟩,⟨(R u96 Z1236 96),Z4854,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,Z5775,Z2028,Z2028⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6846,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z565,Z3797,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z5994,Z2202,Z2202⟩,⟨Z2989,Z7019,Z2989,Z2989⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4117,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z5306,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),(R Z6284 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3119,Z7398,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z174,Z3394,(R (R Z7800 u37 37) u101 101),Z174⟩,⟨(R u85 Z1122 85),Z4629,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1846,Z5649,Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3620,Z346,Z346⟩,⟨Z1307,Z4921,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5823,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2820,(R Z6922 u75 75),Z2820,Z2820⟩⟩,⟨⟨Z633,Z3848,Z633,Z633⟩,⟨(R u85 Z1506 85),Z5184,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2239 u75 75),Z6032,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7088,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z4229,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),Z5357,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6368,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3164,(R (R Z7466 u37 37) u101 101),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z192,Z3446,Z192,Z192⟩,⟨(R Z1169 u21 21),Z4699,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1869,Z5702,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z6718,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3677,Z379,Z379⟩,⟨(R u74 Z1350 74),Z5056,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2121,Z5852,Z2121,Z2121⟩,⟨(R u118 Z2867 118),Z6949,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z671,Z3869,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5221,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6090,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3046,(R (R Z7137 u37 37) u101 101),Z3046,Z3046⟩⟩,⟨⟨Z982,Z4293,Z982,Z982⟩,⟨Z1712,Z5394,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6426,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3248,Z7535,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3318,Z7619,(R u1 Z45 1)⟩,⟨Z1021,Z4452,Z1021,Z1021⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z289,Z3510,Z289,Z289⟩,⟨(R u32 Z1206 32),Z4757,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2001 u37 37),Z5747,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u118 Z2771 118),Z6793,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3761,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5091,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5942,Z2170,Z2170⟩,⟨Z2962,(R (R Z7001 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z749,Z4017,Z749,Z749⟩,⟨(R u32 Z1581 32),Z5269,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u101 101),(R Z6239 u75 75),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3099,(R (R (R Z7354 u37 37) u75 75) u101 101),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7751,(R u65 Z130 65)⟩,⟨Z1040,Z4575,Z1040,Z1040⟩,⟨Z1814,Z5565,Z1814,Z1814⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6606 u37 37) u101 101),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z320,Z3572,Z320,Z320⟩,⟨(R u96 Z1244 96),Z4867,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5779,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2789,(R (R Z6859 u37 37) u101 101),Z2789,Z2789⟩⟩,⟨⟨Z590,Z3821,Z590,Z590⟩,⟨Z1482,Z5144,Z1482,Z1482⟩,⟨Z2206,(R (R Z5999 u37 37) u101 101),Z2206,Z2206⟩,⟨Z2995,Z7032,Z2995,Z2995⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R u32 Z1633 32),Z5317,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),Z6294,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3131 u57 57),Z7409,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z179,Z3424,(R (R Z7805 u37 37) u101 101),Z179⟩,⟨(R u85 Z1127 85),Z4645,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1851,Z5668,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3641,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1331 u10 10) u25 25),Z4940,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u112 Z2073 112),Z5827,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2830,(R Z6926 u75 75),Z2830,Z2830⟩⟩,⟨⟨(R Z640 u9 9),Z3855,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5191,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2248 48),Z6066,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3030,Z7093,Z3030,Z3030⟩⟩,⟨⟨(R Z934 u81 81),Z4236,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1654 96),Z5363,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6374,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3182 u54 54),Z7497,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3455,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1174 u21 21),Z4708,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z1946 u37 37),Z5712,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2662,Z6724,Z2662,Z2662⟩⟩,⟨⟨Z400,Z3697,Z400,Z400⟩,⟨(R Z1381 u25 25),Z5060,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2135 u73 73),Z5856,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u118 Z2878 118),Z6957,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z697 u10 10),Z3876,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5230,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R Z6108 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3050,(R (R Z7145 u37 37) u101 101),Z3050,Z3050⟩⟩,⟨⟨(R Z986 u81 81),Z4303,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1734,Z5404,Z1734,Z1734⟩,⟨(R u48 Z2458 48),Z6444,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3253,(R (R Z7540 u37 37) u101 101),Z3253,Z3253⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38406 ok38406)
