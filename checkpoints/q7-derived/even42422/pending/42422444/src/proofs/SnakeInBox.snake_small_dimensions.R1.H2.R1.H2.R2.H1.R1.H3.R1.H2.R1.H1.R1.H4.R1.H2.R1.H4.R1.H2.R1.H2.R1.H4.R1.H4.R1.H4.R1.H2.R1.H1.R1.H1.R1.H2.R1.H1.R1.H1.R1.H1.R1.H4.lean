import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s15698 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2105358) (lf 286725) (lf 286725)) (node (lf 8120639541) (lf 16509780086) (lf 8120639541) (lf 8120639541)) (lf 1648379043718479918) (lf 1116978477548199964)) (node (node (lf 10256777044239291973655) (lf 10805526636) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 1564833) (lf 1153060609204125884) (lf 1144050653250650147)) (node (node (lf 98967590600869) (lf 115456103563276) (lf 98967590600869) (lf 98967590600869)) (lf 1728595) (lf 3440925) (lf 1144000075715526684)) (node (node (lf 16174686383) (lf 97867541135396) (lf 16174686383) (lf 16174686383)) (lf 8389369947) (lf 3514795) (lf 9150422830154240180278))) (node (node (node (lf 9740205152083120300036) (lf 141302814277658) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 104466222637234) (lf 139104933028053) (lf 783720897659125804)) (node (node (lf 10268893321) (lf 7231799291609604079624) (lf 10268893321) (lf 10268893321)) (lf 1613893) (lf 1056895) (lf 5829873772398985314328)) (node (node (lf 57727112241161) (lf 13153894414) (lf 57727112241161) (lf 57727112241161)) (lf 16443416787) (lf 3506473) (lf 837756397344473118)) (node (node (lf 1482805) (lf 108862791794726) (lf 1482805) (lf 1482805)) (lf 8523603999) (lf 3482023) (lf 1135009369000984634))) (node (node (node (lf 43432789811215) (lf 13153894433) (lf 43432789811215) (lf 43432789811215)) (lf 12685058221) (lf 136905775308983) (lf 1116988373153112110)) (node (node (lf 34636696870935) (lf 9127804936) (lf 34636696870935) (lf 34636696870935)) (lf 1646665) (lf 3293443) (lf 9372080980121890029592)) (node (node (lf 8560118009301034123428) (lf 91269531746326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122609976631447) (lf 3473729) (lf 9372026940224896368670)) (node (node (lf 16443220149) (lf 11946377266) (lf 16443220149) (lf 16443220149)) (lf 1810593) (lf 3187075) (lf 9372026969911710318676))) (node (node (node (lf 114361021759633) (lf 1157532868319674418) (lf 114361021759633) (lf 114361021759633)) (lf 12819325103) (lf 9445854497302812360888) (lf 1144016568389754938)) (node (node (lf 270353) (lf 11140382732) (lf 270353) (lf 270353)) (lf 8560226109437932765320) (lf 3244303) (lf 810733700873879580)) (node (node (lf 11142328850567662002214) (lf 801731996492808218) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 5973385241) (lf 3490121) (lf 6863008546213539004462)) (node (node (lf 135801968418983) (lf 14093746258) (lf 135801968418983) (lf 135801968418983)) (lf 136905372803241) (lf 774698305241579536) (lf 141296371859464)))) (node (node (node (node (lf 4630585349) (lf 17247879182) (lf 4630585349) (lf 4630585349)) (node (lf 12416639157) (lf 1044950569653698642) (lf 12416639157) (lf 12416639157)) (lf 111225898279995991998988336) (lf 837756396606275614)) (node (node (lf 118208171548823) (lf 74768535617544) (lf 118208171548823) (lf 118208171548823)) (lf 1548449) (lf 69827243729007) (lf 5756068777307456864272)) (node (node (lf 1368103) (lf 10066509838) (lf 1368103) (lf 1368103)) (lf 1522266157846519874) (lf 3195173) (lf 756691604856963102)) (node (node (lf 11879653521) (lf 127554355527716) (lf 11879653521) (lf 11879653521)) (lf 8389369933) (lf 3228003) (lf 9371900852629469298742))) (node (node (node (lf 110512261177481) (lf 11006910500) (lf 110512261177481) (lf 110512261177481)) (lf 12752216242) (lf 138555110105300) (lf 1080958476085649452)) (node (node (lf 50029859676187) (lf 7231862342004387381256) (lf 50029859676187) (lf 50029859676187)) (lf 14228717765) (lf 2105599) (lf 6641539518842936737816)) (node (node (lf 89464347826477860678565896) (lf 884750) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9003002018649834406084) (lf 3277107) (lf 8855274911780210950174)) (node (node (lf 11363464596172608782372) (lf 135251071254566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 778329) (lf 3277173) (lf 1144024264971223112))) (node (node (node (lf 1216014783430770703) (lf 17248698450) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091053) (lf 136356019486902) (lf 1116991671687872547)) (node (node (lf 34636696838159) (lf 9076743914961557405704) (lf 34636696838159) (lf 34636696838159)) (lf 57729259970569) (lf 3416479) (lf 711654508132024348)) (node (node (lf 8560118009301034107016) (lf 115458787917846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 135804653068487) (lf 3178821) (lf 9371846801737359360040)) (node (node (lf 31339772796967) (lf 13154222148) (lf 31339772796967) (lf 31339772796967)) (lf 2105553) (lf 3391869) (lf 1135039055815114842))) (node (node (node (lf 14295474329) (lf 1157552660737228868) (lf 14295474329) (lf 14295474329)) (lf 12819292319) (lf 69827377979483) (lf 139646433067075)) (node (node (lf 1319057) (lf 13153894412) (lf 1319057) (lf 1319057)) (lf 100344827939109294114897932) (lf 3277079) (lf 837755298638151708)) (node (node (lf 12752126127) (lf 884762) (lf 12752126127) (lf 12752126127)) (lf 14564384981) (lf 3227987) (lf 9297996778346138517550)) (node (node (lf 135802505322647) (lf 14093860946) (lf 135802505322647) (lf 135802505322647)) (lf 136355549880488) (lf 1080943082922860560) (lf 90170758299660)))) (node (node (node (node (lf 1122313) (lf 10805755926) (lf 1122313) (lf 1122313)) (node (lf 12416622761) (lf 1108000964973789266) (lf 12416622761) (lf 12416622761)) (lf 140753663295664) (lf 1134993975838007326)) (node (node (lf 117659959230615) (lf 882780298318807048) (lf 117659959230615) (lf 117659959230615)) (lf 2105529) (lf 115457138711704186634747966) (lf 9371648630159615164432)) (node (node (lf 100617059377319) (lf 882795691481792526) (lf 100617059377319) (lf 100617059377319)) (lf 1744981) (lf 3162407) (lf 6862972508620426952734)) (node (node (lf 32439284441139) (lf 135250937036836) (lf 32439284441139) (lf 32439284441139)) (lf 14832803997) (lf 3178857) (lf 9372080996614564446262))) (node (node (node (lf 109962438246537) (lf 11141390374) (lf 109962438246537) (lf 109962438246537)) (lf 4094074909) (lf 69827109511255) (lf 1144008871808360492)) (node (node (lf 1270064574955225115) (lf 97865662087176) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1630279) (lf 3162371) (lf 9297870665461944008728)) (node (node (lf 128104447402149) (lf 107759522054158) (lf 128104447402149) (lf 128104447402149)) (lf 65426781003799) (lf 3424565) (lf 900806792933081118)) (node (node (lf 12416622771) (lf 107764085456946) (lf 12416622771) (lf 12416622771)) (lf 106390194915959185433296928) (lf 3277175) (lf 1144030862041055308))) (node (node (node (lf 26939175854089) (lf 901153) (lf 26939175854089) (lf 26939175854089)) (lf 4228341791) (lf 66528440393833) (lf 1144014369366392867)) (node (node (lf 122056529404054) (lf 107756703039500) (lf 122056529404054) (lf 122056529404054)) (lf 128106595147973) (lf 3547567) (lf 8855148809891132719132)) (node (node (lf 103365905588388) (lf 134150485868566) (lf 103365905588388) (lf 103365905588388)) (lf 9076798002144061571222) (lf 3162439) (lf 9371765739143089799212)) (node (node (lf 65424633159703) (lf 115462009143366) (lf 65424633159703) (lf 65424633159703)) (lf 1908841) (lf 3539325) (lf 9372081032898448162936))) (node (node (node (lf 14228357272) (lf 141301337915474) (lf 14228357272) (lf 14228357272)) (lf 17114325151) (lf 1702428837122097210) (lf 1135024762163740707)) (node (node (lf 1351717) (lf 884748) (lf 1351717) (lf 1351717)) (lf 7583965261) (lf 3424537) (lf 9371783744745506291740)) (node (node (lf 7583703087) (lf 882803388063301658) (lf 7583703087) (lf 7583703087)) (lf 16711885013) (lf 3391829) (lf 9372080992216517935150)) (node (node (lf 9076653869361651925142) (lf 135255500439656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 68727060930637) (lf 1143993478645571600) (lf 1318924)))) (node (node (node (node (lf 40134926016521) (lf 1157560354231730198) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622825) (lf 135248118464622) (lf 16711622825) (lf 16711622825)) (lf 68727597867061) (lf 92364077555752)) (node (node (lf 31337759301641) (lf 738665108095483912) (lf 31337759301641) (lf 31337759301641)) (lf 9445588753034933305504) (lf 140754603131102) (lf 837748701568385040)) (node (node (lf 12215238823) (lf 90168141053966) (lf 12215238823) (lf 12215238823)) (lf 14564368595) (lf 3309863) (lf 6863008537417445982238)) (node (node (lf 102266796671155) (lf 1044925280886259748) (lf 102266796671155) (lf 102266796671155)) (lf 8523604059) (lf 3244399) (lf 954865381624414266))) (node (node (node (lf 42334217707533) (lf 1157560355305472038) (lf 42334217707533) (lf 42334217707533)) (lf 12685107381) (lf 1684412239320891446) (lf 95662746656814)) (node (node (lf 14832607389) (lf 127552476479496) (lf 14832607389) (lf 14832607389)) (lf 14362935495) (lf 3227907) (lf 9150539907251877609496)) (node (node (lf 128104447402121) (lf 115456103563278) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415303) (lf 3350935) (lf 1080950779504443422)) (node (node (lf 16443154611) (lf 11946262578) (lf 16443154611) (lf 16443154611)) (lf 2105567) (lf 3449251) (lf 1144050653250650188))) (node (node (node (lf 82209907429036952849072136) (lf 16509747233) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8523341879) (lf 113643749955258445145505848) (lf 1080966172666970147)) (node (node (lf 1318945) (lf 11006148620) (lf 1318945) (lf 1318945)) (lf 128107132035269) (lf 3326217) (lf 6862945485923151052828)) (node (node (lf 12617883812) (lf 9076680872263355498518) (lf 12617883812) (lf 12617883812)) (lf 5973401685) (lf 3293511) (lf 1080958476085837868)) (node (node (lf 135802102669479) (lf 134153707094086) (lf 135802102669479) (lf 135802102669479)) (lf 66527500509225) (lf 3506559) (lf 141296371073032))) (node (node (node (lf 1237015) (lf 1157560359734657128) (lf 1237015) (lf 1237015)) (lf 96718788214909369626001440) (lf 68727329366077) (lf 1135039055815114819)) (node (node (lf 10773096719422698307588) (lf 999436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7583965201) (lf 3244315) (lf 954848888949997596)) (node (node (lf 7583703057) (lf 107759522054170) (lf 7583703057) (lf 7583703057)) (lf 67626072694811) (lf 3408225) (lf 9372026952319524274228)) (node (node (lf 3825655861) (lf 16375513198) (lf 3825655861) (lf 3825655861)) (lf 69826572574799) (lf 1080947480969371672) (lf 17247862796))))) (node (node (node (node (node (lf 141841429446660) (lf 141300398063630) (lf 141841429446660) (lf 141841429446660)) (node (lf 3825541145) (lf 882803390882021426) (lf 3825541145) (lf 3825541145)) (lf 1648386740299874350) (lf 774706001822973982)) (node (node (lf 1252047979033067543) (lf 10805526638) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 2105535) (lf 140754468700348) (lf 1144050653250650179)) (node (node (lf 11544101029) (lf 1108000964973576204) (lf 11544101029) (lf 11544101029)) (lf 50033618231379) (lf 3490077) (lf 9372026939125384740892)) (node (node (lf 11879686313) (lf 107763145932836) (lf 11879686313) (lf 11879686313)) (lf 6241869853) (lf 3539297) (lf 9371783759039157452854))) (node (node (node (lf 9740205152083657170948) (lf 141303619682330) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 104466222637234) (lf 139104933028021) (lf 94563100811308)) (node (node (lf 12416393367) (lf 738665108095582216) (lf 12416393367) (lf 12416393367)) (lf 11953832472922519257092) (lf 1056893) (lf 6862891440528599253016)) (node (node (lf 57727112224777) (lf 13288128526) (lf 57727112224777) (lf 57727112224777)) (lf 14832804037) (lf 3506477) (lf 7822257243650597011486)) (node (node (lf 33538661834789) (lf 115459861659686) (lf 33538661834789) (lf 33538661834789)) (lf 17114587351) (lf 3506545) (lf 1144016568389943354))) (node (node (node (lf 43433863553039) (lf 13288128545) (lf 43433863553039) (lf 43433863553039)) (lf 12685058205) (lf 140204310192311) (lf 1135002771931029550)) (node (node (lf 52228882915351) (lf 8560235080896750436360) (lf 52228882915351) (lf 52228882915351)) (lf 57729259987013) (lf 3318163) (lf 6346391615862070296604)) (node (node (lf 8560081976655523119240) (lf 97866601611286) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 135804116164807) (lf 3506497) (lf 9372080983420424912926)) (node (node (lf 16443154597) (lf 108864805060676) (lf 16443154597) (lf 16443154597)) (lf 1777873) (lf 3219847) (lf 9372081013107238862932))) (node (node (node (lf 936845490254913672) (lf 1157552659529269298) (lf 936845490254913672) (lf 936845490254913672)) (lf 12819325087) (lf 9445854497302812229816) (lf 131948912148547)) (node (node (lf 1319071) (lf 801731996492808204) (lf 1319071) (lf 1319071)) (lf 8560262138234951729288) (lf 3440913) (lf 6863008536317934354460)) (node (node (lf 104465417232550) (lf 11945787418) (lf 104465417232550) (lf 104465417232550)) (lf 8120901705) (lf 3490125) (lf 9371765740242601426990)) (node (node (lf 135801968418967) (lf 14093762642) (lf 135801968418967) (lf 135801968418967)) (lf 132506789159081) (lf 783705504496336912) (lf 88519813840904)))) (node (node (node (node (lf 2483134469) (lf 141303619682318) (lf 2483134469) (lf 2483134469)) (node (lf 12416639145) (lf 9076843034835289964626) (lf 12416639145) (lf 12416639145)) (lf 111225898279995991730552880) (lf 86866519416862)) (node (node (lf 118209782161559) (lf 738665108095467528) (lf 118209782161559) (lf 118209782161559)) (lf 2105533) (lf 69827243728959) (lf 5829873768000938803216)) (node (node (lf 1324083581899038754) (lf 90162369609742) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14363033811) (lf 3260709) (lf 6862963501421172195358)) (node (node (lf 16174686377) (lf 11006738468) (lf 16174686377) (lf 16174686377)) (lf 6241755165) (lf 3260771) (lf 9371909859828724056118))) (node (node (node (lf 110512261243017) (lf 1157552658589745188) (lf 110512261243017) (lf 110512261243017)) (lf 4094124077) (lf 138555110105268) (lf 1116987273641295907)) (node (node (lf 50031738724379) (lf 7748371176069194350600) (lf 50031738724379) (lf 50031738724379)) (lf 1638597) (lf 2105597) (lf 6862900447727854010392)) (node (node (lf 97318121824421) (lf 16375513102) (lf 97318121824421) (lf 97318121824421)) (lf 1761367) (lf 3309875) (lf 9150422816960100646942)) (node (node (lf 11363716797751741530148) (lf 11141070886) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 761945) (lf 3162487) (lf 9372026963314640552008))) (node (node (node (lf 9346855575561) (lf 15570108449) (lf 9346855575561) (lf 9346855575561)) (lf 16980091037) (lf 1144050661371592886) (lf 837769590745808950)) (node (node (lf 52228882882575) (lf 945830696726446088) (lf 52228882882575) (lf 52228882882575)) (lf 99135754527527676485877768) (lf 3449251) (lf 7822131141761518780444)) (node (node (lf 1417261) (lf 127553416003606) (lf 1417261) (lf 1417261)) (lf 122609976533143) (lf 3195205) (lf 1144006672785178664)) (node (node (lf 30239992635415) (lf 13154238532) (lf 30239992635415) (lf 30239992635415)) (lf 1712289) (lf 3416479) (lf 1144046255204073562))) (node (node (node (lf 14295670937) (lf 141300398391364) (lf 14295670937) (lf 14295670937)) (lf 17114325175) (lf 69827377979451) (lf 139646433083459)) (node (node (lf 303139) (lf 13288128524) (lf 303139) (lf 303139)) (lf 61028197523471) (lf 3293463) (lf 8855274910680699322396)) (node (node (lf 104465417232550) (lf 901146) (lf 104465417232550) (lf 104465417232550)) (lf 14564384969) (lf 3277139) (lf 9371783754641110941742)) (node (node (lf 135801968320663) (lf 15570141288) (lf 135801968320663) (lf 135801968320663)) (lf 131957033337000) (lf 1116971880478695440) (lf 141298250317836)))) (node (node (node (node (lf 13745036271621) (lf 1157552657650221078) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416622745) (lf 115456909082706) (lf 12416622745) (lf 12416622745)) (lf 1153054011328954544) (lf 1144001175226703902)) (node (node (lf 963870386419859607) (lf 945830694041518088) (lf 963870386419859607) (lf 963870386419859607)) (lf 1450145) (lf 115457138711704186634616894) (lf 6862900443329807499280)) (node (node (lf 100067236446375) (lf 945846087204503566) (lf 100067236446375) (lf 100067236446375)) (lf 64327135158341) (lf 3211559) (lf 783713202621235230)) (node (node (lf 1378131176279400482) (lf 11006853156) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 16980353181) (lf 3211625) (lf 900822186095870010))) (node (node (node (lf 109962438312073) (lf 17248337958) (lf 109962438312073) (lf 109962438312073)) (lf 8389107765) (lf 69827109511223) (lf 837765192699297838)) (node (node (lf 1270064576834289691) (lf 107761266884616) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1468216364308684866) (lf 3187075) (lf 6715371531134182948888)) (node (node (lf 97318121824393) (lf 107760327360526) (lf 97318121824393) (lf 97318121824393)) (lf 65426780905495) (lf 3506485) (lf 86867459014686)) (node (node (lf 12685058227) (lf 108863597101106) (lf 12685058227) (lf 12685058227)) (lf 1827037) (lf 3309943) (lf 131948912263244))) (node (node (node (lf 44531361898505) (lf 2105454) (lf 44531361898505) (lf 44531361898505)) (lf 8523341883) (lf 66528440393817) (lf 1144014369366499382)) (node (node (lf 999903581619609750) (lf 10066509836) (lf 999903581619609750) (lf 999903581619609750)) (lf 110514274869385) (lf 3178761) (lf 9150296715071022415900)) (node (node (lf 103365905588388) (lf 135249997512726) (lf 103365905588388) (lf 103365905588388)) (lf 9076770979996205891734) (lf 3211591) (lf 837764094731173932)) (node (node (lf 93694038668630720082395158) (lf 127556637229126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 66528037642313) (lf 3359103) (lf 141302814277665))) (node (node (node (lf 116560313417880) (lf 141302814310504) (lf 116560313417880) (lf 116560313417880)) (lf 516153) (lf 1702429936633724986) (lf 1144031961552699427)) (node (node (lf 29139809902597) (lf 901132) (lf 29139809902597) (lf 29139809902597)) (lf 5436448785) (lf 3473689) (lf 900805693421453340)) (node (node (lf 3288702993) (lf 97863917256730) (lf 3288702993) (lf 3288702993)) (lf 14564368537) (lf 3490139) (lf 9371765743541136310324)) (node (node (lf 9076626847213796245654) (lf 15570255976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 68727060930605) (lf 783709902542848024) (lf 141299189956620)))) (node (node (node (node (lf 40134926082057) (lf 270362) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 66528305913909) (lf 1080956277062172707)) (node (node (lf 10330573028833030774806) (lf 945830694041534472) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 565315) (lf 1153061708849987774) (lf 1143993478645645328)) (node (node (lf 1384489) (lf 11140382734) (lf 1384489) (lf 1384489)) (lf 121510330785989) (lf 3326247) (lf 819741999640264734)) (node (node (lf 12215287987) (lf 1107975676206366756) (lf 12215287987) (lf 12215287987)) (lf 6376087583) (lf 3285391) (lf 963872580879171642))) (node (node (node (lf 42334217805837) (lf 11945787425) (lf 42334217805837) (lf 42334217805837)) (lf 12685107373) (lf 1684415537855774774) (lf 95663551963182)) (node (node (lf 120958896832669) (lf 9127690248) (lf 120958896832669) (lf 120958896832669)) (lf 1638599) (lf 3252619) (lf 9150548914451132366872)) (node (node (lf 97318121808009) (lf 1108000964973576206) (lf 97318121808009) (lf 97318121808009)) (lf 119311441649815) (lf 3375425) (lf 1116979577060278302)) (node (node (lf 12416622757) (lf 11946278962) (lf 12416622757) (lf 12416622757)) (lf 1826977) (lf 3473785) (lf 1144052852273938508))) (node (node (node (lf 82209907429036952849055752) (lf 17248993398) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243487) (lf 113643749955257345633878072) (lf 1080966172667043898)) (node (node (lf 270367) (lf 882795691481792524) (lf 270367) (lf 270367)) (lf 128107668906181) (lf 3178765) (lf 756690505345335324)) (node (node (lf 103365905588388) (lf 882787998524538902) (lf 103365905588388) (lf 103365905588388)) (lf 8120901719) (lf 3342663) (lf 1135001672419590188)) (node (node (lf 105015642841255) (lf 135253218738246) (lf 105015642841255) (lf 105015642841255)) (lf 1621357445551554600) (lf 3539327) (lf 9127075848))) (node (node (node (lf 30238650343447) (lf 127554154348648) (lf 30238650343447) (lf 30238650343447)) (lf 1564861) (lf 114852675792889672658288700) (lf 1144046255204073507)) (node (node (lf 10773132748219717271556) (lf 891820483057057804) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 16174948553) (lf 3277083) (lf 1080949679992815644)) (node (node (lf 11879702701) (lf 1098986069003108378) (lf 11879702701) (lf 11879702701)) (lf 12765696389844770185242) (lf 3440993) (lf 9372080995515052818484)) (node (node (lf 3825655833) (lf 16509747310) (lf 3825655833) (lf 3825655833)) (lf 69826572574767) (lf 1116976278524944408) (lf 141303619682316))))) (node (node (node (node (node (lf 872488965) (lf 141301337702414) (lf 872488965) (lf 872488965)) (node (lf 8120639529) (lf 9076680887656518287410) (lf 8120639529) (lf 8120639529)) (lf 1974385) (lf 783713201077731358)) (node (node (lf 1252047979033116695) (lf 135250735743094) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1548473) (lf 1153060609204125884) (lf 1144052852273938467)) (node (node (lf 12080971941) (lf 115456908869644) (lf 12080971941) (lf 12080971941)) (lf 1522263958689046594) (lf 3408159) (lf 9372080982320913285148)) (node (node (lf 11879686289) (lf 108862657576996) (lf 11879686289) (lf 11879686289)) (lf 8389369941) (lf 3162467) (lf 9371846809433940754486))) (node (node (node (lf 92919001391241) (lf 11006148641) (lf 92919001391241) (lf 92919001391241)) (lf 12752224443) (lf 136905641074869) (lf 94563235029036)) (node (node (lf 7969822190145161576584) (lf 9127018504) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11953868501719538221060) (lf 1056889) (lf 702645110793535512)) (node (node (lf 89462576903014139050622984) (lf 14093533198) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16443482325) (lf 3457327) (lf 7896044219945569435678)) (node (node (lf 64324987412517) (lf 127554489745446) (lf 64324987412517) (lf 64324987412517)) (lf 14967038111) (lf 3539313) (lf 9298239979323086733370))) (node (node (node (lf 1216014782356914191) (lf 17248600134) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 16980091061) (lf 139654621749462) (lf 1144009971319988270)) (node (node (lf 34636696870927) (lf 945830695786921992) (lf 34636696870927) (lf 34636696870927)) (lf 40136939708425) (lf 3326211) (lf 6641539521041959993372)) (node (node (lf 8560118005452542083208) (lf 107762206408726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211661586583) (lf 3522881) (lf 9371765736944066543656)) (node (node (lf 9002857885867424759972) (lf 115461874925636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2105561) (lf 3244411) (lf 9372026971011221946454))) (node (node (node (lf 936845490254913672) (lf 141299190431794) (lf 936845490254913672) (lf 936845490254913672)) (lf 17114325179) (lf 9445854497302006923448) (lf 136347495530563)) (node (node (lf 1319069) (lf 945847186716147724) (lf 1319069) (lf 1319069)) (lf 8560262142083443753096) (lf 3490065) (lf 819740900128636956)) (node (node (lf 104465417232550) (lf 13153894426) (lf 104465417232550) (lf 104465417232550)) (lf 5973286937) (lf 3162451) (lf 7896044228741662457902)) (node (node (lf 105015642742935) (lf 134154512400466) (lf 105015642742935) (lf 105015642742935)) (lf 136904835670185) (lf 79169938022416) (lf 141297310679052)))) (node (node (node (node (lf 4630618117) (lf 141303753916430) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 1044950570459005010) (lf 12416639129) (lf 12416639129)) (lf 111225898279994892218925104) (lf 86866653634590)) (node (node (lf 118209782210711) (lf 9126903816) (lf 118209782210711) (lf 118209782210711)) (lf 1515697) (lf 69826975227999) (lf 6862891436130552741904)) (node (node (lf 1324087979945549858) (lf 213006) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1736915) (lf 3309861) (lf 774706003366477854)) (node (node (lf 16174686353) (lf 11006754852) (lf 16174686353) (lf 16174686353)) (lf 8389369885) (lf 3309923) (lf 9372026953419035902006))) (node (node (node (lf 92369178460297) (lf 141298250907684) (lf 92369178460297) (lf 92369178460297)) (lf 4094124061) (lf 136355885252788) (lf 1116987273641484332)) (node (node (lf 50031738740763) (lf 91268592222216) (lf 50031738740763) (lf 50031738740763)) (lf 14228717765) (lf 2105593) (lf 711652310048292888)) (node (node (lf 101716168335525) (lf 16509747214) (lf 101716168335525) (lf 101716168335525)) (lf 65426781003847) (lf 3326259) (lf 9297996769550045495326)) (node (node (lf 11363716799950966136868) (lf 7231925408891845099558) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1056857) (lf 3211639) (lf 9372062992111659581512))) (node (node (node (lf 26939175854093) (lf 884769) (lf 26939175854093) (lf 26939175854093)) (lf 4228341815) (lf 139654554370230) (lf 963870381587218467)) (node (node (lf 86441664369572614550765582) (lf 90162369511436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 114912455614661) (lf 3482023) (lf 7895918118056491204636)) (node (node (lf 59926403915789) (lf 10067214358) (lf 59926403915789) (lf 59926403915789)) (lf 135804116066455) (lf 3293509) (lf 9372026945722454507560)) (node (node (lf 65424633258023) (lf 135253084520516) (lf 65424633258023) (lf 65424633258023)) (lf 9445732885817342951584) (lf 3473789) (lf 9372063014101892137072))) (node (node (node (lf 14295670941) (lf 1157552660871446598) (lf 14295670941) (lf 14295670941)) (lf 12819226783) (lf 68727731871803) (lf 963886874261880867)) (node (node (lf 319523) (lf 14093533196) (lf 319523) (lf 319523)) (lf 5436465225) (lf 3326231) (lf 9150422815860589019164)) (node (node (lf 12752117926) (lf 16375513114) (lf 12752117926) (lf 12752117926)) (lf 16711885015) (lf 3293523) (lf 1135002771931119662)) (node (node (lf 7010591510958326464662) (lf 15570157672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136355079848104) (lf 1134986279256612880) (lf 141298384551948)))) (node (node (node (node (lf 22541666230281) (lf 141297311383574) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 1108000964973805650) (lf 16711622837) (lf 16711622837)) (lf 2007157) (lf 774711499381112872)) (node (node (lf 117659959279767) (lf 1107960283042775048) (lf 117659959279767) (lf 117659959279767)) (lf 2105521) (lf 115457138711704186097745982) (lf 711647912001781776)) (node (node (lf 11678318759) (lf 90167201529870) (lf 11678318759) (lf 11678318759)) (lf 12544308438262711230532) (lf 3227943) (lf 6862999530218191224862)) (node (node (lf 1378133375436873762) (lf 882795694300626980) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 6376087639) (lf 3309929) (lf 102260621803578))) (node (node (node (lf 24740957921293) (lf 1157552658723962918) (lf 24740957921293) (lf 24740957921293)) (lf 8389107757) (lf 66528440148023) (lf 900815587818102830)) (node (node (lf 10478164998020239958042) (lf 108860778528776) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1468220762355195970) (lf 3195139) (lf 9371765728147973521432)) (node (node (lf 128104984289447) (lf 1044950569250865166) (lf 128104984289447) (lf 128104984289447)) (lf 119311441748167) (lf 3359031) (lf 954849988461625374)) (node (node (lf 12148170917) (lf 115460666966066) (lf 12148170917) (lf 12148170917)) (lf 1827033) (lf 3408249) (lf 138546787336268))) (node (node (node (lf 44531361882121) (lf 16375513121) (lf 44531361882121) (lf 44531361882121)) (lf 4228309039) (lf 66528440295481) (lf 102259816423482)) (node (node (lf 122058542678175) (lf 882787994900283404) (lf 122058542678175) (lf 122058542678175)) (lf 114912455614601) (lf 3211529) (lf 9297870667660967264284)) (node (node (lf 11812577444) (lf 10067329046) (lf 11812577444) (lf 11812577444)) (lf 9076798002144061472918) (lf 3227975) (lf 94564040409132)) (node (node (lf 101717107957927) (lf 13288439878) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642281) (lf 3383707) (lf 17247862817))) (node (node (node (lf 14228553880) (lf 141302814326888) (lf 14228553880) (lf 14228553880)) (lf 516145) (lf 68727732084845) (lf 131948912263235)) (node (node (lf 88253503491431971867082756) (lf 16375513100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7583965257) (lf 3490073) (lf 85767947386908)) (node (node (lf 3288670225) (lf 97864722563098) (lf 3288670225) (lf 3288670225)) (lf 16711885001) (lf 3318163) (lf 837768492777685044)) (node (node (lf 9076653869361651826838) (lf 901228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129722466349) (lf 819738698689306648) (lf 141300398063628)))) (node (node (node (node (lf 9740061028098951421956) (lf 1318938) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 67623924949019) (lf 1675407239156768820) (lf 1144006672784883747)) (node (node (lf 84628054252200188107210760) (lf 6051207670890045292552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 581699) (lf 140754602934462) (lf 9372026932528314974224)) (node (node (lf 22542605918217) (lf 945847186716147726) (lf 22542605918217) (lf 22542605918217)) (lf 14832804051) (lf 3424553) (lf 7379535385880762466334)) (node (node (lf 12483723443) (lf 97867675353126) (lf 12483723443) (lf 12483723443)) (lf 8523604055) (lf 3441009) (lf 1080966172667232314))) (node (node (node (lf 9887797112474236461060) (lf 11946696754) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12685107357) (lf 140204444672215) (lf 1080959575597277230)) (node (node (lf 1302559) (lf 134149546344456) (lf 1302559) (lf 1302559)) (lf 14362935495) (lf 3260675) (lf 1116976278525394968)) (node (node (lf 128104447385737) (lf 115456908869646) (lf 128104447385737) (lf 128104447385737)) (lf 135804250415255) (lf 3408193) (lf 1134993975838195742)) (node (node (lf 134702591025317) (lf 134152364916786) (lf 134702591025317) (lf 134702591025317)) (lf 1810641) (lf 3506553) (lf 1135039055815114830))) (node (node (node (lf 96767761850504) (lf 999457) (lf 96767761850504) (lf 96767761850504)) (lf 8523341855) (lf 136905775554793) (lf 1116994970222805027)) (node (node (lf 270365) (lf 945846087204503564) (lf 270365) (lf 270365)) (lf 128106595131529) (lf 3162383) (lf 774704903854850076)) (node (node (lf 1433647) (lf 11006148634) (lf 1433647) (lf 1433647)) (lf 5973401625) (lf 3424585) (lf 9372026947921477763116)) (node (node (lf 105015642841239) (lf 13288554566) (lf 105015642841239) (lf 105015642841239)) (lf 1621361843598065704) (lf 711647910458277904) (lf 17248092168))) (node (node (node (lf 1252030385236410391) (lf 141303619682412) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1564857) (lf 114852675792889672121417788) (lf 1144046255204073539)) (node (node (lf 10773132750418740527108) (lf 1044950569250865164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14027399313) (lf 3293467) (lf 1116978477548650524)) (node (node (lf 11879702697) (lf 107760327360538) (lf 11879702697) (lf 11879702697)) (lf 6241869909) (lf 3473761) (lf 7896044233139708969014)) (node (node (lf 8120639543) (lf 999534) (lf 8120639543) (lf 8120639543)) (lf 62129856700463) (lf 1116976278525206552) (lf 141297310679054))))) (node (node (node (node (node (lf 2483101701) (lf 141302814277646) (lf 2483101701) (lf 2483101701)) (node (lf 8120639513) (lf 882803391687327794) (lf 8120639513) (lf 8120639513)) (lf 62129856946281) (lf 819741997224189982)) (node (node (lf 100615985504407) (lf 675614712372756488) (lf 100615985504407) (lf 100615985504407)) (lf 1548465) (lf 2089087) (lf 1144052852273938499)) (node (node (lf 12081004709) (lf 738672804676943886) (lf 12081004709) (lf 12081004709)) (lf 1522266157712302146) (lf 3178789) (lf 6862945487022662680606)) (node (node (lf 16174686381) (lf 115459727441956) (lf 16174686381) (lf 16174686381)) (lf 6241820701) (lf 3195235) (lf 1144014369366573110))) (node (node (node (lf 110511187435657) (lf 11007172644) (lf 110511187435657) (lf 110511187435657)) (lf 12617998514) (lf 139104664330421) (lf 1080958476085461027)) (node (node (lf 32437673631771) (lf 90169080578056) (lf 32437673631771) (lf 32437673631771)) (lf 11953868503918561476612) (lf 1056881) (lf 9150287705672744402968)) (node (node (lf 89464347826477860678582280) (lf 15570108430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 16443416773) (lf 3195187) (lf 837756398149779486)) (node (node (lf 64325524299813) (lf 11140972582) (lf 64325524299813) (lf 64325524299813)) (lf 17114587295) (lf 3178869) (lf 9372026955618059157562))) (node (node (node (lf 1216014783430656015) (lf 14093533217) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12684992669) (lf 139654621749430) (lf 963869282075574307)) (node (node (lf 52231030431771) (lf 945830695921139720) (lf 52231030431771) (lf 52231030431771)) (lf 57729259986953) (lf 3350935) (lf 6862900449926877265948)) (node (node (lf 8560118009301034123400) (lf 108861718052886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 135804116164759) (lf 3547567) (lf 837761895707918376)) (node (node (lf 1499191) (lf 127556503011396) (lf 1499191) (lf 1499191)) (lf 1777825) (lf 3277179) (lf 9372081014206750490710))) (node (node (node (lf 12147990681) (lf 1157560356110778418) (lf 12147990681) (lf 12147990681)) (lf 12819292335) (lf 9445854496202495295672) (lf 138546787221571)) (node (node (lf 1319065) (lf 11945787404) (lf 1319065) (lf 1319065)) (lf 59928551661581) (lf 3211543) (lf 7379535384781250838556)) (node (node (lf 11812593830) (lf 14093533210) (lf 11812593830) (lf 11812593830)) (lf 8120901657) (lf 3195219) (lf 837765194242801710)) (node (node (lf 135802505322663) (lf 135254024044626) (lf 135802505322663) (lf 135802505322663)) (lf 136355549880520) (lf 1080943082922598416) (lf 17247191052)))) (node (node (node (node (lf 4630814725) (lf 10066599958) (lf 4630814725) (lf 4630814725)) (node (lf 16711622839) (lf 115456103776338) (lf 16711622839) (lf 16711622839)) (lf 140753663492304) (lf 1116979577059827742)) (node (node (lf 100066162573463) (lf 801715503818178568) (lf 100066162573463) (lf 100066162573463)) (lf 1515681) (lf 69826975227967) (lf 702640712747024400)) (node (node (lf 1324087980348203042) (lf 11006148622) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1753299) (lf 3326245) (lf 6715398556030482104350)) (node (node (lf 1466419) (lf 134151425392676) (lf 1466419) (lf 1466419)) (lf 16980353237) (lf 3342691) (lf 9372062982216054931510))) (node (node (node (lf 109961364504713) (lf 11140382753) (lf 109961364504713) (lf 109961364504713)) (lf 8389107771) (lf 2023543) (lf 1135001672419401772)) (node (node (lf 1270046982769180699) (lf 7748380183268449107976) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1736901) (lf 2105585) (lf 9150296712871999160344)) (node (node (lf 92919941079177) (lf 999438) (lf 92919941079177) (lf 92919941079177)) (lf 47834326425623) (lf 3375413) (lf 9371783745845017919518)) (node (node (lf 101716973740197) (lf 9076680881059448520742) (lf 101716973740197) (lf 101716973740197)) (lf 729121) (lf 3252619) (lf 9372081006510169096264))) (node (node (node (lf 44531361898509) (lf 2105452) (lf 44531361898509) (lf 44531361898509)) (lf 4228341807) (lf 2039929) (lf 1116992771199516707)) (node (node (lf 104464343359638) (lf 114700) (lf 104464343359638) (lf 104464343359638)) (lf 119310502125765) (lf 3514795) (lf 711654509071548444)) (node (node (lf 90673421238059478307602444) (lf 10067230742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9076798002144061571270) (lf 3342661) (lf 9372080988917983051816)) (node (node (lf 65424633258007) (lf 13154336836) (lf 65424633258007) (lf 65424633258007)) (lf 23757078562) (lf 3506557) (lf 9372081028500401651824))) (node (node (node (lf 12080873624) (lf 141300532609094) (lf 12080873624) (lf 12080873624)) (lf 17114325167) (lf 69827243499579) (lf 1117010363385823267)) (node (node (lf 417827) (lf 15570108428) (lf 417827) (lf 417827)) (lf 5436465169) (lf 3408153) (lf 9297996768450533867548)) (node (node (lf 1450033) (lf 16509747226) (lf 1450033) (lf 1450033)) (lf 14564384921) (lf 3342675) (lf 9298239972726016966702)) (node (node (lf 9076653869361651925158) (lf 134155988795496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1117024664621220008) (lf 1143993478645309456) (lf 270348)))) (node (node (node (node (lf 40133852274697) (lf 1157559254720086038) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 115456909099090) (lf 12416524441) (lf 12416524441)) (lf 68727597867093) (lf 783718698635870248)) (node (node (lf 1253401) (lf 74774978068488) (lf 1253401) (lf 1253401)) (lf 2105505) (lf 115457138711701987074490430) (lf 9371765723749927010320)) (node (node (lf 12215189671) (lf 1107975676205760526) (lf 12215189671) (lf 12215189671)) (lf 119311307530437) (lf 3260711) (lf 810734800385507358)) (node (node (lf 102816619602099) (lf 945846089083928612) (lf 102816619602099) (lf 102816619602099)) (lf 6376087631) (lf 3211631) (lf 102260621819962))) (node (node (node (lf 42333143965709) (lf 141298385125414) (lf 42333143965709) (lf 42333143965709)) (lf 8389107741) (lf 69826975031351) (lf 95662612439086)) (node (node (lf 10478164998020239958028) (lf 115457848393736) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1468220762757849154) (lf 3219847) (lf 837753099614896152)) (node (node (lf 101716168335497) (lf 115455969345550) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748119) (lf 3506491) (lf 963857187716382750)) (node (node (lf 134702322573477) (lf 127555295051826) (lf 134702322573477) (lf 134702322573477)) (lf 1827025) (lf 3424633) (lf 1144046255204073548))) (node (node (node (lf 82209907429036952849072140) (lf 17248977012) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228309023) (lf 113643749955258445950812216) (lf 963872580610506787)) (node (node (lf 999903581619609750) (lf 213004) (lf 999903581619609750) (lf 999903581619609750)) (lf 128106595147913) (lf 3293449) (lf 9371657643955939688476)) (node (node (lf 12617908397) (lf 882787997719232534) (lf 12617908397) (lf 12617908397)) (lf 9076798001593970114710) (lf 3260743) (lf 1144008871808434220)) (node (node (lf 135802102669491) (lf 13288456262) (lf 135802102669491) (lf 135802102669491)) (lf 62129453998121) (lf 3408255) (lf 10805583994))) (node (node (node (lf 14228553884) (lf 1157559260223012968) (lf 14228553884) (lf 14228553884)) (lf 466993) (lf 68727329366109) (lf 1117024657037197347)) (node (node (lf 10773132750418941878306) (lf 16509747212) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5436416017) (lf 3522841) (lf 1144000075715411996)) (node (node (lf 7583703081) (lf 1044942872669356058) (lf 7583703081) (lf 7583703081)) (lf 16711884953) (lf 3375457) (lf 1144013269854945332)) (node (node (lf 9076653868811560468630) (lf 999532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68726792233005) (lf 1080947480969109528) (lf 141302814277644)))) (node (node (node (node (lf 9740205143287027277828) (lf 2105370) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11585104751533025091610) (lf 1675407238955171892) (lf 1144006672785104936)) (node (node (lf 10330573028833030774792) (lf 82472499068936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 680003) (lf 2105473) (lf 9372080975723843518480)) (node (node (lf 57727112241189) (lf 11945787406) (lf 57727112241189) (lf 57727112241189)) (lf 14295916741) (lf 3457321) (lf 837756397210255390)) (node (node (lf 12483739827) (lf 107763280150566) (lf 12483739827) (lf 12483739827)) (lf 6376054815) (lf 3457393) (lf 1116994970223067194))) (node (node (node (lf 25840603766799) (lf 17248436274) (lf 25840603766799) (lf 25840603766799)) (lf 16980091067) (lf 140204444672183) (lf 1116988373152940067)) (node (node (lf 17044242358287) (lf 135249057988616) (lf 17044242358287) (lf 17044242358287)) (lf 1753287) (lf 3285391) (lf 9372026936926361485336)) (node (node (lf 6789194545579406164104) (lf 90170020102166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976631495) (lf 3440961) (lf 1144001175227154462)) (node (node (lf 16443187381) (lf 135251876560946) (lf 16443187381) (lf 16443187381)) (lf 2105565) (lf 3539321) (lf 1144052852273938510))) (node (node (node (lf 114359947894920) (lf 2105466) (lf 114359947894920) (lf 114359947894920)) (lf 12819325111) (lf 9445854497302812360920) (lf 1135009369000796218)) (node (node (lf 270361) (lf 90167335747596) (lf 270361) (lf 270361)) (lf 8560262142083443769540) (lf 3211535) (lf 6862972507520915324956)) (node (node (lf 61026049777679) (lf 11140382746) (lf 61026049777679) (lf 61026049777679)) (lf 8120901717) (lf 3457353) (lf 9372080991117006307372)) (node (node (lf 100617327796375) (lf 127557442535506) (lf 100617327796375) (lf 100617327796375)) (lf 136905372803273) (lf 756683906732064784) (lf 1157552656710696968))) (node (node (node (lf 1252047977422454807) (lf 141303753916524) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1564849) (lf 140754468896988) (lf 1135043453861691427)) (node (node (lf 99517413531813) (lf 115455969345548) (lf 99517413531813) (lf 99517413531813)) (lf 16174948497) (lf 3391773) (lf 1134992876326567964)) (node (node (lf 11879702673) (lf 91270471270436) (lf 11879702673) (lf 11879702673)) (lf 6241869901) (lf 3490145) (lf 837769592289312822)) (node (node (lf 3825639449) (lf 135256305746036) (lf 3825639449) (lf 3825639449)) (lf 69826438094895) (lf 1143997876691820568) (lf 270350))))))
set_option maxRecDepth 524288 in
private def p15698 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e3a34bc56b0eae03d434b84ad095610aa34bc1c300d600cc08d81a10d2e1a44435882d053603ac0078a3081eb12b425580f508550f66329869081eb15ac1ec84af095a0fa41f382c10f6e03d443587a90d2312bc25584a90eee1e2c3e740f581de0a5408d856b095a12ac25483c9052e10ac214878d0342070c18880650f1220b43fc80f5007600e434847b78f7215ac43287b710c11ee625684ab14651ede17387f281eb0a6c00780f514fa0a923b9c86510fe0a4414187728f63019434e47a98386194a1ecc56b0f620f643db81c30f131ea41f887888f6f12ac25481050f520fc41fa86530ebd1ea625784ab09521f3c329877687b30f241e282e5095e12b425487a910e61f343d583d90e991ec614a8291095a12ac0a487ad838610aa3d4c3c9078a0b9425684a910e621ac3f082c90f5a0f543a4478f8f1e0fc43e684350f891e3e25684ab09521f4421a87c68f1b12b4255842b00da10a23c5c3f50ebd1e2625584a9095e1f3c1e48297052a0a2c032815b0d3e1d7c01c83f50ff11dde25784a90eed1e1e433881910711dde1f883f70eb91d5e19382ae8ea30b74155474b895e12b409c83e88def047441a46b5802a1f7a2b5c56b0ca612a425587bb095e1edc3ab83f3109d1a6e51683ce835b03740d6456b852a0a2c0ab856a8b6f0d9c04f456b8ad612a425787b709561eec3ab83f314b621f22b5c4a9095a1ee425787b70ad60f4c3d483d50e961bdc34d84ab0f76106420b87770f6203fc3ab85b70d691bde1e48297052a00a4032456b895a12a43dc84ab0f7612bc3db856b0eee1e1c3c480ff0ea21d5c37b83f310fa01b420b87b08f130a54145815702051e1e254856b03861dda3a8c4a90ad61ddc3a884ab0f7612bc3db83c9052e0a5407f813d0eae01942db869a8f0b12bc256813107d115ae25684a90f7212ac3dd81a1083215ac215887c8ee71dcc41b456b895212ac3dd84af0f6e0a54145856a8ee707bc0e6859c8ea30a2c14a84a9095e1edc25587bb10e615ae1f981570ead14a6294856b032610d418247458b0a0f3a35ac06d0ded1336266859e8d2f0a5414581568ca70a5414581528b6f0fcc01a87f88b3b12bc256859d07ce12a4257878d095a1e3c2ce878507a612ac3c885b710e5172e25784ad07cd167625487870b3a00441e48297052a01942e586968b3b12a4257878d09561e442ce85b70fc1167625484af0f1a12b43c7859d07aa1d1401486970f0e172e25484af0f1a12ac3c883f1052a0a2c3fc803902ae1d42265c05b09c6132c278809e8b3b12a4257878d09561e442ce85b787e21e1a2cec4a9095a1e3c257878d09561e4424f87e10f162a042ce84cb0b6e1dcc2e58789082e0d7c22d45cb895212b43c787e10ee621cc16b82dd095e1e343c58a810b3a132c28e886b10de0b0432983110b960d6c1b386b500561d14094800f056a0a943eaca370aa11dce10282070e8a00ac35a45cb8fc212a4257878d0f162a042ce84cb0b6e13c43ea84ad0f1e12ac3c8849f08b6116420c85cb0ee6027453f4a81895212bc3c6849f081a0bc43c3478b82ee05e43a280290d2d172e03c842f09520f141dc887305ae21bc1aa83330f1517262e585c894ff01ac35a4a7d8a1a13de2ba854c89a3134427b4a7b8a9217042d544d38b82134a087c513021d12de0e584b694f3098c06a4389871214fa2e9c283077203522bbc3b10926174c2bb41638222058a53bc0e5047a097c14c4a75864e01d2539c17b02ad104e25782fb0825238e0e781d111c529c625784128aff14f413c4571880e100229dc53b04f1158e07f81488a4713442c14389899616da09fc119027d0ba62e58570846b133c2bf83b0829f08d41c483f7029e0ba429185810ac514ee29d85d38baa174a273c5c309cd1fae1ba846489f316bc27c47e9843a26c2358c3e508cd14c635884190d5d14060c1824101fe1fac3f48298835b02dc0d685010b7214c2067c0e3019d20ce41f883d053120c64188833053106ee0dd812d825a0412537c06f00ee0dcc5354a6d836a01ba535c0e7014929a60718263019d299e02485550b5e1382532c343061d125e250849694c7128c1c68279016e14f4530c5cb09fd297e2d785c494bb0b4415c4a5b8386041a3dec5130215161e2c383ce89d3166c2744559895e12ac25487bf07f61ef228dc5750ab112e625c80028987000c260c4c30981131e263851a94ab0a7c52a44df8b86137a25bc0ed096e043a524c0ed039a29245224a598ab215d428c4a57853e0cb452ac2b70612154c2e18566854f0a9c529c549096612c62588002948b03b4522450f898e143a183c29f060d28be0018a2f01f9292e0768a4a8adb15d42b64a51879e162c527c59b0ad5144e1e785130b86161a526c56d0aea14aa525c15f021d28fe07681cd0a4f0f3c51f8194896f144c25b8527032929260878a230a4d291e0c98527096e144c086481983962062522c1cd0329290e2c583ce9483170428344db8b82136a51fc58b147b166c2944a3b8b5e12e251cc31f055d06de25684ab036e10aa51bc5c10a9128d625684a906861112519c1b9085528c607d8003145f141c2e084b0945b161c515c5c30aa512ee25d8a298b120f3a513c345061d1f261fa83f70f9128962d785889447170c2894a2181da20ca50fc0ed021d2876077819294370a5414881110281) (q (ReplayFast.packedGroup 6 0x1f4401d869f06b60f543a7802b0d82081c1b384cb02ef12ac25481770e0a00dc3dd43bf840a04a21adc025007e0b5c14a8283035a04bc0b48114835b21d440384ab09520a5414181ac807f004401282b1095612a425687d10076127c14a82830f5e0bd41e98363059615842c085a30b96201c01f869f006205e4097840b035b20d40af8416804b0a5414184a909560f2414b802500c61a7c0b4839e82a3012c3fb4025895612a425687d10076004401283d307aa1ebc3a780b5005600a4360869f040e0d9c17c84cb095212ac01d84ad0fa200941e987af07aa1d3c014869f02a204bc2594177852e0efc14580ba82a300ec25484ab095a1f4401283d30f5e0f543a780290d3e12ac254829505161eec01c81510ebd009625584a9095a1f4401281ad004a05dc25484ab007e1a7c070801106b6160427a84ad0fa20fbc3a7802b0b6e1b021f7c11b095e12b41f4435b895212ac01f869f004a05dc05a8011095a1f4429084b3021204e43a78205024d0bc625584a905e200ea0bbc025016a00ec25584a9093e201c43684cf02ee102c178c2f10f7505de00884ab0952167c2d081770d820284264417789e616ec3e9886d095612a425687d1093e0f141dc820706ce116404e842f066601e41ad40b5807612ac254817702f21d3c014869e804b12ac254802507de02d2267c4ab09520bac3df44b3852a0a0c25943ef812e0fba012c02507df00bc01fc3c9052a0a5c0304025895612a41dc8283052e035c3a184af095a13241f78139004a1a7c40084ab09520a54141803f082d132625584a907720a0c14b80d70e86201c40984bd817e2082259c16b073d105e0b58770873f12ac25487bf00761dc41fe84ab09521efc3b8804310110d7e2c084e480af05e417c805686b70d543e34277895a12a422242218d3e12cc3a741ad840a081c3a780cd80561b0205ac0a10d81021e19382ac809b01342b5406585a60aaa02ac5810a05013e02787010de202b436b404f809e1cbc05487a280a7207c42f821d107d01461698030809f02ac053873e80770a2c1df8297095212bc01d80bb0e05013634887f8807700ec03c84af09520ee414b828301a61d043e580a907361f9c02686bf095212b425787cd040e0d9c25587cf046e0e3406e849f07920a5c14a80b509fe13242778579013e0ec400880550f61013625484af05060ee401d8079052e034c3a080a9082e03d4411403b895212bc25587cf009a13242b584ff071a037414a828b099e00ec0ab875c809b12a425780dd095a1f34277804d0d7e0d9c103809a809b013420b86b4809b12a425783c9052e0a54026869d01420192026c4a9095a12bc3e681ad0f8a0d6c2bc850509561f3c1c680dd093e013413981fd0b3a021c0508741073e0ec40668053009e1f62026c5b5095212bc0268779095a1f340d687c506b6014429e84ab0f9e08dc06e849f05160a0c13c841708ae10d42ce80870e8209443d381970441014625784a904ee05d40b9874d0eba12a425684af0f9a127c20b80a100a2116a0d6c4a9095e01343bc85b50a7a12ac3e7823701ba12b43e6849f07920a5c14a808901161d042ce81fd04ae09e420b80a100d601943e0869d06be05d40b9845b0e9a1d74028c3d10979013629e850509de12ac25484af0f9e08dc06e84ad0f9a127c1e48297052a106410086530d7e06b41d4835b06c61f143d586b50112022c3a0859d04ae09e4030869d00a212bc25483c5052209d40ba804d0e9a03340158741011229aa028c4a9095e12b43e681ad06c61eac1ad87c5075213bc32986bf040214f428284ab0f9e08dc06e849f0fca022404587410b3a095c13c80cd02ea01443a6802b0fb106b625484ad095e1f3410084ab0f9e106424f85b508b613bc32986bf035a12ac25484af0f9e12b43e684190d2e1ad607a88168d2f12a425783c9052e0a5405080650d3a00dc2b541ad87a212a425684af0f9a080425587cf083208dc1c6829505221f940d680a101e21f640a481230e99194e10080dd06ce026a2eac4ad0952078422345d389e6147e2d0851e8b5b16e4278458b8a7e09e21c4c38904f1132e06f84ca8ac713c42dc84e2882f12ac25484af0f9e12b43e6841708321f0403587788a6b175429a45498b0213d2294c08b14d5133e11b80b6897f133c06f84f5013d12f614a82910ac512ce1ea86b483db13c42dc857a836f170c2d64193852e174c04740f581ea12ac256842881eb06dc0f6875701ea15ac0c9869107b2194a1ebc12f0209064e190831110d621c4432874b10e60a6c0c9887f01de12bc25684ab09520f64215882d0342003c1e785850b1612cc25f85070a9214a407d82a507ae1f320c9c0ef095a12ac2548445088e10ac19581c703420c14526819283df12f400141b78d2e07b419083110eae15ac1e283b9036e06e40cd81df0ca6071c0f083510d2221fc15e886b10e220b440a82c10536003c198843b14f60a920f6c7b90d2e07b41ec81ef095a12a422343d9895a12ac3d641ef8ad60f643b941ed895a12a4148828303da07bc1a684448d2f1d5c07a856b095e12b425584a907920f1434b82df0e961ee43bb844708560fa40e381a10386046c3298691106e21940768a468eef1ee43ab80f50e960c842b583c507720a44141834f03de167404887870eee1dca048c0a101211dde25784ad0952) (ReplayFast.packedGroup 6 0x6f4096437786ee01d226cc2c1056903e600380f889af0b0415d44d583be0462267c15d0229132600580f8898b161c0db8438898308ec0ab4485846a1762230c48508c111962b683048813102426684648033037c00c44bd81ba298a064c361019100fe251803e897712b4358445b894a116a22cc4a508b1124e2508492892b128424a449189421242152c29b05490a8e14d82a288af129422b40f981d603e215ac29d056903f607580fc81f703ac07d405b81c2016a04fc0df013d026e06f809a813b037c04e447b894611ea204c4a7081112d62c08572800714e400144b38a7214b224fc53909d912762ba84fc893715d427544998aea135a242c5a10a49120e2cd85a88903166c27d447f8b86164a23ec5c309a911ce2e085a688cf17042c843cf8b1a0f3a1d8c583076111962be83b088c715e41d842798a8609e2230c54104f1000e262800288bf12d40014305853e0c12184c29f061101660708058821b03b4086410b81da042a15bc29d056d015e255805688a712b43f540b781d202da033c0e900cd109e0718a7881af035c2ac405f81d2017a02ec0e900b9018e074806280c303a403040bb81ca02ea069c0e301a510462578410881f12bc207441b8956121220bc4ad08cd10362568464881712b423143ff895a11821f7c4ad08bd034607180d081ab038c06a43e7895212721e9c4a909350f262548498878b12ac24143b9895611fa1cfc2790a7e0e2e2dc851c86c709e41d885230a890d6e13c85470a8905b61e78a250b31059e0b3827f02d9043e14e80ed06b6043c15b435b853a03b434d422189120882087c0d7021d03de07781a501ed0bd6228843885e30a7415b82e38872155c2cd85b085c3166c2e3419581de0652159c29d05650b2e13b8554852f11d41e7847114be162213bc5af0b31088623984bb0b89081607785268403000c260851883db0f3c00184c10b1907760ef8094835b0a7415b80030aa6170c25a41a794a20c220c9c513021905de244840282d7170c2cb41518b1e0f3a07fc46f08da004207ac75308d61d6a06bc3ff07fa00ea066c0ed0f79032e3da87b307e61d52024c0bf0092000c51d84e081930374101809e816f061403040b583ba067c131808e814b0b841e182e28113129c205406785fa018202bc427071e1202026c4ab042a108c231403f846e11f2013c0e1006e0e2c05b402586420c3200cc20706ce0ec40f6809a8023200414b83b90506035425584a90e86006401283c9052a0a5c00882d700c600fc34f4011803212ac25484ad0fa200ec00883d5004e1d3a01fc0410f7d009e01382950522052425484ab00521a7c0a08283007e286c1cf403f82d20462008c019004e12ac2548297078a0a54148882b00221b0401f87df014a052402686f70e9d004625584a9095a1f441b38010809b009c02680f510ee12ac25484ad0fa20a5414885d503be21e408b845302920044066404d81ea21dc41584ab09520a4414581c510c606943bd403f895612a414b83b90506028406b8813097a1d0a008c04d00220bc401f404d804e12ac25484ad0fa200ec14b83c9052a0a440318149044100fe25584a9095a1f44103802710561f4c16080250d0a1a1c01d849f0fbe027c05a82d309ea21a42c0800f0a42168c20681ad079e04242c68585024e15d42e0854d0a0e0a8c1fa80f88033009415884ab095212b43e8803b0f5e0bd41e9836300320b2c2af85a109e6172c3e9803f0d82081c04f403f895212ac01f877b007612b43e887af07a600642e587d30fbe0bd41b1802505620b2c2ae85b90af6127c14b83b905060284035806701ae204c3e187050e86032c1c383b0807f006401d84ab095212b43e887af07a6172c3ef80270fa603d443b882b05ea0d8c01282b10596157c2d084f30ac216042a1849f052e0f241dc8295050608040d3809f0d82028406b88130e860324030827902f21a7a00cc4ab09521ebc01384ad095e0a5c1e4829505220044031869f00321d3c1f38148804f12ac25484ad0fa200ec14b83c9052a009c031869f007e01343d785cb07a60544403404d80ae025c102803f004a03d425584a9095a1f4434384af058202240b582d107d2046c026880b1006002401184d90a72153c15182a508360c4c3bd8805036a03fc1a282770d221dca026c4af02d612b401283e905a20b0402b8097095612a401f83c9052a0a5c01380630d3e03c4025811b01ea12ac25484ad0fa21a1c14882830fea1fec004802309b214e42a782a508360134280877a82d7022402b83c9052a009c1e2829105ca051c082806b055d02263c2802500ae081425484ab07920a5414b802700c61a7c07a84ad0fa21efc15f8089069a1d0c020880b100e11444064057895612a4102803f07920a5414b802700c61a7c36080150e9e015c1cf81110325015e25484ab07920a5414b802700c61a7c070820500f212b43e88367040e026c27885b909c613d42c085a3007e00543a7803b05f205e424f82910506051c1e8840b02ee015c0b5877102be1fb2102c03f095212ac1e48295052e009c031869f078a0ee41488283014a035c3608743002a1d3c3df839f00821ff403d81630f2100fe3ee802781e212ac25484ad0fa200ec008803f016a0d6c01480270e9e1b041ea8205077e037c1b385d3013d0d6e01f82f1016a004425584a9095a))) (q (q (ReplayFast.packedGroup 6 0x10fc21e86e5012601ec40845a587760a041f3449781d2038c34981790e51121607180e50e5602a4376405381c60394029435981c6039407386a301521aaa01dc3bb05020f9c01d40f5814e0e3439e40cb81c6039407386ad014e1a9201dc3c105120f1407480e301ca0f2c02780cb0d361a6401d835902e605e407a85430f390d6607286e907820a241e287a1071a08dc07187270742097407386b701d21a6425080d907960a4c1ac827906b6176c24b842f090a1e7453885a50f3e0f7c3c982f706ca0d8a2d2c0e50dd20f0414483c50f420e3407187270742039c35b80e90d32128406c8367046a0bbc3cb448581b20d6c2d280e70d6e03a434c83c7051e0be404e836307a20d9c206879e86b3038c39383a104ba039c35b80e90d3212841e3828f01b2080c0fd820703fe1d1c3bf879f0eea0f843ce82f90d3a103434b842f08821e6424b879b06b2121234ec3d107ca02243c985a306ca08d21f0c3cb05260f84538403b87820a241e280e301ca013c065869b07960a4c208879d07f600ec237c293050205a2065c0e301ca11bc23580ca8d37038c072846900a7014c39644f981be036c197807e816313e405844fd853a0b0c27e4697842a109420b4691817e01f2342c2d305790e9e1d383d284d3097c083826902090c5e18b82ac8cbf0e3c1574571945209dc2b8465385a20faa2fbc14d099100be07480e7005d179e52c82b28b5b026c2d6858a8bab08dc23d452d8a5a06522b1c31100e5154e10885e689bb06d4082449f86f20c221ecc2d705750566016803305fa02da0aac155050e05621b5c20902090d5e019802d06d60bf4087435385d60b0c159409d82f20be40444059840e0d9c04e856300b10d3e1ab83b506a5098e1b5834e81a7034c0cf8a6904c603541a0830e81a7034c187430786f20c1a122c33f057d090626e849f022a0f642a9824080af091402b449f87b2137424f80ef137604bc4588131136e046c00089b90a0a165424c8021123e012c47342e585760afc1b582e48483137408a811704ce0f6407782410baa04122f3c209022d175610488328b4f0cbc182459983ca04622c9c11704ce082400845618ac2163e10681168ac300b403385a68a8f09c41d380d488870c4403a41fd8bce110c30d41f983f207f432444dd81de03b44ce44db85860a8a25dc37506e20ab2257c59908f512b623e854b054912ae26d84dc895304bc120449f81de03b44ce83d9026226dc09788b105820b1c15d89b28483040c120810487b303ac0778980873f11441ec83dc85330a640414125873e0492222c1390229110e00a85f684d3082c11d40d384d202341d280d28477060c11d80fe886b03a4073812f0059109e075882701de20f407280e714d9103e1978a5487b3146c2ca43cd85f6103a1d7c3a501a10a6624f855a852b288c51582b5086a0432148c44103ed0a2e1b6840c85070eac1d683af08d6094c2b0426b868e0c2a114c2190975089e1d1826b08860f4a111c34d057d069e1d28426802300442a34153802229da087c011079903fe008829881af089c13d82288197137c39e405381521bba008c011109d00ee3b4876b08d21d9a008c85310be014c00884690075004606b8295050600440b280ca802300442c7885f00a603fc25784ad095612a41458283088e17540e382230ed21e9432f8111080e0fa410288628197035c2c9405382a6014c25684a9052a0a441458283088a111c2ea832b038e2884418810f108a28d40d3884880a7217c14a829105160a0c11180cb106603bc02984750956197c14b41538b1e00ea065c857052a0a2c1ec81530195174e09781168b97046c0824577874209742bb45c78dea1ccc05387948ad71b0c38680ab0e1500ee01d856a819712bc25580cb0eaa1d6c1f887588197052c25784ab0f92032a0c9c0ed03251716090810a8b87072c50e44df8f42029c37f404789be011a065c4af0956032a0b6c16d02ed170616082a48b770c4c15245b9948616de51e8a1c834f0a7c0d34593802212bc25585930ed900ee01d83f1002116d620386288b6303b42898a4a8b5f0cc40d345a986420c2a262c1cf0989169e09780328b4304bc081459f838e06840cd4541823615022c7c58f10a5167628d82b28b37057c08545998b92118a2cbc0ef079d164e1fc876e8b23072c102458f90be122442d45098a12288c086458d840204322c4ca41099116160978114897f12fc13c45838faa0aca2c0c0bb048601d22bec24702ad15ee0c084108af3059c0b4817d022d15d616083ea83e308240f8457384ce07c22b0c47b0b9215fa2afc311061915760e6810c8ab30744086453786220c2a25ac4b50a6d15560da819c8aa705ec081454d839e06522a3c24102f60a622a2c1cd1439150e0c384108a8306840824507839a043408d8507020914fe19682b48a7704c408a44958a7612521a8c3a506a114f618282c10a730cac15e452d947a07ba0fbc20f081507ce0fb827d03e5149e090810c8a4b0c741864523863e0ab2290ca530545147628d82b68a0f068450e4505880e0f6a16ec2dd0559140e16982ac859b0b3415d450185a20aea07cc11d01f113fe0e88a1e89fb1a6c15a44fb86220aba27ac36d081513c616084ef86220ab2276c2c3056913ae050803289cb0b1c15a446588ca0f3a270c4e903dd06f62958a1c825b) (ReplayFast.packedGroup 6 0x10ea009c0131039005e09e81028027039400c8013015a038c05584590da200ec14483c1002e106c36a888107e21b2200bc01701ca006400980ad01d2038c055868b08b21b4417c8179094e039c350803b01b2105423b86d5070208bc23d85cf046a0d841ae83670d961b34369842500aa1b1402781ff0505005e00c80e501c60eec140839907ce013a009c0e901c6005c349801305de1c82009c01906b2009c2428367040e026c07180e5002e1b1c1c180e90d26182421380d9005e0ec401a801303d900d6268809e805f00640718017072e1c82013c09b01c6005c00c80e5006a00bc013839507321c9402a804e805f038c00b80e50d8e00641ac83c7051e0d841ae83650e461c9438e8055009e00bc24b8037007e103420b86970882108438a871900a608cc0ff8259097900fe017849701c61ca401a80e90d260a4c14083d107ca1c1c00a820300b6138c1af838b0b46049c044810907f60594388403781c603a434980e50d8e00dc38f402f87960a4c017403581c603a434983cb05260be417b87290e3a00be1ef8a70804f006407180e5002e1b1c1c180e90d260d6406c83cb052608d423183b10b9e298417484d1004e1ca453883e107be1c1c38e82030929009e00c80e301ca005c363838306b200ec14483c1004e105420d8053007e0fc438f402781c603a434980e50d8e1824213828907821754396841b0842108c391871503fe08c424a8026802f0f0414483c501d2039400c80a90d1a116437582f902f2038c2d2804f094200d41cd83590076036402983811102220c203887b002e1214103836706c608d423c85bd08b5005e07480e50d1a00bc3f18017002a1b9c1f286d8806b03a4072801901521a341ac80e304ea097406280c104b6095c02786df0dc6116421f86eb090a0be402c8015097e1b6200cc03507960a4c00c84110f39006607380350d6e01343cf809b01ca1ba4074869901c61c9c06c8289078200641e284de803305e41b38207046e006406380c30b59006611b838d05f205e41b3820706c6030400c404d813600d407386b701ca1ba4074869901c61c9c01d83c7051e036414483c1013a013410181fb03fe1d1c3bf877507c210fc3ce804f05f20e84053841b081608a426f842f0f260e341b28576814f039c35b80e50dd2038c39380d9082a1094211879909be0e1c1b084ae813700ec3eb404d806a03d404e804d01ce1adc07286e901d21a64071872700760f1c14780d905120f0414982790afe162c2a480cb0b920e2c3c9809b0e8e00540648799014e106c20b84df07a20f7c1c6803f02521e7407883f302b61d4a04dc03501ea027402680e90d3200ec1f0809b05f21e7207ac0e30e4e039412e8257009e10fc3bf409d81ca00d437480e30e4e0a241e08231046e1dd404e84de8137039c35b80e50dd203a434c80e30e4e0f1c06c82790afe15242e480cb0f2608a40538799070e0d8404d8362819715241b28494814f105421084df071a11ea026c0e90d3205d40bc874707c21e7201ac03b01d2038c06c80e5019605cc053822d0d2a00d41d483ad07560d841ae836506ce1cd439b87310e76013402a804f01ea09341ad817502f21c242518738849b0f1c071820303fe1c2438b8425045103d61e3828f01c6176c2e88493085e102c20a8421062901561dd8281087a0f4a026c0e301ca0934129871b087e013a01ac0e302e6029c0748695045a032c06c80e5009a1c2400a81750406015402784590e72129c17c80f5049a1c6c21f873b07aa132c1018175002a038c0728289052600d42b5809f02b613cc078851f077d03d6101838480ab032c10180e901c6029c34a822d01b212841298384809b038c0b980a701d21a54065803b01b2039414483c10922015413981fb040e07fc38d873b0e2e0f8439c82f9087e013c026842f08821cdc1ce84930bb208d407a809d8846106a026c0e301ca029c21f804f01d21a5417c822d078e0a3c06c804d081a07dc07a873d07a21054442847b0b9a173c2668235091a027221fc3bb050210fc1e9405582e6029c0718055049e0934389871b097f0444149828102c911de14483c1078901560b980a701d2038c34a83cb052601540bc8476862b11ec39e4027813e009c18a80130a41128e1e5829307c629c224ac017013d124607184a7094a1ce41f0873a80ab038c0b980a707960a4c02a84a708ef104439c405582e6038c05380e90d2a08b406c80e504f2015401385c6870b00540ba84be82e70f0414480e502e60f1437f417381c603943678251019608bc1c286fd040e0d9c0b9409b8186026a0b9c4a301ca03a434780e30d9e00ec1dd80d907960a4c140888102e60f4c02783a108ee0f4453886fb02f2101c24a447781c6039436783a1094603a434780d908b21bec0bc82f906b60d8c2df847708b511661e58293082105ce25180e501d21a3c06c83cb085e12441e884590b7e0d6c0b981790dba150c37d44918076220407280e307960a4c53886fb07e2171a1c2c22f0946038c07286cf04a203a434780cb00760f1c14780d907960a4c34d804f11021a74538840d082e21ec37d842f082a101c0bc84910bae176c2e4835b08f607fc1c286e1084a1be234ec03b01ca03a4347802f0fc6005c00a86f307ca1b6a017c0e901ce00bc1f2802c8d370eec14083d301c6039436780cb01ce)) (q (ReplayFast.packedGroup 6 0x3ac4c480eb132609040cd819d04be26444c6814509121a04228898f064210b20a2c3d307460c3a045c07b0ca101a622881b9131d018612081d5075500c6120803103aa084c0cd4031848201a4213803100c2077c072819f0472022c0a281188273098407f408b848201a403080e5036a022c120806900c207c4072406986de0dcc18540618062025c120842701d629ac0978133005604e449f898900c20cac034819b04d7067c0d981f7815203fa034c241084e03ac0e381db03c2020c07f8991093606cc2d9819d05ea054c4c7832100ed0186120830b057a01ac19080e3033607dc0304031812e090408b81df00d20c341b98a6b063a00c4187424382f60452030c0eb130a264449f898f13120ccc228866e806309040f081df038e109c195824306aa0edc135803100c20452135c0eb058204144c2893f05320ad2030c17f00c1090e19f8389021d08260cf826104d507c6035830a831b09040758987036a06320f4c23b020d06360758987030b0904213839481d3065c0f840d582fe05a205dc0d5076602ea029c2ff03190096029880f0142071c01283df062201d40dc883b0342287429584f7038620941578841001e03a408d803305820a8c3f782e7109903660a0822c811b060c2be402590aa014c4078025108e03641ef831106262104050807500e2082412182dd1096023442c81e303d2071407f813b005a0614081408d8142037c06d842f07fe1144357808d0d760c0c35e43df804a211c1e5c0dd01b6206c42e830706f202c42b4436d82a60672197c37910b9020615f884280a7009442381c700a621040408247801a1fba040c29f010203b40758241105e2094057c1b507ad0206270836c80a7014c42184f9065e13a42ab84d909f2139c2b3806d89de169a029c0df01b60b4c29c808109ce159c2778304804b014c41d80af00da20940d2802510a901b60e3806d048e203c082811b025e20bc1b684e90a2e0432123c0af00da014c41d80a100ea01bc18e832110aa069441280bb048e041a057c1c700a620ec50e852b093a217406e80db10360874057406d80a620ec40d81a101ba036c0e38a1d0a561274057821d10b9014e0298069079601b418643cb81be037406d80d30d4101a6035830c80a70c34069819d063a0c8442a830f00a601a411f841a80d3037406d83cb00d21b1436a84190da50f2e06f80db0a621aa21d8c20d07610f1e12383be87830a7c26141d783ae0eaa0acc0a102b10efe0378075072202ea1ddc1df022d0ec61b78528875b181c30784330c2509ae0ed8112812709ac1a381e3005e01ac04943ab8362066a1d4c6710ce611ac32b43a1836a09021cec1b301fd0e5e0ef8112824b03ac0768124831b06340304395833609a40ce438d84ce060407f438b85ae04f4275438985aa0aea1c3c9cb02be267a12ec37904b908060768200870b057c4dd4297852e0e1400688d6870b0a6c1474251838604120fdc0ed03f60f3a10fc085061209441cd821e84670a7c1194229801a08a2013c4a7004d0276146809c86f7025c221429786f60e14004800f001a23643f8829711190e161bd800d11c20dec00688cf11e6057c25b8383843a23e21c0c1830492055a1bdc29b01de07b217dc2fb0a850d6600688f6840f0d64103435b8aae156c51e8295898e141a09bc32d026d081e5158a2305660d6c0854191817e057c1034137826e0c142b3856f144612cc2a281a103220a5209bc32d026e29121b6c0db01be01f2073c3a301cd0dae0c5841086c70cb4182436185360034001435f88ba10a2031c18900c50d761d183c886b7046c2ba42e985360ba21acc405080108061008a4a866f02fc0af870e86330ebc15f4317839a292a18ac00d0012223213cc0ef04f1096e189825a85f30e2422b420f841e0a2a17bc3a307cd0bbe00a889285c702fc17181ee843f0dec25a821e84bb02fc12e81ee85d3003426142e389d2021216dc13108de14ea164c435052d0a9e22e842c849b003412642978952161409785a1022e04140bd82670aa603fa098c53b026204142c98102852b172c08642938aa60042148c0ef0a26072c055854102190a3e07681ec850708744c94279839614b213ac311054909c600780eb04e1093614d824c84e70c4c4de4271853607b212ec4810165096e2b7854f0a7a0a9212cc1cb1495094e19c82bc80770b8c01d424d85ce0a9a11bc8d9001a260a119c0ef06f2087414b422d805a019c019422985ce136a103ca670565080e28480fa83f70a742614179823e05e20d3c29d000505e60e5810c82eb07ac08b4173865e0ada0b2c32f0569056e109836f14d50516130813501fd050e23a8470826f293418241298ab60ad2093c139022d02a612f812681471144054408b8142028c0458117023205f40a4412784c2046207ac137022d03a607d85b70a15039e13783e681cb077c0cd40e383c2066a065c25f0449032619b83190615031e2698551056903162c182a4818713dc2e040c1834a170a055c0ef0b7102a607784c4814f0a7c232402781c2009a04fc0ef0005027609785608137082c1b54089828a0a340a1405b85b60c5a02cc3710d2d015613883a680a70db4148404f852a0f72026c00905920a9201fc0a10122069c047403b86660ad201bc2770a2900d60f58118805f078c0cd402782f20be420440198912) (ReplayFast.packedGroup 6 0x1ea0d7c00f01f5069e0d3830882530a7409441ad80e606f20d5c2d1055906a60028072834f000c2b74129800604a20cbc2b30006156a0c6c0730a190006000858c830b00041e0416d80020d820b0c00105d1056e000824c82a700042d7415180020b8a0a2c001145d04fe00081a68273000427e4135800207b2099c0010ae1029e00080a6826300040b6412b80020882080c00108bd03be00084b081db000425c40eb800207ba074c00102a102d60008a42811700043a24085800228a2041c001079d01ee000858680e7000426140038002000a024c0010091013600081ac8077000412e4019843200460c181468003090400c8001048203ac076897f0022075410c81168023000401d80eb132203b44bf8011048201cc4c2804d06560cc415e893f08a60f941dd404d81da03ac4bf8001009a00ec4c8844f048200440cd80e5038e06bc49f40738002013401d80eb132220a441280ed12fe113c1208011060203bc158832d00e610540cd80e5038e24fc1a7843905e2191c2d9851b093615b40b2808501060c24182836505da0e6c0ff837d046a14cc0d54073809a00ec205837106ed013601d80eb1322004412082150372263c27a840b06e20dd415e8985065a19b418982ad130500ee120842701d603b40eb803b12fe0784071819f036604e401d80eb048203b404c897e807701341204001800200ea026c1b5084e06740eb819b04be03a201dc0ed01d625fc1208019836a0612000c001048206d40dd8427020a041c00c8199015208ea00cc12f025609040da81bb03be04c4537400181d60904039803b01c626440088019131e06740cd80e504be071c0ea893f066201ec4c180eb0482039449f8011084e0004216842b062208fc18280ff0ace15942738a3701060a9404b82c101160fb44c4804d0066229a045c0eb026604d4453804d131101ee193842c8033090401d819b01d6090401d80e3132211444c480eb0482038c4c8801103be24fc19881db03aa071c213807b01fe264c00c89830116159c24f895c8117004419881c70602139c0db80830876025c243806f02a6092c1d48501069d0066075899300220cc418983050ace06dc00c898c8077090421380eb036206cc0dc898f0076076c0f080ff132211444c4807b826a04540c083e8807703ac12081b9131e06cc0d8842700f600ec0cf844704ca026407f403b81d626442288989024e03ac49f80110662109c0568213023203fc1378161075a26344c9815b0912022c01d407b848206cc0d88427042602d407f4073848201cc32481b1036a06cc03d8100816b067c13f8261016a0e5c050813e820303b4075897f0482109c109811901fe09840cf40ad8426046413680fe80f7090432481b501d606e44c780ed12fe00440e381df03c2065c49f89910cba0cc421c85b30b56126c2b68473010a0c24182841d015a0df4236822f043d01ce0d0810100e601bc03d820d01da03ac4bf8241033a097c08280ed01d625fc21381e880f706840cd824080e704040d0824100e606ec03b806f06e6066c0d0824103be0f5c5354073848206840718101002203ac4c88073038e077c49f8331087216cc24d856d01060c1404b856280e709040d080e301d626440808601046203bc07681990c9e264c0fc811903520984297853500e601e40e9848b04ae1a041d3860e80e7090407181170c9e03ac4c88011060224fc198866f069e01cc1b7821714d600ac15d407380220c042fd807300f60da41a8860e8203068412080eb0202038c0a2899103e20664109823d031a09f411241f18482068408080e301d605144c88011038e077c49f8331035f10e42d9849b0ada020c1bd8304831b0634120842703b606bc07f824b0cfd06361208427031904e609c8118835f004412080eb03be054c49f865d0662264c337846b044e1a020c6c199047a07da0a2c1a1030904c61b682408203068407580ed030a25fa008c0ed002203ac4bf8241020206bc0c2410181da0044075897f048206d407680eb002225fc0808241084e03a40ce410181da03ac008897f048200c4076801101d625fc120825f0aa903a60f4810480c30cac187403b8bea17ec21985fe806306d40cd4011848206342138061002200ec09a803101fe076c135819a806300ec09a824100c200c40d9819d0336054c037403b822a09040808169042603a40758115131a05fc0c08241020200c40e381df03c224fc0a280eb132200ec1f5898505ae229c4c984890bfe187400a85ee80770ccc1f583e90582113c01d410183b60822074c427026100460c6801101d204ac121810082c319bc32684330ce5040612081b501d204ac08040e9874209040cd819d00c2054c018806e802306340308241002204940f080e301d209aa092c40d05160dc418540e9848202660f08212802301841208427002207840718447033e08e4132829880d30bac2014011831a0184120842703e20044151826a802303ac0c6898b03e226240b7827f01d62644414882500c200c412084270426077c074893f00d20454008818102fe26340a284070cb219ec33b86270c3607f4247845504560492034c16f01d620a4412824102fa062c0c18133114e01a407685fb0cba18fc33b862b0132093c203822b08c20582151c1db073909ae0308241084e09aa14cc0ff0427045c0be811883e3)))) (q (q (ReplayFast.packedGroup 6 0xfe43304209808207c414f805d13c2062e083829f12920abc02b892512ce0c6411c417d8306130202ec1f100820d3414f850106ba062c104890100820d34054850106ba062c1048249049e019414f8a0f00ba09742f283f507e217840be85ec8413092414f80a904121224129424f853e019402e824f0bd2122412ec9390096231a124c29f015224ec12b890300ca09244644253853e28342038065049f0a7c482893d1196092602e804b0bd1082650884891425062e14f80a90cd219f40c5893700ca231402e88ff009617c20c5c3f507e218c4343817d8492197c1e2404185360a7c4e28041048e0d1414d89448083091c14f829b04a60a6c4e6829b139e01e4020818b015205f41aa83b7082105f6020818b07861042054c20905750106123835d00f20ebc054804100520aea054c29b02fa03740b481670152067c11d86610c96073c127404180820974244867d07fa19aa12ec29b12f2010c4984041853618e42f186450c0a12240208930847302fc11c4043817e18342ee80430c09096e314862d07aa185207fc34901fd095e5088a15080e282a129c3431389093e50384891405093606b863283e30a740f8424b82ba1112123c29d0536270a121c29f053627120d8c0a709e206c203ec07d05d61672120c00d0012221a11ec14d11d908ee4e787e912c908e6301861107ee182a11ac23500160014454423591b6001c448417f82420f6a033c9b7116217144ce403381421614097802d806600b40bf806684570cb403e856d093d084611382be819303241154203841608440cd41fd8586065a0fdc0070016223a0fcc2cf04a507de10b858e83e30a7c4e841e5879a0aea0f0c16b0801075e00588d082eb072c0ba41d38242166a0e0c3871241013e163812108fe013a0dfc8d70706239a04ac1eb012906ce09181af800e03ea0cbc29d032d011614e804480770a7c01d41a9853a06a20c6c00f03ed061e00782a480c70a740fd402985fa00a40314175839e26ba0b2c2fd00bd058e0a680f882a7053449440ff8672043a076c29f030a165a071c18714e1038614f815281bf0b0c28240dd82fa099c0b140db81c605da063c29d026902ee08e811f117102e60af89088163077c036408f853e022a040c15f026501fe14f80ec80fb0a7404140198386296c1288019085901b60cd806d033d01d6161812880db08e4054821300d901c619f831b021d01b62a980fe808b020c175851c80630b0c11084ec803b00740188080804b0c7c185401d803a0094420401d848e0a6c0188843003a211c1a28045101d00c601887ee808b0cac022403180621ffa022c0df01b601fa01ec0a1011d00c60128841001a037407080db10a2213417582e7007a12ac0224025855e007418f8846803f0594160806c803b007c00e82af1081007e18883ca803b01d40408031101e00744178075004a1f6c00480df01c20b14038832d003e216423e849903d605d42a58595023601f42dd885480fb1124227845d07ba212a00ec0250fb6002414f80df01c202c442a807d104a047400e407d8012037c070807d04a102c601287db0012037c07083130162210c16284ad003d02c601287db00120a7c001825a80fb046c00ec1b3003901d6012832b00e2210c3ed8009053e06cc06f80e109ae007a038c0250fb6002406f80e1058a031c00f40258062203c1508301004a01f404880a1011e0e940588311062601d40388855034206e40e1883b104a003c05c882f01760cf40c681af0236074c115839306bd063614f818c8177216413181cd0066046c10140b9814201d40e081bf03f102c6018880f004a024419580a680fb0094018880f012201f40588031101e0d3442c834b104a009406f80a107b2212c05c811703a620bc192811f00ea1acc0dc81cd107502e601280a1011e0d2c19d80df01ba038415d82d50052043c34480b9017607a413f81e5028101f6018880f03ae0cec1a680a107b201f20ebc025012102c6018880f004a0e2c04880a106760d3403e81c303da296a03ec85910960a8418080df01ba21541f7831308a21ae43538391065100c612380b1104a0a7c01887db0202037c07080db08fa139c00e807d0236071c26e81171076072c4174031816200c4412407f8202139c03f40b1801e0a7c06e87ff10360cbc0584031804a00c42e9882e8063009414b8031107506f60da819d037a066a072c1b501c9046616181f081c70b2c15b40bd817a0cac04a409983ae038c0f08099033e07f408c4097812e1a420a1c0b505c2050a010c02102150626082803300d60ab202ec18900b908c60e68526845f085c0a341e58b320794136808e84570284019802d05fa0b7a110c32b0a6e0a920e2c287051a071210fc58100e1008602180208127034c049421984f60a1c0b4421594e605ec13d8168841b0c6c157420983160f8c20941ff930a27540a688ea83fb08e413080fe8027045408b81050206099c00941f9815a023a0d8c29d036214fa0fbc009001a222a0f8c1b1056507be18f89cc83db02841e3806e83d30a1410883be83b726144c88a57130d004e009829283ab004c1c640ad802602b20e9c01306ad06f60098268821f004c08740ff802603fa0b9c1e3033d03b60d8817280270a241408225002502c605f80b101d906de28780e88367134c07741a786f20a7c0d341b19456) (q (ReplayFast.packedGroup 6 0xafc03c83190476035c122832b066a064c292810f0772028c0f282bb017e0bf4395872f0e4e1ca439086ab0e3e1cb4349836707320fe41bf83f1004d028e0518970832707dc535417582ce07042178175032506be03881a28087010c4fe41ad86ba0c3a0a2c21d028904c610e813083470554066409f813e038a0ceca271289066e0e88136828b05142a64029842600a408b4193940a25c450189ad03a20cda0bac96502ea02fc38740a392f6028c4bb41878012061a096c12d030d063602c854100a505be0b7800f03ad062e12088d5000a22820c3c88d001a22ca04ec12f013a16142b98116825b00144744011820a0044083407780ee0236082808d020d026e04d81f4824b0c8409681c3024a10b20c0c1cf024505fe10b81e882ab055411b4019803200ae015825082f7063411a4057858a001c00181290a9e0cac29b805682ef0a1c0e283be807f00fc0b940bd838e02f2065c2eb02be032a03ac00d00e905c600680cc82df244400688cc82d7236400288a68037072400d4111829a0442040c2eb010105a608f85f680bf017c1b1403f83c600fa0b2c00b119d058e00588ea82ab003c00588e882a30744091414f82be05da07bc14d01ed052e0e780dc828f002c066414580e614aa011c1cf0269006e08f8007058e06cc011817f07ba0d9c0b8801a823b057c01c4119823a06ba009c0130231020600980808147004c05141438026050a09bc0130b6104d600981ac8003004c000413380261642098c01304f104ae00982908247004c0a8411580260a3a088c0130289027e009809e8203004c09940fb802604c2077c013025503ae009810081d3004c07740e7802603aa071c01301d102d600980b48117004c04540858026021203dc01300f501ce00980728007004c00140498026012206ec013040903560098a3e819b004c09a40cb82d6081a05bc32b004902ae00980e90a1e047400380ab0b3e03ea048c32b012102ae08e8058810f0cb40d8402b8386021c0158a74815311d427d841e8033070c19382a7003101ae1ad806a81070cb4163839f09c901ae09b805f89e214fa02ec013036e058a02cc0130325015e162818680a7004c0554051863e0b72021c0130401010600980828073004c066401b894a06940d182f8802b0b1c2f385c48027010c14e829f13a202a4166801500be092400a801301520a7c0218041022e015c0b385e30c2e140400d4029829209f42bc401581521a1402e805300a1004e0548065053e010c00988cb127a0b34020890500be012c2f18015022200e200ac0a900ca010c00982cd053e232c49e89050096284c50b804100be178c2bd8653029617a2009c0290152010c02c82cd0422017c00a811100260afc2bd8653016e083c03540b7853e02dc2f485f10bbe095c2448a090246265a035c29f00d6230c30f867d07aa1a0a05bc29f0196012c49a80e7016e244a065c29f1206240447e88dd091202de091861e80b3059c00ac015057d006e12780590096239409088fc802b00a414f80430082017411383b10c2e19142f9806b002a006c2f181650c6901ae4638489119100a6054829f0086010406a80290072014415f83b102ce185c2f185f3002a22da02cc8af1186047c45540578152014414f804300820abc08182cd020a14040b380e300b201ac30b85e30c7a19042f983d5002a230a01cc0a90536010402e80dd04161a1431b85e305e614040a3808902de060c07882af020e188402b8039029e190a014c0a900a600a4155405381520b340218053016e194c08180ca81ab079c0aa816901aa04520b4c05d00520af20aac1e700860554124829f022a18642ef816902f6082430a4155815207e40ec81eb03ce010c08d811500a208640b48a6b03aa05ec32981550302110415f41818316046c14f825b0bfa19940c085ea8317046c14f844f07aa096c2f486630bf2060601c82ee82ab0a7c4ef40cb82aa0a7c4f189e1130e277c11e85b481530a7c14d89c500870c34021838f015208641e240a9861a015c0c58071015206740cd823f019502a6020829b04760932021c0410152190c0c58071053606041a1833f068a0ebc1e482150c76191431e81f108d2014c499804312f9060602080a90c86062c03880410c6e0a6c10a863d030218841fb89c8842b010431b829b07e227220c0c2fb057102a60c580710536059c15f805d022e099c10a8169030202a44e441f192ae256c244895883170a6c14e89c3055e0c7c12340a98152062c1f983f70cc5062e33383f50cf101061218040815318bc0548622808307c4020807102ba092408a818b053e08e2127c91d1136048449a424980ba0afa121ca39008108e64d1815f124901060ae829b03820454020830f0485062e0c5829b1395062e0c5829d13ad062e0c5807180e20afa104c03911d9062e14f89e28297101c50640e7927224f4244893a80bb010451c805c81530fc43144071859a0cd403882ae80bb0a7c0f8805d0082039c4f089e313d202a4166836b0472277c20382090296062a11cc0410a0207c2054c29f13c207c40208155130e08f414f89e313c202a428085b513bd08263148675070211b433c40e7853e07c44f189e1041205544c3823d0c4a039c054862881cf0fe41fe863101ce1882104c29f03e2278c02082cd06d608240c1815702fa09ec32d865505ee) (ReplayFast.packedGroup 6 0x12c026c23312d5009e45a802711d5012e05a811d0906046c08281a1015101260de89b300f6032c4dd403b8076277403d80cb13f900ee0d58323059a00ea01ec1c314e900c64ee8065118100a60b68030800700a40018757034500ee07f8a5c8007000c4c78993016a293c4c183130075000e03a899301c6000c05a8a4f02d60b4c154831100770c1c4ae40298052261a01ac00712fd00a60118074800f00a40038987006a001c0494035800e004a014c03501320c040148007121d00a601481550092001c01a803d007501260148007006a01240ef84d50af209b40ee832b130e05ec4ae81a7132501260148007006a05ec01dc95d130e2644025893e8053001c009802900ca2612014c0070026261400385010052261c0b5895d1322029449f81c70075001e003804902c9001e0248007018e008c4914049806a026401a800701a60124026832b03ba253c02480ad006a001c069804d06560774185831105d6015c00780c505860b144a989551296227c12580fa80af012401a800701a6013419581dd06160c7c4a2404d80920134036894e809b01140564049806a026405880ad000e013400789fb12de0bac024805703fa057445f844513e10136003804d06560c2c05881ee809b02b405889fb05d6013400588f6816302c40568333008a27d2058c0ad006a0ccc058804512d502c619980b1008a23ca058c00b0222167c09140ad800e027e066800b004623aa036c0b10069012e1988123038e01b2003c007019a002c01a809900fd00a60148034800f03340b181a3019a001c0258065116d012e0668501006a001c005809f00ca026444b8887112a012c444409f806a00a401ec4d503be03d410c80ad007900ee19881228063153c2ad8030806b00ec009803502ca033201ac0cd006a28e40aa4035819a055401d809f019a033c0058751006a23c2067c0cd0076002c03fc8ed11ee23e411588d6806b23b447788f305d6040403f815d006a234a064c23d13c1030e13989b4813f027c0fd80c70075027e061809e8167069445e403b819226140648981019202cc067890f0046261c0328155131a2574141895d06f200ec49f822301de2642059c0c9121e0324067802301a205ec00180e70ade261c4ae8481147a0a0c01d80b3127d034606488a70a0202940e3895d050606542958073000a2362067c0c9132502f62408a3d01790326064814711d502f652780b3843a0de424f8195017a02ca064c0c904e2051c47440c980ca0334061c00b000e223205bc00f001623ea052c117042605fc0a440938046261203ac013130901860f0807a80970de4070402983be00a426a40378626056a009c98d0026243c0308044802b0c5c01b80a4802726344c38093130e012c009802f02e6086c0dc80c880272644196801312fe264c05f890e802726441968015002623644c181df024e01d44c4404b802626040aa80ec802b26340098983114e0b140048015121d011e002804b008e03aa02dc0b700890096291805b05b2083408783410049004e3ab898b002626044c9898f1472261c119895c8027030c04c8012819325744c3898f1326262c1bc814280270ac40c7801312fe263403d80cb121d030e51c8991010e261a05fc2eb02be036a052c2eb029d024e49f8093121d020e090808280430b1c090800500420aca049c2eb00fd004e0098988802b0bac0cb4013930226344c2897f00260054180895d121e264c1bc82eb03b6103c01f893e802b243c00a88a6802726144c3897f00262602044c0050199004e51c8013132a266416188df001a02fa009c989002602244c180d1019224fa044c9830586257406b80cf02dd004e04480a501b2004c049898301be0b0c067816f017d004e0d680c311320bac00988a881bf241c00a889c81b3228c48581210239035e4c182c3017e260a068c11b0406050413f8287044a067c0e3810d0a32144428d846706a6037c48a40cf85d60642061c2c702421d24061899b009e01ea061c0c3002b0bac0af8014818724642448916817f03a40948a370441028e1a3830e813b0b1c03e4077838601da000c0010a8204d2048c1c7012101c6259829480ab05dc06c817f0459008e01181bd035d008e5138023121a008c48f8a65004624bc484821d0046052c496402380e2008a013c00500e5008e013802300aa289c4a08115001a234a03cc17111cd0156011819c808729244e640278046009c5138942804f299401181af144e02740c5809e80472994011896f004e008c4e689bf06b201cc28c89a90262096450c4023804e008c4af819b12d5008e013802300e61464021899d070a13fa021c1cf028a010c4d54023817e008c01380a3001a239c03c81f301ae073c06181bf00aa0344067877d0f060ed413e84310b52102c3c0402386ba01e41d7832b004e028c0f98167024a008c4ba896112e607441c284890ec5008e03c81af004e07cc051832b075e049446b800d00e6146401181a1020a046c2ac895e824b02fc061800d030205444ce40c381ae06fc47187188147070403c81f302ce035c0ba823b00aa0ebc3b58761086e1d92013c1af00f2027401389cd05b60afc18a80030a9e01e419a81930145009e0d78079013a009c18a830d06220aec061804081470aec17282c1077a09d410f4027835e01e416d809d048a0f240dd812507fe))) (q (q (ReplayFast.packedGroup 6 0xcac00f81a911a5007e0d488f703d600ec04a401d913e22c445280bd1181006e15f832b09f6029a00bc017000e262400089a5004e22e404488ee802f001c00f801b002e267a00dc01f000e000c0008751115a0224470400b800e002c01a400781e2001c017801b0199004600888b5019a00144754011803a00044c2800b016e004200ec9a1000e04bc0828103095202bc0d08a730226071c02989b2803700040058154802b00cc0034013864e01da007c08d14dd002651c81a3037a004c01b80310012003a009ca3900260104011801c802728e400d80130002009400a89c91396267c203892105d600e4030812f099d006e00a8025003600a4015899f00b6246a015c11f023a00aa014c9cb0016269a012c015138e27b402d8926802b009400a88ee804b0b0c00a88f300fa233a00ac015005227aa007c001133900260128001002600240078062804b002400f800d801a0332004c03d00120094031800b04690026028801f133e002400f818f0016070411d80a3008500f60008025803e0024012899e8073272c04e88b28013002401bc027147200dc0638031804623ac0118a391386275400ac55f02b5002600a8009013e000404940098012005401c80010062264a01cc03d00c500c6000803912b900be0a388e0802b28e4018802e8013002451c89448013005444f8009019900564a78023128e00fc003894112aa021413b89090172005409b804500d2254c0e3832b090e113201fc001004e250201ec1cb00a603cc02c403b8a8e112a01cc21d026500de18a812c8063267c063800d801a2382017c0231341009e1648006803f0b6c003401b81e2001a00bc001130500460208063003900060de8027006201e40138023002223ac00b8001128d005e01380230016028c00d4011802201ec020812b09ee24244a780cb003d004601780170022046c01b8059012204e2017c039001626c400580390476002c013812b01aa00ba013c1bd0016009c01d89c48003072c000403b804e01040b088ec804f009c128811b0386296c005803b136200f40f689450396043428b8a3d0476065201ec03b004e094408d800b021204b403985190382042a01dc02704a2046c01d891f023a26ea01dc03b052e094408d8909023a253a01dca5b038607b401cc00b0071009e00580271362030c4e080b5149e0c1c4b14027804e002c4e780b5007625140e5823b01b900ee05e8964804f010401e803b016a293c1898307004d00f60b088f88077058447a4039830e033201bc17111dd00c600589b1031a072c0e6802f928a028c4e6401b803626ca015c00b124100a60068028804f25a44b6803711ad00860968184803f234c4a582291299007647581611385006e4e189db11d60734000c00d0001005e00b813d02b100460ac8102801728e400580f10022007a005c00b0006051c478400b801600ac00180270076007404580e31482131c259801b0eae0084084802f006205e406089ee8063252c4a888d3023e03da017c0a100a900864db816911cd006e07184c70116119c52084d30176008401c80590bee0954473888d0aba006a005c02b00061d443ab808b148200bc005814d00ba03f405988b0805f239c47a8031111900ae0158003005e277c47680c90116047c2c4402f800600ac013803b005e038c00c803d001604fa01ec8d3007e01fa01dc9d113a6023c08f8a410bee23aa015c003005600ec476805d0ea222da01dc751005f023c00c8a410076002c0a6805d01fa227c0d0802f010e22fa01dc0ab111900ae001802713a2023c5208751005500c60d28118805707fc07c88b4804f000c28080650176022c01c8a41004e17dc2648153023a27d2013c8f302be233a010c8b913d60174477401f803e00840de89f7137227844b480bd016900864ea89e10032253200fc0651176022447840118022000c492875712560124497891f0466243200cc07b016a293c515801e8023006401d803100060044010802b00f6038c05a8a2b149e009c01e807113ce27fc119896e807b28044ee806b13d1009e4da89bf00be26ca010c003007600640188011021200f403d80e3008228ac23e8a23008e012c013802100d6013c45b4021917e008447b404b936a26fc45889bd010626ca008c109036a0044082813b036a041c046817d02ae01bc0cc827b0142026a018c0190076000c084804d00620b4c28181890622046c15c807b016a00e41958a23149e057c1c2855d060a2852018c109000600ec0268019007a01ec0718a2300ce00c403889ff009627ea026c065002100f652d8251007a060c117404793e201c44db4031940227044f98231118100460da8107020a00440c1828502ad006601d80030062011c0848019037a01b403a808113c627e402689ba80eb276402589d680db27bc02589ec80cf04241c2806680af12ec20b404793ba27cc04089fc8063000c01d806502120064018807b1446011c4f788bd03a627e2023c1bd009626ec0958223129d00c6158803113e6048408e89fc8077000c01d8757008e01b44f440478eae1404023805713fe276419680bf13f1015e28080470096012402b89ba809306d426e8107023601640e3817d0331011e50089dd065a01144fe403b80061d5c01d85010092011c036c9e50096278a023c75100ae276445e89f905d6057c02388f480af) (ReplayFast.packedGroup 2 0x102007c0070016260c49080b509d200044cf812f0b0a174c00a802d038e251404b89648017005c00d8011001600040078013133a000400c80b51282257c05e89aa802706f4005400f8016004c00581bb003a0b2407281b5001d007600581bb07a2015c00d8011003202d403d80411456009c00e84e5010e)) (q (ReplayFast.packedGroup 1 0x406682c9062900060018001001a0012001c0070005001606680090016003c45b800511d9003e004800b000e261c00082c91345002e005800f0042) (ReplayFast.packedGroup 0 0x50006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15698 : (runProg 6 (evenMask 217) (s15698,get4 s15698 0) p15698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h101 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u101 Z2713 101) 113) 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u102 := (R u117 (R u101 (R u69 Z1907 69) 101) 117)
  have u103 := (R u117 (R u101 (R u69 Z1913 69) 101) 117)
  have u109 := (R u117 (R u101 (R u69 Z1917 69) 101) 117)
  have good : Claims4 f s15698 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1426 32),(R (R (R Z7687 u21 21) u85 85) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2810 u51 51) u53 53),Z4177⟩,⟨⟨(R Z535 u9 9),(R (R Z6686 u118 118) u125 125),(R Z535 u9 9),(R Z535 u9 9)⟩,(R u96 Z1646 96),(R Z3207 u125 125),Z4725⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7018 u70 70) u119 119),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2083,Z3454,(R Z5186 u109 109)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7501 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2351 48),Z3763,Z5660⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6328 u77 77),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1513 u77 77) u85 85),Z2984,Z4315⟩,⟨⟨(R u74 Z593 74),Z6769,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1712,(R u48 (R u32 Z3274 32) 48),Z4904⟩,⟨⟨Z999,(R (R (R Z7108 u21 21) u71 71) u85 85),Z999,Z999⟩,(R u74 Z2172 74),Z3514,(R Z5260 u103 103)⟩,⟨⟨Z1307,(R (R Z7569 u21 21) u85 85),Z1307,Z1307⟩,(R u48 Z2411 48),Z3830,(R Z5745 u109 109)⟩⟩,⟨⟨⟨Z309,(R (R Z6453 u21 21) u85 85),Z309,Z309⟩,(R u96 Z1556 96),Z3035,Z4411⟩,⟨⟨Z736,(R (R (R Z6828 u21 21) u85 85) u125 125),Z736,Z736⟩,Z1818,Z3325,Z5056⟩,⟨⟨Z1037,(R (R Z7320 u21 21) u85 85),Z1037,Z1037⟩,Z2228,Z3617,Z5309⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z7642 u21 21) u85 85) u125 125),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2480 112),Z3866,Z5849⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z6496,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,(R u96 Z1600 96),Z3100,Z4551⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1867,Z3385,(R Z5122 u109 109)⟩,⟨⟨(R Z1170 u21 21),(R Z7412 u77 77),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u48 Z2255 48),Z3658,Z5521⟩,⟨⟨Z1401,(R (R (R Z7668 u21 21) u85 85) u118 118),Z1401,Z1401⟩,Z2672,Z3991,(R Z6012 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6156 u71 71) u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1440 96),(R Z7819 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2864,Z4211⟩,⟨⟨Z545,(R (R Z6716 u70 70) u77 77),Z545,Z545⟩,(R u96 Z1650 96),Z3222,Z4733⟩,⟨⟨Z936,(R (R (R Z7056 u21 21) u71 71) u85 85),Z936,Z936⟩,(R (R Z2109 u9 9) u57 57),Z3489,(R Z5203 u109 109)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7506 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2362 48),Z3769,Z5692⟩⟩,⟨⟨⟨Z186,(R (R Z6355 u21 21) u85 85),Z186,Z186⟩,(R (R (R Z1518 u77 77) u85 85) u125 125),(R (R Z2993 u114 114) u121 121),Z4355⟩,⟨⟨Z622,Z6796,Z622,Z622⟩,(R (R (R Z1760 u66 66) u97 97) u102 102),(R u112 (R u96 Z3300 96) 112),Z4924⟩,⟨⟨Z1015,(R (R (R (R Z7113 u21 21) u71 71) u85 85) u118 118),Z1015,Z1015⟩,Z2183,Z3559,Z5264⟩,⟨⟨(R Z1328 u10 10),(R (R Z7576 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u48 Z2457 48),Z3847,(R Z5760 u102 102)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6468 u21 21) u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1560 96),(R (R Z3049 u115 115) u121 121),Z4457⟩,⟨⟨Z741,Z6867,Z741,Z741⟩,Z1834,Z3331,(R Z5064 u102 102)⟩,⟨⟨Z1041,(R (R Z7336 u21 21) u85 85),Z1041,Z1041⟩,Z2232,Z3632,Z5381⟩,⟨⟨Z1362,(R (R (R Z7647 u21 21) u85 85) u118 118),Z1362,Z1362⟩,(R u112 Z2484 112),Z3874,(R Z5864 u109 109)⟩⟩,⟨⟨⟨(R u74 Z498 74),Z6548,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1604 96),Z3108,(R Z4619 u102 102)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6972 u21 21) u70 70) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1950,Z3427,(R Z5143 u109 109)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R (R Z7429 u21 21) u77 77) u85 85) u118 118),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,(R u112 Z2269 112),Z3701,Z5540⟩,⟨⟨Z1405,(R (R (R Z7672 u21 21) u85 85) u125 125),Z1405,Z1405⟩,(R (R Z2676 u114 114) u115 115),Z4035,(R Z6046 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6246 u21 21) u85 85),Z141,Z141⟩,⟨(R u96 Z1450 96),(R Z7825 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2890 u118 118) u119 119),Z4247⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6721 u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u96 Z1654 96),Z3233,Z4767⟩,⟨⟨Z967,(R Z7085 u71 71),Z967,Z967⟩,Z2136,Z3498,Z5224⟩,⟨⟨Z1255,(R (R Z7510 u21 21) u85 85),Z1255,Z1255⟩,(R u112 Z2387 112),Z3793,Z5707⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6402 u21 21) u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1531 32),Z3005,Z4367⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6818 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1765,Z3317,Z4935⟩,⟨⟨Z1019,(R (R Z7133 u71 71) u119 119),Z1019,Z1019⟩,Z2205,Z3566,(R Z5272 u109 109)⟩,⟨⟨(R u74 Z1336 74),(R (R Z7633 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2471 48),Z3855,(R Z5801 u102 102)⟩⟩,⟨⟨⟨Z359,(R (R (R Z6477 u21 21) u85 85) u119 119),Z359,Z359⟩,(R u32 Z1575 32),Z3054,Z4509⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R (R Z6891 u70 70) u71 71),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,Z1847,Z3339,Z5069⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R (R Z7340 u21 21) u85 85),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,Z2238,Z3642,Z5453⟩,⟨⟨Z1380,(R (R Z7653 u21 21) u85 85),Z1380,Z1380⟩,Z2628,Z3879,Z5872⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6636 u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1608 96),(R (R Z3130 u53 53) u57 57),Z4685⟩,⟨⟨Z883,(R (R (R (R Z6977 u21 21) u70 70) u85 85) u118 118),Z883,Z883⟩,(R u48 Z2044 48),Z3434,Z5147⟩,⟨⟨(R u32 Z1210 32),(R Z7434 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2280 112),Z3708,Z5586⟩,⟨⟨Z1409,(R (R Z7676 u21 21) u85 85),Z1409,Z1409⟩,Z2748,Z4047,(R (R (R Z6054 u21 21) u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6288,Z160,Z160⟩,⟨(R u96 Z1457 96),(R (R Z7851 u119 119) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2959,(R Z4279 u102 102)⟩,⟨⟨Z573,(R Z6734 u71 71),Z573,Z573⟩,(R u96 Z1658 96),(R (R Z3258 u119 119) u125 125),(R Z4854 u109 109)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7094 u71 71) u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u74 Z2166 74),Z3505,Z5247⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7553 u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u48 Z2404 48),Z3821,(R Z5733 u109 109)⟩⟩,⟨⟨⟨Z263,Z6444,Z263,Z263⟩,(R u96 Z1546 96),(R (R Z3023 u51 51) u57 57),(R Z4391 u103 103)⟩,⟨⟨(R u74 Z716 74),(R (R Z6823 u21 21) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,(R (R (R Z1812 u97 97) u103 103) u115 115),Z3321,Z5039⟩,⟨⟨Z1025,(R (R Z7154 u71 71) u119 119),Z1025,Z1025⟩,Z2223,Z3613,(R Z5303 u109 109)⟩,⟨⟨(R u74 Z1343 74),(R (R (R Z7638 u21 21) u85 85) u118 118),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2475 112),Z3861,(R Z5815 u102 102)⟩⟩,⟨⟨⟨Z378,(R (R Z6485 u21 21) u85 85),Z378,Z378⟩,(R u32 Z1579 32),Z3077,Z4537⟩,⟨⟨Z777,(R (R (R Z6947 u21 21) u70 70) u85 85),Z777,Z777⟩,Z1856,Z3359,Z5077⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z7360,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,(R u48 Z2243 48),Z3649,(R Z5499 u109 109)⟩,⟨⟨Z1395,(R (R Z7657 u21 21) u85 85),Z1395,Z1395⟩,Z2648,Z3885,(R Z5956 u70 70)⟩⟩,⟨⟨⟨Z512,Z6668,Z512,Z512⟩,(R u32 Z1642 32),Z3176,Z4715⟩,⟨⟨(R Z906 u50 50),(R (R (R (R Z6981 u21 21) u70 70) u85 85) u125 125),(R Z906 u50 50),(R Z906 u50 50)⟩,(R u48 Z2050 48),Z3445,(R Z5173 u109 109)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7449 u77 77) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2314,Z3759,Z5649⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7682 u21 21) u85 85) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2795,Z4107,(R (R Z6084 u70 70) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z6132 u71 71),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u32 Z1430 32),(R Z7693 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2813 u51 51) u53 53),Z4195⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6698 u119 119) u125 125),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1647 96),(R (R Z3208 u118 118) u125 125),Z4727⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7020 u70 70),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2084,Z3456,Z5189⟩,⟨⟨(R u96 Z1238 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2352 48),Z3764,Z5662⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6340 u77 77),(R Z165 u3 3),(R Z165 u3 3)⟩,(R (R Z1514 u85 85) u125 125),Z2985,(R Z4335 u102 102)⟩,⟨⟨(R u74 Z594 74),(R Z6779 u77 77),(R u74 Z594 74),(R u74 Z594 74)⟩,(R Z1735 u50 50),(R u48 (R u32 Z3280 32) 48),Z4910⟩,⟨⟨Z1005,(R (R (R Z7109 u21 21) u71 71) u85 85),Z1005,Z1005⟩,(R u74 Z2180 74),Z3533,Z5261⟩,⟨⟨Z1312,(R (R Z7571 u21 21) u85 85),Z1312,Z1312⟩,(R u112 Z2433 112),Z3831,(R Z5746 u109 109)⟩⟩,⟨⟨⟨Z310,(R (R Z6457 u21 21) u85 85),Z310,Z310⟩,(R u96 Z1557 96),Z3044,Z4415⟩,⟨⟨Z737,Z6863,Z737,Z737⟩,Z1821,Z3326,Z5058⟩,⟨⟨Z1038,(R (R Z7332 u21 21) u85 85),Z1038,Z1038⟩,Z2229,Z3618,Z5312⟩,⟨⟨(R u74 Z1353 74),(R (R Z7643 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2481 112),Z3868,Z5852⟩⟩,⟨⟨⟨(R Z404 u71 71),Z6512,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u96 Z1601 96),Z3101,(R Z4607 u102 102)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6960 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1868,Z3394,Z5127⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R (R Z7423 u21 21) u77 77) u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u48 Z2259 48),Z3677,Z5531⟩,⟨⟨Z1402,(R (R (R Z7669 u21 21) u85 85) u119 119),Z1402,Z1402⟩,Z2673,Z3995,(R Z6026 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6160 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1444 96),Z7821,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2865,(R Z4219 u102 102)⟩,⟨⟨Z548,(R Z6717 u70 70),Z548,Z548⟩,(R u96 Z1651 96),Z3224,Z4751⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7068 u71 71) u77 77),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3493,Z5211⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2363 48),Z3771,Z5697⟩⟩,⟨⟨⟨Z187,Z6380,Z187,Z187⟩,(R u32 Z1521 32),(R (R Z2994 u114 114) u121 121),Z4357⟩,⟨⟨Z628,Z6799,Z628,Z628⟩,(R (R (R (R Z1761 u66 66) u97 97) u102 102) u114 114),(R u112 (R u96 Z3306 96) 112),Z4926⟩,⟨⟨Z1016,(R (R (R Z7115 u21 21) u71 71) u85 85),Z1016,Z1016⟩,Z2189,Z3560,Z5265⟩,⟨⟨(R Z1331 u10 10),(R (R (R Z7577 u21 21) u85 85) u125 125),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u48 Z2461 48),Z3850,Z5785⟩⟩,⟨⟨⟨Z354,(R (R Z6469 u21 21) u85 85),Z354,Z354⟩,(R u96 Z1561 96),(R Z3050 u115 115),Z4471⟩,⟨⟨Z742,(R Z6868 u125 125),Z742,Z742⟩,Z1843,Z3333,Z5066⟩,⟨⟨Z1095,(R (R Z7337 u21 21) u85 85),Z1095,Z1095⟩,Z2233,Z3633,(R Z5389 u102 102)⟩,⟨⟨Z1374,(R (R (R Z7648 u21 21) u85 85) u119 119),Z1374,Z1374⟩,(R u112 Z2485 112),Z3875,(R Z5865 u109 109)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6552 u118 118),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1605 96),Z3109,(R Z4647 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1996,Z3428,Z5144⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,(R u112 Z2273 112),Z3703,Z5541⟩,⟨⟨Z1406,(R (R (R Z7673 u21 21) u85 85) u118 118),Z1406,Z1406⟩,(R (R Z2677 u114 114) u115 115),Z4039,(R Z6048 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z152,Z6272,Z152,Z152⟩,⟨(R u96 Z1451 96),(R (R Z7826 u118 118) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2892 u118 118),Z4249⟩,⟨⟨(R Z563 u67 67),(R Z6724 u70 70),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u96 Z1655 96),Z3234,Z4773⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7088 u71 71),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2144,Z3500,(R Z5230 u109 109)⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z7511 u21 21) u85 85) u125 125),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u112 Z2390 112),Z3794,(R Z5712 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6404 u21 21) u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1532 32),Z3006,Z4379⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6819 u21 21) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1788 u3 3) u51 51),Z3318,Z4940⟩,⟨⟨Z1021,(R (R Z7136 u71 71) u125 125),Z1021,Z1021⟩,Z2209,Z3569,(R (R Z5280 u102 102) u109 109)⟩,⟨⟨(R u74 Z1339 74),(R (R Z7634 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 Z2472 112),Z3856,(R (R Z5807 u102 102) u109 109)⟩⟩,⟨⟨⟨Z360,(R (R (R Z6480 u21 21) u85 85) u119 119),Z360,Z360⟩,(R u32 Z1576 32),Z3055,Z4511⟩,⟨⟨(R Z773 u77 77),(R (R (R Z6920 u21 21) u70 70) u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,Z1848,Z3351,Z5070⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7341 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2239,Z3644,(R Z5459 u109 109)⟩,⟨⟨Z1381,(R (R Z7654 u21 21) u85 85),Z1381,Z1381⟩,Z2645,Z3880,Z5930⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6656 u118 118),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u32 Z1628 32),(R (R Z3131 u53 53) u57 57),Z4689⟩,⟨⟨Z897,(R (R (R (R Z6978 u21 21) u70 70) u85 85) u119 119),Z897,Z897⟩,(R u48 Z2045 48),Z3436,(R Z5152 u109 109)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7440 u77 77) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2281 112),Z3739,Z5597⟩,⟨⟨Z1410,(R (R (R Z7677 u21 21) u85 85) u125 125),Z1410,Z1410⟩,Z2749,Z4067,(R Z6060 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6301 u21 21) u77 77) u85 85),Z161,Z161⟩,Z1466,Z2962,Z4297⟩,⟨⟨(R Z588 u10 10),(R Z6741 u71 71),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3260 u125 125),(R Z4875 u102 102)⟩,⟨⟨Z989,(R (R (R Z7095 u21 21) u71 71) u85 85),Z989,Z989⟩,Z2167,Z3506,(R Z5253 u109 109)⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7562 u119 119),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u48 Z2405 48),Z3823,(R Z5738 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z6449 u21 21) u85 85),Z267,Z267⟩,(R u96 Z1547 96),(R (R Z3025 u51 51) u57 57),(R Z4403 u109 109)⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R (R Z6824 u21 21) u85 85) u118 118),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3322,Z5044⟩,⟨⟨Z1027,(R Z7156 u71 71),Z1027,Z1027⟩,Z2224,Z3614,(R Z5304 u109 109)⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z7639 u21 21) u85 85) u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2476 112),Z3862,(R Z5816 u102 102)⟩⟩,⟨⟨⟨Z379,(R (R Z6488 u21 21) u85 85),Z379,Z379⟩,(R u32 Z1580 32),Z3078,Z4539⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6949 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1858,Z3372,(R Z5083 u109 109)⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R Z7361 u125 125),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u48 Z2248 48),Z3651,(R Z5501 u109 109)⟩,⟨⟨Z1397,(R (R Z7658 u21 21) u85 85),Z1397,Z1397⟩,(R (R Z2651 u50 50) u51 51),Z3886,(R (R Z5981 u21 21) u85 85)⟩⟩,⟨⟨⟨Z518,(R Z6670 u125 125),Z518,Z518⟩,(R u96 Z1643 96),Z3181,Z4717⟩,⟨⟨(R Z907 u50 50),(R Z6992 u70 70),(R Z907 u50 50),(R Z907 u50 50)⟩,(R u112 Z2073 112),Z3446,(R Z5183 u109 109)⟩,⟨⟨(R u96 Z1229 96),(R Z7450 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2319 u37 37),Z3760,Z5652⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2796,Z4109,(R Z6092 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6144 u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1431 32),Z7695,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2840,Z4199⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6710 u125 125),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1648 96),(R Z3210 u118 118),Z4729⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7021 u70 70) u125 125),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R (R Z2107 u9 9) u57 57),Z3462,Z5192⟩,⟨⟨(R u96 Z1241 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2360 48),Z3765,Z5671⟩⟩,⟨⟨⟨Z184,(R (R Z6353 u21 21) u85 85),Z184,Z184⟩,(R (R (R Z1516 u77 77) u85 85) u125 125),Z2988,(R Z4339 u103 103)⟩,⟨⟨Z616,(R (R (R Z6781 u21 21) u77 77) u85 85),Z616,Z616⟩,(R Z1736 u50 50),(R u48 (R u32 Z3283 32) 48),(R Z4916 u109 109)⟩,⟨⟨Z1010,(R (R (R Z7111 u21 21) u71 71) u85 85),Z1010,Z1010⟩,(R u74 Z2181 74),Z3540,Z5262⟩,⟨⟨Z1316,(R (R Z7572 u21 21) u85 85),Z1316,Z1316⟩,(R u112 Z2434 112),Z3832,Z5748⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6460 u21 21) u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1558 96),(R (R Z3046 u115 115) u121 121),Z4419⟩,⟨⟨Z738,(R Z6864 u118 118),Z738,Z738⟩,Z1822,Z3327,Z5060⟩,⟨⟨Z1039,(R (R Z7333 u21 21) u85 85),Z1039,Z1039⟩,Z2230,Z3619,Z5362⟩,⟨⟨Z1355,(R (R Z7645 u21 21) u85 85),Z1355,Z1355⟩,(R u112 Z2482 112),Z3869,Z5859⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z6516 u118 118),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u96 Z1602 96),Z3103,(R Z4611 u102 102)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6964 u70 70),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1870,Z3397,(R Z5133 u109 109)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z7424 u21 21) u77 77) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2260 48),Z3697,Z5536⟩,⟨⟨Z1403,(R (R Z7670 u21 21) u85 85),Z1403,Z1403⟩,Z2674,(R Z4015 u102 102),(R Z6040 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6164 u71 71),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1445 96),(R Z7822 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2866,(R Z4223 u103 103)⟩,⟨⟨Z557,(R (R (R Z6719 u21 21) u70 70) u85 85),Z557,Z557⟩,(R u96 Z1652 96),Z3228,Z4757⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R (R (R (R Z2134 u73 73) u97 97) u109 109) u121 121),Z3495,(R Z5217 u109 109)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2364 48),Z3773,Z5704⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6384 u118 118),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1522 32),(R (R Z2996 u114 114) u121 121),Z4359⟩,⟨⟨Z634,(R (R Z6806 u21 21) u85 85),Z634,Z634⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u112 (R u96 Z3309 96) 112),(R Z4932 u109 109)⟩,⟨⟨Z1017,(R (R (R Z7116 u21 21) u71 71) u85 85),Z1017,Z1017⟩,Z2203,Z3561,Z5266⟩,⟨⟨(R Z1333 u10 10),Z7578,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2466 48),Z3852,Z5787⟩⟩,⟨⟨⟨Z356,(R (R (R Z6473 u21 21) u85 85) u118 118),Z356,Z356⟩,(R u32 Z1573 32),(R (R Z3051 u115 115) u121 121),Z4489⟩,⟨⟨Z749,(R (R Z6887 u70 70) u71 71),Z749,Z749⟩,Z1845,Z3335,Z5067⟩,⟨⟨Z1114,(R (R (R Z7338 u21 21) u85 85) u118 118),Z1114,Z1114⟩,Z2235,Z3639,Z5414⟩,⟨⟨Z1375,(R (R Z7650 u21 21) u85 85),Z1375,Z1375⟩,(R u112 Z2487 112),Z3877,Z5870⟩⟩,⟨⟨⟨(R u74 Z504 74),Z6580,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1606 96),Z3115,Z4649⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u48 Z2035 48),Z3430,Z5145⟩,⟨⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z7431 u21 21) u77 77) u85 85),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,(R u112 Z2274 112),Z3704,(R Z5564 u103 103)⟩,⟨⟨Z1407,(R (R (R Z7674 u21 21) u85 85) u119 119),Z1407,Z1407⟩,(R (R Z2678 u114 114) u115 115),Z4043,(R Z6052 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6276 u118 118),Z158,Z158⟩,⟨(R u96 Z1452 96),(R Z7828 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2946,Z4255⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6729 u70 70),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u96 Z1656 96),Z3235,(R Z4779 u109 109)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7090 u71 71) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z2162 u10 10),Z3501,Z5236⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7527 u119 119),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u48 Z2402 48),Z3799,(R (R Z5720 u102 102) u109 109)⟩⟩,⟨⟨⟨Z261,Z6428,Z261,Z261⟩,(R u32 Z1534 32),Z3009,Z4383⟩,⟨⟨(R Z694 u10 10),(R (R Z6820 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R Z1789 u3 3) u51 51),Z3319,Z5001⟩,⟨⟨Z1022,(R Z7152 u71 71),Z1022,Z1022⟩,Z2217,Z3572,(R Z5293 u109 109)⟩,⟨⟨(R u74 Z1341 74),(R (R Z7636 u21 21) u85 85),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2473 112),Z3859,(R (R Z5809 u102 102) u109 109)⟩⟩,⟨⟨⟨Z366,(R (R Z6481 u21 21) u85 85),Z366,Z366⟩,(R u32 Z1577 32),Z3061,(R Z4523 u103 103)⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6922 u70 70),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,Z1851,Z3352,Z5071⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z7342 u21 21) u85 85) u125 125),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,Z2240,Z3645,(R (R Z5476 u102 102) u109 109)⟩,⟨⟨Z1388,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1388,Z1388⟩,Z2646,Z3881,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6660 u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u32 Z1629 32),Z3163,(R Z4695 u109 109)⟩,⟨⟨Z904,(R (R (R Z6979 u21 21) u70 70) u85 85),Z904,Z904⟩,(R u48 Z2047 48),Z3437,(R (R Z5160 u102 102) u109 109)⟩,⟨⟨(R u32 Z1218 32),(R (R Z7443 u77 77) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2285 112),Z3756,(R Z5603 u109 109)⟩,⟨⟨Z1411,(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119),Z1411,Z1411⟩,Z2750,Z4073,(R Z6064 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1485,(R (R Z2968 u50 50) u57 57),Z4309⟩,⟨⟨Z590,Z6765,Z590,Z590⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3261 u119 119) u125 125),Z4900⟩,⟨⟨Z992,(R Z7100 u71 71),Z992,Z992⟩,(R u74 Z2169 74),Z3510,Z5258⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R Z7567 u21 21) u85 85),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u48 Z2407 48),Z3828,(R Z5743 u109 109)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6450 u21 21) u85 85),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 Z1548 96),Z3031,Z4407⟩,⟨⟨Z724,(R (R Z6826 u21 21) u85 85),Z724,Z724⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3323,(R Z5048 u109 109)⟩,⟨⟨Z1031,(R (R Z7157 u71 71) u125 125),Z1031,Z1031⟩,Z2225,Z3615,(R Z5305 u109 109)⟩,⟨⟨Z1348,(R (R Z7640 u21 21) u85 85),Z1348,Z1348⟩,(R u112 Z2478 112),Z3863,(R Z5833 u103 103)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),(R (R (R Z6489 u21 21) u85 85) u125 125),(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,(R u32 Z1582 32),Z3080,Z4541⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6952 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1860,Z3382,(R Z5097 u109 109)⟩,⟨⟨Z1148,(R (R (R Z7399 u21 21) u77 77) u85 85),Z1148,Z1148⟩,(R u48 Z2249 48),Z3654,Z5505⟩,⟨⟨Z1398,(R (R (R Z7659 u21 21) u85 85) u125 125),Z1398,Z1398⟩,(R (R Z2652 u50 50) u51 51),Z3983,(R (R Z5984 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R Z6680 u118 118),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1644 96),Z3182,Z4719⟩,⟨⟨(R Z908 u50 50),(R Z7016 u70 70),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u112 Z2074 112),Z3447,(R Z5184 u109 109)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7452 u77 77) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2349 48),Z3761,Z5657⟩,⟨⟨(R u32 Z1420 32),(R (R (R (R Z7684 u21 21) u85 85) u119 119) u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2797,Z4111,(R Z6108 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6148 u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1432 32),(R Z7696 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2841,Z4205⟩,⟨⟨Z544,(R Z6715 u70 70),Z544,Z544⟩,(R u96 Z1649 96),Z3211,Z4731⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7054 u71 71),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z2108 u9 9) u57 57),Z3488,Z5197⟩,⟨⟨(R u96 Z1242 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2361 48),Z3767,(R Z5679 u102 102)⟩⟩,⟨⟨⟨Z185,(R (R Z6354 u21 21) u85 85),Z185,Z185⟩,(R (R (R Z1517 u77 77) u85 85) u125 125),Z2991,Z4353⟩,⟨⟨Z621,(R (R Z6794 u21 21) u85 85),Z621,Z621⟩,(R Z1737 u50 50),(R u48 (R u32 Z3284 32) 48),Z4918⟩,⟨⟨Z1014,(R (R (R Z7112 u21 21) u71 71) u85 85),Z1014,Z1014⟩,(R u74 Z2182 74),Z3555,(R Z5263 u109 109)⟩,⟨⟨Z1325,(R (R (R Z7574 u21 21) u85 85) u119 119),Z1325,Z1325⟩,(R u112 Z2437 112),Z3842,Z5749⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6465 u21 21) u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1559 96),(R (R Z3047 u115 115) u121 121),Z4445⟩,⟨⟨Z740,(R Z6865 u119 119),Z740,Z740⟩,Z1828,Z3328,Z5062⟩,⟨⟨Z1040,(R (R Z7334 u21 21) u85 85),Z1040,Z1040⟩,Z2231,Z3620,(R Z5368 u109 109)⟩,⟨⟨Z1360,(R (R Z7646 u21 21) u85 85),Z1360,Z1360⟩,(R u112 Z2483 112),Z3870,Z5862⟩⟩,⟨⟨⟨(R u74 Z497 74),Z6528,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1603 96),Z3104,(R Z4615 u102 102)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6971 u21 21) u70 70) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1943,Z3424,Z5138⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z7427 u21 21) u77 77) u85 85),(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,(R u48 Z2261 48),Z3699,(R Z5537 u109 109)⟩,⟨⟨Z1404,(R (R Z7671 u21 21) u85 85),Z1404,Z1404⟩,(R (R Z2675 u114 114) u115 115),Z4033,(R (R Z6044 u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6245 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1446 96),(R (R Z7823 u118 118) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2887 u118 118) u119 119),Z4241⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6720 u70 70),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u96 Z1653 96),Z3229,(R Z4763 u109 109)⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z7083 u21 21) u71 71) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R (R (R (R Z2135 u73 73) u97 97) u109 109) u121 121),Z3496,Z5223⟩,⟨⟨Z1254,(R (R Z7509 u21 21) u85 85),Z1254,Z1254⟩,(R u112 Z2386 112),Z3774,Z5706⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6401 u21 21) u85 85),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1523 32),Z2999,Z4363⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6811,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R (R (R Z1763 u66 66) u97 97) u102 102) u114 114),(R u112 (R u96 Z3310 96) 112),Z4934⟩,⟨⟨Z1018,(R (R (R (R Z7117 u21 21) u71 71) u85 85) u125 125),Z1018,Z1018⟩,Z2204,Z3563,Z5267⟩,⟨⟨Z1335,Z7595,Z1335,Z1335⟩,(R u48 Z2467 48),Z3854,Z5788⟩⟩,⟨⟨⟨Z357,(R (R (R Z6476 u21 21) u85 85) u118 118),Z357,Z357⟩,(R u32 Z1574 32),Z3052,Z4501⟩,⟨⟨(R (R Z771 u71 71) u77 77),(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85),(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,Z1846,Z3337,(R Z5068 u109 109)⟩,⟨⟨Z1121,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1121,Z1121⟩,Z2236,Z3641,Z5417⟩,⟨⟨Z1376,(R (R (R Z7651 u21 21) u85 85) u125 125),Z1376,Z1376⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3878,Z5871⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6584 u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1607 96),Z3121,Z4681⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z6976 u21 21) u70 70) u85 85),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u48 Z2039 48),Z3433,Z5146⟩,⟨⟨Z1201,(R (R (R Z7432 u21 21) u77 77) u85 85),Z1201,Z1201⟩,(R u112 Z2275 112),Z3706,Z5582⟩,⟨⟨Z1408,(R (R Z7675 u21 21) u85 85),Z1408,Z1408⟩,(R Z2679 u115 115),Z4045,(R (R (R Z6053 u21 21) u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6284,Z159,Z159⟩,⟨(R u96 Z1456 96),(R (R Z7829 u119 119) u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2958,Z4259⟩,⟨⟨Z565,(R (R Z6730 u70 70) u125 125),Z565,Z565⟩,(R u96 Z1657 96),Z3236,Z4848⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7093 u71 71),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2164,Z3503,(R Z5242 u109 109)⟩,⟨⟨Z1281,(R Z7548 u119 119),Z1281,Z1281⟩,(R u48 Z2403 48),Z3820,(R (R Z5727 u103 103) u109 109)⟩⟩,⟨⟨⟨Z262,(R Z6432 u118 118),Z262,Z262⟩,(R u32 Z1535 32),Z3018,(R Z4387 u102 102)⟩,⟨⟨(R Z697 u10 10),(R (R Z6822 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R Z1791 u3 3) u51 51),Z3320,(R Z5007 u109 109)⟩,⟨⟨Z1023,(R (R Z7153 u71 71) u118 118),Z1023,Z1023⟩,Z2219,Z3595,(R Z5298 u109 109)⟩,⟨⟨Z1342,(R (R Z7637 u21 21) u85 85),Z1342,Z1342⟩,(R u112 Z2474 112),Z3860,(R Z5813 u102 102)⟩⟩,⟨⟨⟨Z377,(R (R Z6484 u21 21) u85 85),Z377,Z377⟩,(R u32 Z1578 32),Z3075,Z4529⟩,⟨⟨(R Z775 u71 71),(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85),(R Z775 u71 71),(R Z775 u71 71)⟩,Z1854,Z3357,Z5072⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z7358 u119 119),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2241,Z3647,(R Z5480 u102 102)⟩,⟨⟨Z1390,(R (R (R Z7656 u21 21) u85 85) u119 119),Z1390,Z1390⟩,Z2647,Z3882,(R Z5951 u125 125)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6664,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u32 Z1636 32),Z3175,Z4709⟩,⟨⟨(R Z905 u50 50),(R (R (R Z6980 u21 21) u70 70) u85 85),(R Z905 u50 50),(R Z905 u50 50)⟩,(R u48 Z2048 48),Z3439,(R Z5164 u102 102)⟩,⟨⟨(R u32 Z1219 32),(R Z7447 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2287 112),Z3758,(R Z5624 u102 102)⟩,⟨⟨Z1412,(R (R (R (R Z7681 u21 21) u85 85) u118 118) u125 125),Z1412,Z1412⟩,Z2754,Z4105,(R Z6080 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R (R (R Z6304 u21 21) u77 77) u85 85),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1490 u21 21),(R (R Z2971 u50 50) u57 57),Z4311⟩,⟨⟨(R Z591 u10 10),(R (R Z6767 u21 21) u85 85),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u49 (R u1 Z1679 1) 49),Z3264,Z4903⟩,⟨⟨Z993,(R (R (R Z7107 u21 21) u71 71) u85 85),Z993,Z993⟩,(R u74 Z2171 74),Z3512,(R Z5259 u102 102)⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z7568 u21 21) u85 85),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u48 Z2408 48),Z3829,(R Z5744 u109 109)⟩⟩,⟨⟨⟨Z308,(R (R Z6452 u21 21) u85 85),Z308,Z308⟩,(R u96 Z1549 96),Z3032,Z4409⟩,⟨⟨Z735,(R (R Z6827 u21 21) u85 85),Z735,Z735⟩,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3324,Z5053⟩,⟨⟨Z1036,(R (R Z7308 u21 21) u85 85),Z1036,Z1036⟩,Z2226,Z3616,(R Z5306 u109 109)⟩,⟨⟨(R u74 Z1349 74),(R (R Z7641 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2479 112),Z3864,(R Z5837 u103 103)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R (R (R Z6492 u21 21) u85 85) u125 125),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,(R u96 Z1599 96),Z3099,Z4547⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6955 u70 70) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1865,Z3384,Z5104⟩,⟨⟨Z1167,(R (R (R Z7411 u21 21) u77 77) u85 85),Z1167,Z1167⟩,(R u48 Z2254 48),Z3656,Z5508⟩,⟨⟨Z1400,(R (R Z7667 u21 21) u85 85),Z1400,Z1400⟩,Z2671,Z3987,Z6008⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R Z6684 u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1645 96),(R (R Z3205 u118 118) u125 125),Z4721⟩,⟨⟨Z920,(R (R Z7017 u70 70) u118 118),Z920,Z920⟩,(R u112 Z2076 112),Z3452,(R Z5185 u109 109)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2350 48),Z3762,(R Z5658 u109 109)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2807,Z4117,(R (R (R Z6121 u21 21) u71 71) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15698 ok15698)
