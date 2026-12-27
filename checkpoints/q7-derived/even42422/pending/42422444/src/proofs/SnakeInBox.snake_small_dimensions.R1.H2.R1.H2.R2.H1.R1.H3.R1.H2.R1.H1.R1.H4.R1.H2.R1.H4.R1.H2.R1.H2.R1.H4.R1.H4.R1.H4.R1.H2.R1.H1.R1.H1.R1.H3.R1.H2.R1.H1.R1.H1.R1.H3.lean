import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s12814 : Store4 := (node (node (node (node (node (lf 1155209) (lf 64327135158341) (lf 3342691) (lf 1071946878650204196)) (node (lf 8191210140627843104910) (lf 14967070935) (lf 6051198663690790535176) (lf 1098993765584617542)) (node (lf 16174686381) (lf 9445818464106941382832) (lf 738667309400621068) (lf 16174686381)) (node (lf 1613893) (lf 1056895) (lf 765693305211404308) (lf 1613893))) (node (node (lf 581647) (lf 47834326425623) (lf 3219847) (lf 1044942872669356070)) (node (lf 1324087980348211239) (lf 2900074) (lf 738665109035188232) (lf 1324087980348211239)) (node (lf 1499191) (lf 9298276040563618513076) (lf 945832893065248780) (lf 1499191)) (node (lf 58829979623499) (lf 3244315) (lf 90164651393046) (lf 58829979623499))) (node (node (lf 918828892453732493) (lf 14564368537) (lf 7822338307344378200092) (lf 1098993765584617510)) (node (lf 11678351531) (lf 132506789159081) (lf 74771488718856) (lf 11678351531)) (node (lf 94905178124558541550600218) (lf 9445854497302812229816) (lf 882783596853903374) (lf 94905178124558541550600218)) (node (lf 61028197556295) (lf 3227955) (lf 1071964470836232214) (lf 61028197556295))) (node (node (lf 3691241495) (lf 120410684874907) (lf 10805100566) (lf 1107978974740922410)) (node (lf 97318524510351) (lf 138554572898476) (lf 639588115450806284) (lf 97318524510351)) (node (lf 12684992669) (lf 1144052860663513274) (lf 81366410772500) (lf 12684992669)) (node (lf 14027432081) (lf 3293515) (lf 765696603746287642) (lf 14027432081)))) (node (node (node (lf 1220749) (lf 119311307530437) (lf 3285391) (lf 882798990016725030)) (node (lf 1319069) (lf 14967038159) (lf 7453151213295266594824) (lf 1108019656671526982)) (node (lf 168229171789875) (lf 16846348531) (lf 76970511876108) (lf 168229171789875)) (node (lf 178126521466949) (lf 2105597) (lf 945837291111596052) (lf 178126521466949))) (node (node (lf 1122313) (lf 135804653068499) (lf 3383707) (lf 1126007667169984550)) (node (lf 57727112241189) (lf 16443580645) (lf 9002749773083725561864) (lf 57727112241189)) (node (lf 65424633258023) (lf 1684412239320891446) (lf 1125976880844423180) (lf 65424633258023)) (node (lf 13826097355) (lf 3260709) (lf 107756703236118) (lf 13826097355))) (node (node (lf 113261375783055) (lf 67626072694859) (lf 9150512901047276126260) (lf 1108013059601661990)) (node (lf 24741897609229) (lf 7449960491) (lf 909801896486158344) (lf 24741897609229)) (node (lf 138001260044443) (lf 13946306041455445884986) (lf 1044913185855160334) (lf 138001260044443)) (node (lf 122609439694991) (lf 3391797) (lf 130849266253846) (lf 122609439694991))) (node (node (lf 1270064576834289691) (lf 6241869901) (lf 107756837699617) (lf 127550328717362)) (node (lf 131403384971407) (lf 13503584176538449985582) (lf 666609714020384780) (lf 131403384971407)) (node (lf 12819325087) (lf 2072701) (lf 7748371182666264117268) (lf 12819325087)) (node (lf 185823237144659) (lf 3277139) (lf 882795691481808932) (lf 185823237144659)))) (node (node (node (lf 1613973) (lf 117112149942421) (lf 3277173) (lf 111055640870950)) (node (lf 160531650773029) (lf 106390194915959185433296928) (lf 74769341005832) (lf 160531650773029)) (node (lf 64324987412517) (lf 2007157) (lf 1098955282677284876) (lf 64324987412517)) (node (lf 5839118407) (lf 3252619) (lf 1107966880113016852) (lf 5839118407))) (node (node (lf 24740957921293) (lf 135254830145746) (lf 7822338300747308433424) (lf 130849266253862)) (node (lf 1044936279962452104) (lf 1876165) (lf 909801896485896200) (lf 1044936279962452104)) (node (lf 3825655861) (lf 1144050661371822294) (lf 738668406630432782) (lf 3825655861)) (node (lf 42336231399437) (lf 3162411) (lf 127550328455190) (lf 42336231399437))) (node (node (lf 7674638256168252850316) (lf 121510733439179) (lf 7896161326730020814902) (lf 1126034055449444390)) (node (lf 11879686315) (lf 16980517093) (lf 1098953083654291464) (lf 11879686315)) (node (lf 4094124077) (lf 139105067229403) (lf 1125977980355788814) (lf 4094124077)) (node (lf 5436465225) (lf 3408193) (lf 1099009158747635734) (lf 5436465225))) (node (node (lf 119859250954395) (lf 14832853197) (lf 630578717172793352) (lf 909834881834991684)) (node (lf 3288719405) (lf 139654084812974) (lf 76968364261388) (lf 3288719405)) (node (lf 96718788214909369626001440) (lf 9445872513900345000124) (lf 909808493555662868) (lf 96718788214909369626001440)) (node (lf 133605361377491) (lf 3318163) (lf 1044925280483065892) (lf 133605361377491)))) (node (node (node (lf 319497) (lf 9002984002601856041108) (lf 3252619) (lf 135247849472038)) (node (lf 1026919682631073957) (lf 1810649) (lf 945830694041600008) (lf 1026919682631073957)) (node (lf 134702591025317) (lf 68727329169461) (lf 76970511974412) (lf 134702591025317)) (node (lf 57729259970569) (lf 3326221) (lf 84664945688598) (lf 57729259970569))) (node (node (lf 1207006484530069517) (lf 14564384969) (lf 6715425576528734748700) (lf 1071967769371164710)) (node (lf 1342130966160048171) (lf 1908841) (lf 1098953083654029320) (lf 1342130966160048171)) (node (lf 32439015923739) (lf 66528440393833) (lf 909805195020648462) (lf 32439015923739)) (node (lf 14832738507) (lf 3326251) (lf 137447141064726) (lf 14832738507))) (node (node (lf 1243039680132481045) (lf 138003676356819) (lf 81366410862612) (lf 9002893906963499352106)) (node (lf 11611185293) (lf 16980222125) (lf 8781596009781667708936) (lf 11611185293)) (node (lf 12685107381) (lf 140204578857147) (lf 1071934784022298638) (lf 12685107381)) (node (lf 14027448521) (lf 3342661) (lf 945840589646381082) (lf 14027448521))) (node (node (lf 6936696433977169445004) (lf 14832803997) (lf 639585916427550728) (lf 1107993268392083524)) (node (lf 11879702697) (lf 13577380161131920359472) (lf 1098955282677153804) (lf 11879702697)) (node (lf 1548473) (lf 9445881521099734106334) (lf 1098959680723795988) (lf 1548473)) (node (lf 133055538446547) (lf 3195235) (lf 765702101304426532) (lf 133055538446547))))) (node (node (node (node (lf 1220745) (lf 46734814781461) (lf 3178857) (lf 1098968476817080356)) (node (lf 270365) (lf 14967070927) (lf 666607514191822856) (lf 1099005860212703302)) (node (lf 16174686353) (lf 16577896691) (lf 9002749775282748817420) (lf 16174686353)) (node (lf 46734412161093) (lf 1056893) (lf 7748398204264028389396) (lf 46734412161093))) (node (node (lf 319511) (lf 65426781003799) (lf 3277179) (lf 1071964470836232230)) (node (lf 26940786663461) (lf 1990885) (lf 738665110377365512) (lf 26940786663461)) (node (lf 31339772796967) (lf 9150688575524852891828) (lf 1044912086343794700) (lf 31339772796967)) (node (lf 1486246156383649867) (lf 3391773) (lf 1071946878649925654) (lf 1486246156383649867))) (node (node (lf 43433863553039) (lf 16711884953) (lf 7896026205547059920926) (lf 1108000964973576230)) (node (lf 12483657899) (lf 1117024664621449416) (lf 1098953083654127624) (lf 12483657899)) (node (lf 103916399583387) (lf 9445854497302006923448) (lf 78070023503886) (lf 103916399583387)) (node (lf 131405666967755) (lf 3277107) (lf 111055641034774) (lf 131405666967755))) (node (node (lf 5838725143) (lf 138003407855771) (lf 17247551510) (lf 1125993373518839850)) (node (lf 131403519221931) (lf 138553767592108) (lf 666609712141336588) (lf 131403519221931)) (node (lf 16980091053) (lf 1144052860663316666) (lf 81368558256148) (lf 16980091053)) (node (lf 16174948553) (lf 3162451) (lf 84667093368858) (lf 16174948553)))) (node (node (node (lf 1351821) (lf 134704738771155) (lf 3457393) (lf 93463186325542)) (node (lf 1319057) (lf 17114587351) (lf 9002677715489687502856) (lf 1319057)) (node (lf 168229171806259) (lf 16577880275) (lf 945832893064986636) (lf 168229171806259)) (node (lf 1026937276964864197) (lf 2105593) (lf 909808493555925012) (lf 1026937276964864197))) (node (node (lf 4899151881) (lf 1108007568621101266) (lf 7822122127965194256400) (lf 111055641034790)) (node (lf 57727112224777) (lf 15638241477) (lf 74770146443272) (lf 57727112224777)) (node (lf 65424633258007) (lf 1684415537855774774) (lf 666610812726706190) (lf 65424633258007)) (node (lf 14631403723) (lf 3309861) (lf 4697931798) (lf 14631403723))) (node (node (lf 113261375897743) (lf 50033349713947) (lf 9298086853637220974644) (lf 1126027458379579430)) (node (lf 33538124898317) (lf 8255266891) (lf 945830694041993224) (lf 33538124898317)) (node (lf 1126004373065261210) (lf 13946297033705294348346) (lf 1071934784022036494) (lf 1126004373065261210)) (node (lf 131405532717199) (lf 3359035) (lf 134148203790358) (lf 131405532717199))) (node (node (lf 120409073885339) (lf 6241820701) (lf 107760797139012) (lf 130849266253874)) (node (lf 1071953480082866318) (lf 132507191861423) (lf 666609715362562060) (lf 1071953480082866318)) (node (lf 17114325179) (lf 14020102025499227422780) (lf 81367216209940) (lf 17114325179)) (node (lf 185823505580115) (lf 3293523) (lf 90164651409444) (lf 185823505580115)))) (node (node (node (lf 1613989) (lf 9003002018649834406084) (lf 3309941) (lf 115454224252966)) (node (lf 160532187643941) (lf 1827037) (lf 765686706262425608) (lf 160532187643941)) (node (lf 64324987412501) (lf 68727597867093) (lf 1107962482066243596) (lf 64324987412501)) (node (lf 1468220762757857351) (lf 3350935) (lf 1125981278890934292) (lf 1468220762757857351))) (node (node (lf 42333143965709) (lf 1777753) (lf 9371909838938003128336) (lf 134148203790374)) (node (lf 1044936280432255112) (lf 1876133) (lf 945830694041731080) (lf 1044936280432255112)) (node (lf 16711622839) (lf 1144050661371592886) (lf 78067875889166) (lf 16711622839)) (node (lf 114912724082885) (lf 3244331) (lf 130849265991702) (lf 114912724082885))) (node (node (lf 7674638256168252850312) (lf 138003542139091) (lf 9150539936938691559502) (lf 93463186391082)) (node (lf 11611234469) (lf 16175112365) (lf 1125974681821167624) (lf 11611234469)) (node (lf 4094009373) (lf 139105067229371) (lf 78070023602190) (lf 4094009373)) (node (lf 5436448841) (lf 3178821) (lf 1126030756914511894) (lf 5436448841))) (node (node (lf 119859250970779) (lf 16980353243) (lf 630578719320277000) (lf 945863679390826564)) (node (lf 3288703017) (lf 131957436039342) (lf 76969169567756) (lf 3288703017)) (node (lf 1564861) (lf 2089087) (lf 945837291111497748) (lf 1564861)) (node (lf 119861130461395) (lf 3408225) (lf 1071946878649942052) (lf 119861130461395)))) (node (node (node (lf 581641) (lf 9003002017000365523092) (lf 3277175) (lf 137447141163046)) (node (lf 3154452519) (lf 1810641) (lf 1125974681820774408) (lf 3154452519)) (node (lf 134702591025301) (lf 1675405039931916340) (lf 1098955282677383180) (lf 134702591025301)) (node (lf 128107668906181) (lf 3178773) (lf 84667093172246) (lf 128107668906181))) (node (node (lf 1207006484530167821) (lf 16711885015) (lf 7822230220953321111580) (lf 1098989367538040870)) (node (lf 1342130966965354539) (lf 66528037642313) (lf 1107960283042988040) (lf 1342130966965354539)) (node (lf 67623924949035) (lf 136905775554793) (lf 693632410490978318) (lf 67623924949035)) (node (lf 13758980237) (lf 3457325) (lf 93463186325526) (lf 13758980237))) (node (node (lf 1243039680132513813) (lf 138003676356811) (lf 81372517810196) (lf 1044928579018211370)) (node (lf 6936768500368374268044) (lf 138554573095116) (lf 9002956938666584981512) (lf 6936768500368374268044)) (node (lf 12685107357) (lf 140204578660539) (lf 1098956382189174798) (lf 12685107357)) (node (lf 16174948559) (lf 3293511) (lf 1044919782924927002) (lf 16174948559))) (node (node (lf 8117414157133615939732) (lf 14832738461) (lf 7453124191697502322696) (lf 945866977925742662)) (node (lf 11879702673) (lf 16175194345) (lf 693631313126834188) (lf 11879702673)) (node (lf 1548465) (lf 9445881521099734106302) (lf 1107966880112754708) (lf 1548465)) (node (lf 1744981) (lf 3228003) (lf 90164651507748) (lf 1744981))))) (node (node (node (node (lf 1351817) (lf 64327135158293) (lf 3211631) (lf 1107975676206039076)) (node (lf 270353) (lf 17114587355) (lf 666607514997129224) (lf 1099009158747635782)) (node (lf 32439284441139) (lf 16846332147) (lf 76969169698828) (lf 32439284441139)) (node (lf 178125984563269) (lf 1056881) (lf 9002776801278559600660) (lf 178125984563269))) (node (node (lf 581655) (lf 65426780905495) (lf 3416479) (lf 1098986069003108390)) (node (lf 31338833174565) (lf 1982692) (lf 7453223270889304653832) (lf 31338833174565)) (node (lf 34638307680295) (lf 9298262528114529304756) (lf 1071933684510670860) (lf 34638307680295)) (node (lf 1486246157188956235) (lf 3178789) (lf 93461307244566) (lf 1486246157188956235))) (node (node (lf 113811198713999) (lf 1794139) (lf 7822338316140471222316) (lf 1126015363751493670)) (node (lf 12483674283) (lf 8255299691) (lf 882780298453483528) (lf 12483674283)) (node (lf 138001394393259) (lf 9445854496202495295672) (lf 909805195020779534) (lf 138001394393259)) (node (lf 114912858300559) (lf 3309875) (lf 115454224416790) (lf 114912858300559))) (node (node (lf 5838921751) (lf 138003407790235) (lf 10805100582) (lf 9002956957358282653738)) (node (lf 105015105904783) (lf 13503584177088541573198) (lf 6051198665889813790732) (lf 105015105904783)) (node (lf 4228309039) (lf 1135045111048782010) (lf 738671705299648532) (lf 4228309039)) (node (lf 16174948497) (lf 3195219) (lf 1125984577425817626) (lf 16174948497)))) (node (node (node (lf 1613965) (lf 121510330785989) (lf 3482023) (lf 107756703334438)) (node (lf 1351717) (lf 17114587343) (lf 9076464691784659927048) (lf 1351717)) (node (lf 1482805) (lf 16846315731) (lf 1044912086343532556) (lf 1482805)) (node (lf 5302198343) (lf 2105585) (lf 1071938082557181972) (lf 5302198343))) (node (node (lf 40134926082057) (lf 135254427492562) (lf 7822194185559232315408) (lf 115454224416806)) (node (lf 128105521160357) (lf 15638241445) (lf 882780298319020040) (lf 128105521160357)) (node (lf 16510288055) (lf 136905775538359) (lf 666610813532012558) (lf 16510288055)) (node (lf 14631420107) (lf 3326245) (lf 111055640772630) (lf 14631420107))) (node (node (lf 1187857) (lf 67626072694811) (lf 7896161325630509187124) (lf 1126030756914511910)) (node (lf 11068316686594672508940) (lf 8255266859) (lf 1044909887320539144) (lf 11068316686594672508940)) (node (lf 1126003273486385306) (lf 140204713140467) (lf 1098956382188912654) (lf 1126003273486385306)) (node (lf 999913480378728590) (lf 3350935) (lf 135247849635862) (lf 999913480378728590))) (node (node (lf 120409073901723) (lf 8389369885) (lf 111055641034785) (lf 134148203790386)) (node (lf 1071961176731410574) (lf 140203773255855) (lf 9002677717688710758412) (lf 1071961176731410574)) (node (lf 12819226783) (lf 16980599029) (lf 882786895388786708) (lf 12819226783)) (node (lf 185823505596499) (lf 3342675) (lf 909817289648685092) (lf 185823505596499)))) (node (node (node (lf 122889) (lf 8117540287063797563540) (lf 3342709) (lf 127550328553510)) (node (lf 160532187676709) (lf 1827033) (lf 74771488489480) (lf 160532187676709)) (node (lf 64324987297813) (lf 68727597867061) (lf 1125976880844161036) (lf 64324987297813)) (node (lf 57729259987013) (lf 3482023) (lf 8781596016378737475604) (lf 57729259987013))) (node (node (lf 42334217707533) (lf 5973401673) (lf 7896026202248525037592) (lf 135247849635878)) (node (lf 1400875) (lf 16443547845) (lf 1044909887320277000) (lf 1400875)) (node (lf 9150418326558640242840) (lf 1144050111280234678) (lf 882783596853772302) (lf 9150418326558640242840)) (node (lf 14027432139) (lf 3260715) (lf 134148203528214) (lf 14027432139))) (node (node (lf 7674638256168252833928) (lf 121510733373595) (lf 9298113889528636407886) (lf 882798990151155754)) (node (lf 12684992683) (lf 16980418765) (lf 8560199052099731406856) (lf 12684992683)) (node (lf 8389107757) (lf 139105067032763) (lf 1098956382189010958) (lf 8389107757)) (node (lf 7583965201) (lf 3260741) (lf 882790193923670042) (lf 7583965201))) (node (node (lf 15944730714125) (lf 14832804045) (lf 8781280757807751200776) (lf 1071964470836248644)) (node (lf 7583703057) (lf 139654017433774) (lf 76970511745036) (lf 7583703057)) (node (lf 1564857) (lf 69827243729007) (lf 1044916484390043668) (lf 1564857)) (node (lf 133055269994707) (lf 3473761) (lf 1098968476816818212) (lf 133055269994707)))) (node (node (node (lf 188431) (lf 9003002018649834291348) (lf 3309943) (lf 107756837699622)) (node (lf 3691323431) (lf 1777873) (lf 693629114103578632) (lf 3691323431)) (node (lf 1098979476296204436) (lf 1675407238955171892) (lf 882782497476739084) (lf 1098979476296204436)) (node (lf 128107668906121) (lf 3293461) (lf 1071941381091704854) (lf 128107668906121))) (node (node (lf 112711552868493) (lf 14564384921) (lf 9150395794262824747036) (lf 1044950569250865190)) (node (lf 1342130966965370923) (lf 66527500509225) (lf 1125974681820905480) (lf 1342130966965370923)) (node (lf 67623924949019) (lf 136905775325369) (lf 738668406764765198) (lf 67623924949019)) (node (lf 8117504253868195217548) (lf 3162419) (lf 4698030102) (lf 8117504253868195217548))) (node (node (lf 14295474325) (lf 122610245001371) (lf 10804838422) (lf 1071950177185087530)) (node (lf 1433647) (lf 138554573095084) (lf 9076870015751124008968) (lf 1433647)) (node (lf 16980091067) (lf 138005018534075) (lf 1107963581578133518) (lf 16980091067)) (node (lf 14027448465) (lf 3162443) (lf 1107970178647638042) (lf 14027448465))) (node (node (lf 8117414157133615890572) (lf 6376087639) (lf 9224011622776840503304) (lf 1126010965704917062)) (node (lf 16174686383) (lf 16175194321) (lf 738667307253137420) (lf 16174686383)) (node (lf 1515697) (lf 9445881521099733975230) (lf 1125981278890672148) (lf 1515697)) (node (lf 48933972369477) (lf 3260771) (lf 909817289648947236) (lf 48933972369477))))) (node (node (node (node (lf 1613961) (lf 64327135043605) (lf 3244399) (lf 1125990074983956516)) (node (lf 1319071) (lf 14967070879) (lf 666607516339306504) (lf 1108016358136594502)) (node (lf 168228903354419) (lf 16443662547) (lf 882782497342275596) (lf 168228903354419)) (node (lf 178126521434181) (lf 2105599) (lf 81368558485524) (lf 178126521434181))) (node (node (lf 581671) (lf 135804250415315) (lf 3473789) (lf 1107993268392067110)) (node (lf 22542605918217) (lf 1908965) (lf 8781388844198808289288) (lf 22542605918217)) (node (lf 30239992635415) (lf 1684415537923154006) (lf 1098955282677547020) (lf 30239992635415)) (node (lf 1486246157188972619) (lf 3227941) (lf 3355754518) (lf 1486246157188972619))) (node (node (lf 113811198828687) (lf 67626341195859) (lf 7822347327737772490804) (lf 1099005860212703270)) (node (lf 1417261) (lf 7449960523) (lf 8781532959386884407304) (lf 1417261)) (node (lf 105015911211163) (lf 2056315) (lf 945833992576614414) (lf 105015911211163)) (node (lf 131406606491851) (lf 3326259) (lf 127550328717334) (lf 131406606491851))) (node (node (lf 1269787) (lf 8191345281055680184474) (lf 17247551526) (lf 107756837699634)) (node (lf 131404458746027) (lf 13503521126143666798638) (lf 666609713215078412) (lf 131404458746027)) (node (lf 12819325103) (lf 1144052310303523002) (lf 738671707447132180) (lf 12819325103)) (node (lf 1728595) (lf 3227987) (lf 90163309232164) (lf 1728595)))) (node (node (node (lf 1351829) (lf 134704470319301) (lf 3178869) (lf 4698030118)) (node (lf 29140078370853) (lf 14966972575) (lf 738665108095549448) (lf 29140078370853)) (node (lf 29140480991253) (lf 1126035163149394130) (lf 1071933684510408716) (lf 29140480991253)) (node (lf 5839069255) (lf 3187075) (lf 1098959680724058132) (lf 5839069255))) (node (node (lf 1155085) (lf 135254830153943) (lf 9150395787665754980368) (lf 127550328717350)) (node (lf 1044931881915941000) (lf 2007269) (lf 74771488620552) (lf 1044931881915941000)) (node (lf 16510337207) (lf 136905775308983) (lf 9002677718788222386190) (lf 16510337207)) (node (lf 1679437) (lf 3326247) (lf 115454224154646) (lf 1679437))) (node (node (lf 79724190736521) (lf 104576584825608357357895706) (lf 9150548929844295155764) (lf 1108019656671526950)) (node (lf 97318390292645) (lf 7181262891) (lf 1071931485487415304) (lf 97318390292645)) (node (lf 1126004372998013082) (lf 140204713140443) (lf 1107963581577871374) (lf 1126004372998013082)) (node (lf 1071978771065200782) (lf 3375425) (lf 137447141326870) (lf 1071978771065200782))) (node (node (lf 119857371906203) (lf 14832853205) (lf 111059332055110) (lf 137447141326898)) (node (lf 1071961176664260750) (lf 139654084813006) (lf 738667307118805004) (lf 1071961176664260750)) (node (lf 17114325167) (lf 16980599005) (lf 81368558387220) (lf 17114325167)) (node (lf 133605361361107) (lf 3391835) (lf 945846087204519972) (lf 133605361361107)))) (node (node (node (lf 188425) (lf 9003002018649834406036) (lf 3211639) (lf 130849266090022)) (node (lf 12148088997) (lf 1827025) (lf 909801896485765128) (lf 12148088997)) (node (lf 93091568025198314593222676) (lf 66528305913909) (lf 765688907164893196) (lf 93091568025198314593222676)) (node (lf 40136939708425) (lf 3244301) (lf 9002956945263654748180) (lf 40136939708425))) (node (node (lf 42334217805837) (lf 14564384981) (lf 7822194192156302082076) (lf 137447141326886)) (node (lf 32438747504683) (lf 16443547813) (lf 1071931485487153160) (lf 32438747504683)) (node (lf 1531963) (lf 2039929) (lf 78070023372814) (lf 1531963)) (node (lf 13758980293) (lf 3309867) (lf 135247849373718) (lf 13758980293))) (node (node (lf 1220629) (lf 122610245066955) (lf 9298276019115222040654) (lf 7748515309948968140842)) (node (lf 11611234445) (lf 16980418733) (lf 9076707886164538376200) (lf 11611234445)) (node (lf 8389107741) (lf 140204578857179) (lf 882783596988366862) (lf 8389107741)) (node (lf 14027448525) (lf 3293509) (lf 84667093270554) (lf 14027448525))) (node (node (lf 85837127663781805736230924) (lf 16980353237) (lf 9002641686692668473352) (lf 1098986069003124804)) (node (lf 11879702701) (lf 1974385) (lf 1044912086343401484) (lf 11879702701)) (node (lf 1564849) (lf 140204578889967) (lf 1071938082556919828) (lf 1564849)) (node (lf 133055538430163) (lf 3162467) (lf 1125990074983694372) (lf 133055538430163)))) (node (node (node (lf 319503) (lf 65426781003847) (lf 3187075) (lf 945863679390810150)) (node (lf 3691372583) (lf 9445732885817342951584) (lf 738665108229881864) (lf 3691372583)) (node (lf 1098981675319459988) (lf 9298276040563618513108) (lf 909804095509413900) (lf 1098981675319459988)) (node (lf 1663051) (lf 3326229) (lf 90162503909398) (lf 1663051))) (node (node (lf 11611119757) (lf 16711885013) (lf 9371846795140289593372) (lf 1071972167417741350)) (node (lf 102816082665643) (lf 1621361844068098088) (lf 765686708141637640) (lf 102816082665643)) (node (lf 67623924883483) (lf 9445854497302812360888) (lf 78068681326606) (lf 67623924883483)) (node (lf 1695823) (lf 3195187) (lf 107756837699606) (lf 1695823))) (node (node (lf 2080579607) (lf 138003407855819) (lf 17247289366) (lf 1098971775351963690)) (node (lf 61026049810471) (lf 131956697825452) (lf 9076897037348888281096) (lf 61026049810471)) (node (lf 12685058221) (lf 1144052860663513306) (lf 1125977980356050958) (lf 12685058221)) (node (lf 16174948557) (lf 3244363) (lf 1125984577425555482) (lf 16174948557))) (node (node (lf 999903581619609754) (lf 6376054863) (lf 666607513118081032) (lf 1071972167417741382)) (node (lf 11879686289) (lf 16175145169) (lf 738667308058443788) (lf 11879686289)) (node (lf 9445588753034933305504) (lf 9445881518900173848766) (lf 7231889370199221420052) (lf 9445588753034933305504)) (node (lf 51132995625029) (lf 3309923) (lf 945846087204782116) (lf 51132995625029))))))
set_option maxRecDepth 524288 in
private def p12814 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x72c0d44769872e0f623b3c2eb01a603023b2c0d305660b7a3b1c0fb008a01423b0c1b103090cb606982b305c509ee13d807c85db06640c241e383520b740da830082db078c1804145851a0bb203dc13302da0d1419686e080d703540a280c28083035c378804102b601ac004807a8ebf081c0c3475d83d61d6e1cb83ec8eb3006c01384b085d7076c17580fd06011cd611b83338512053a143c2cd0e6905a61bb833080ff097c0d5406d82d20a1c036807e865f015407d80c082eb0cbc0ba4243836e06a211ec243047a0cca374c0c102ce030a22fc2fb05e50a7e138827503ed094e17d82de82ff117c129417388be1ba20a7c45f053d053622f817e823f05340b9814e823b047c0bc811c8eaf0c0407e80d181a20302210c13b0841104e1eb84128eab0c740f583eb08251d4e1fa81ea8d4b04ec35243df87be061a3a8c1130d551d3e18682a48e9b05240614731849607aa193c731064d1d2e350810687fb088c1fe474984c206aa3a3c21f081d02f61c980bc864f0dd41934745822a024a3a1c0c907451d060a486f08e7f035c060473d8362102a39dc2b305491ce60fd873787a6061a39ac13b0d451cce12481ec8e63106c35a46ab8d56041a397c14901890f4606f83d08e5b06ec0d443a581920e921a1c195084d0bb6176837e82db04cc1a14081818a06a4023816d01011cae186826303ed1ca600d84b88e4f0064392c02309290ed609c83b48e4716bc00b84b28e4307ec12281f68e3f009c335471d8032133a38dc12b02151c6600c84d08e2f006401184988e2b006426047138252041a388c2010af119fe013867e8e1f006c25b470d804a16ca385c01909291c2601185c88e0f008c2df4705802a12ba381c0070e0312bc00b85aa8dff18b41a0c0250b5d05de1eb818882eb04cc1a0412f817605dc084412d825e05d409644ef804613ba37ec0270ce9096600d84b284a7094c12c829e8df7083c0fa46f9861a07e237bc1c108150ece1d981ea891f009400d848e8deb0dcc19546f3840a07a2372c3050dc910660958418871b0e341ec468d804616822d1c025083b006c24841938382064a1dac12907690e7e1cf841c8947006425144678bd61096012859e883f0aac15244198222041a208c3390635103e1cf808a88130c6c203c2910779100e1cc810687ff180401285a287f3087c11185a087eb0fac1d543f3821e0f3a1c8c39101710fc6101839c87df04441e7c6b1020d0f3601285a6878f18741e1c0250b510e7e1f581e8873b1b340f442f9860a0fe20d3c24b034d022612581ec81070be40444077810601da0abc38302ad0e661e683c6872f0f341cf438d879a0e621c5c3f107390e2621283ee870f102420842a188320e5a148c41f081d03d620f840281170ffc150408987ea0a4202ec3f3052100fe01f805c810f0e1407a405581160152029c08b00a501ee044807a80a3022c0284079811201e203fc08700fd0c061c68300868b0e2c1a2437f870e0dfa1a1c38b06850d061c58340867f0e2c19f4081810e02021bec38706f90dee1c3837a86f30e1c1bc437187120dc20b8c3cf02e10ed608580bd02ef0ed41e140918172026c04840ef85421a3420340eb81d605dc07743a5874a0242231c245034d117e231846708c6117a378c0d701851bbe19c83288d3b09840d6441b8812106a211c40908451036163869c874b0a8420683a48ddb032405d445f804a117a1fec3fd03d910861668696880b1084202440188020a82375c2cf08150dae0ca818480bb01740b0807d811201f20abc15706d51ba611c828903b20a7a373c111022a161a372c2a905491b8e18182a48dc30abc152443f85660b720cbc197087d0efe1df84178842105a36fc1e90d7e041a36ec18f030d0f7e1ef80928d4f0f4c0c443f787ee0a82205c2a10d4e068a1cac18507be024217cc395081503d607a81d505f11a3e3478188871f0a841c783f68d1f0f6436a809487bf0eac1ebc3f107ad0eb61d683df0311109e0c283d385420f4c206c41f07ed0e8e08a809480ef0e8c03b43d185421a3c05c43a385220e8c21283f287930a540e643bb877610342134117822e05c41e4842507a10e8620c83a08db70c2415246d9854e0a921dac40907690ece1d983e688530ddc19a43cb88520f2a108c21103ed0fe615b82a487b70fe415043b987e20f6a1c9c39307710f7e1c983d8876f0b3c0d383b701790ebe1c983ae876710641ef43a7817e0b721c8c3b301220e441d346d784021b1a36ac39307591b4e0d78188871f0e3c1d2809487631abc1d846d184021b3e0f586cd83121b2e34c83e28737107c1cd46c982121afc0f543eb87e20faa1fec3fd05411b1e15081eb07fb0ff41f4c40907d11b1606f80b88d8706dc16d46c183da042c35fc3eb07e20f1235ec0a901251aee09486a385421a8c08546b980ea016a35bc12902151ad61fe82a08d67044435486b1812a0ef4357c41f07491ab635486ab8d460a82354c11102111a9e34683de8d4b0a8408486a387fa1a8620483c28d3f1a4405d46938d26069a34ec2a103820ffc1f081a6876f0edc1f0c3f107c11a6e34981a48d170b2434546938d260f7a1eec1a503120f7434cc41f07a51a5e150868f01791a5620c83b28d270e441fdc3fb05411a2e345869185421a3e1d9868d88320fea231c023004e118a345c0df0179) (q (ReplayFast.packedGroup 6 0x17e012805e80c30804193405f80c2017c1fc822302561b3c011812b04460aa41888637060a0ca41b681fb063d017e3e4820100c2017c3f386bf010304e43e2405f8f920804030805f0fce1afc00e8137004618ac2a183fd0f0218c202fc30f00c21f240f3822d040204b4033818107f2088c09586bf073a114409b81af04de06ac109825b0482020421a805f08850fe603087e6861f01840f3830f0a6e0fe415682a487f30fe430345378fc214dc37747358bd60ee600284ae80c3018419dc2a70db50c9e0888735049b0fb41ec832680c31f8415386e30fca04f412680608607034c06182df05ba06e404340618eda0f9c1f683a100c1064e181833a8307087c16381c10116103c1dc81930306102a3c5c36d05c50b0e17d82c28edf0b243c5471b86da035c17146f581a60db416e4601832a14ee10f86ca86af06b41ab82ee87cb0da41f2441787da0f64100832687cb031c17143bf8c020b1c2fe43378c620b1c31543298c6a18cc111812b0d7e0c141b681e9026e0f941b084170de908561828214863f0c9418f810d066e041c1df83288797182c31a81390e361dbc00e8399048a092c2a187a30c561e1c3184141879605021c1c2030d310e06010853a865704ac195434987020e0c1a447f5843e07a23f9c1cb0aa300842a847f18046173a3f7c0250fdb009c2d246cd83961b323f5c0230b951fa601185bc8fcf008c31a47e584021bba1fcc60507f204ac367476f82561dba377c7c90b951b7637785bc8d330fdc20786990db91f8e2dd82cd0b9d1f8601186368fbf18c416286368c3716dc01286348c2f186c16286168fbb0db416d432b84460caa0d0c773034206220a1c0d50286030a1fec2c707f91b4e0ae82dc842b0db410a4411840e104205ec2c901790c8636982e2842b0c94190826f04291f6606b81bb05bd1b7e09582230dbd0cae162832a8ef70db43ec877a8d9b080c0d481ad035e091436643b585920ed2366c6cd0ee50ff612583fc80c30e64085806100d114de100853684ab06e412a81aa842b08fc10a45d38046174a39ac6d507321cd2296c52d0f5d1f6e2a8801d0b710cae35a841b06550e7e100839e8a97152c00e85b28d7f088c35f871a8a73007c29c47d986be05ac1bf47d78a8e00742d74553803e154a3eac1130c05156e00f855a8723037c1c840bd82721a8c200809f01791da608a820703621da23e9c2070d711f4616384008b07081c2c147cf855e18ca1dec2650f090af61008111057a0ef41f181e900ca041a3e6c26503551bbe011860e873f088c095839f0ddd1f2e011862a8f93008c319432783120c9c0f547c7804617aa3e2c0230c1501b609e8662809701b402547c382560caa1a2c20503d504ce09983448f671ecc200479d859e1e723e0c18d03091efe125808b0d260fac0c880888e63080439847698ed21ae23dec0250b590e36013842480770e3401d4161804a009c2d3407980f2056c0b080c28b0b080c2c247bb822204e406486b08f73043c2b047b7855e15e2276c10f09d91e6601284f084eb080c382879907b209d43b94585840216123dac0250b691ece36a87ae8f6309940d647af821e024a29ac0210a691c1636a870486b7072c3c080e9035a0d6c17a4395878a0eac3ba41998036009c01284908157066405583948f5b008c2a146c180c21b021fac3f50e891da63b481888933006c01284988f57081c35347a98402080c2c74177835e05da29ac0250a690f7e0cc80ab07bd1e9e09b87a58f4a02523c9c24b0f25057e0af815901851e9606380c28d7f1afc0f447a3859210023d0c35502ba0dc23cfc12b0d551e7609c86ac866706b43bf8332843b0a4c14a821c85370a6c14e821c8aab0ddc1af452f85460bbc168835e80a703ec029431b863614bc08785548f370f640c4474b812614b63a583a88637044408a852c857b1abc34c82910126061c15e831a880f101c18e479987c60fb4357870587321dd22afc0270abd09d6122870484df09bc13a81aa8f2f04443894795803611e229ec25f00fe0a7c0d6453181261abc1de86a8843714f401185308433086c14c82188f270ecc0d24791832a1cda3c7c1370d591e3635786a10e691c1636981aa8d9f04f412686c08a6f044429b4533804a14ca29bc13d049a1b22214c0230a6d0e160d481ad035e0914367432f8d8e1a9c193c245035e06aa141c2c5064d020e1c2808282fb06dc14140b180aa0cba057c0b102fa02ba13cc0210e0909b6184842882d30c240b4415784da055a0bac23b02e900fe13c803e83ab09cc1b8408782ba0d4c1b8408383aa020c043478b81920e3a0a2c36506c60c240a243d185920f421a6c2a705f61b643c4834d05b51e2617d82f08f0f072c0d6432b86ea0caa3c2c1bb03551c2e124869a876b037c1da46f3843e1bca07fc023004e1c2a02ac0ff00a91e0e0db81aa8f0303a406240f786061b8206dc16301ee036a1b3c30906cd1dfe0d581d703591df60da87488ef70c141b683648ef3076c180477781ca03840a64775821e1cd604a8109018e04dc061429f83ae0c3414f830d0df21cd40fb4773840607aa141c243050606aa3b8c37705dd1dbe11186c08d631ac40844763821e042219dc33b064108c60ee876280570e2c1eb80590056061a116c231052a08b2382c01f0e091db612681ea8d9707a436581868ed7) (ReplayFast.packedGroup 6 0x84c2c744c987560f143ba86b70b21100e09c851884bb06040f386530cc2160412e8129021e100c12644c3897e0d9423943df800202f432d84bf0cbe044410083de8953000438a435f85920d7a24ec01f0aad0ec616480c90762025223cc3a108b9119600f855888af008c2dd4429803e10a20a8c0e9018105060a8814083c3078422ac2fb05b9064612482cb01161a4c1f581910e65114e382840083bb07040ee444b8daa1f42142c285026510ae184842a8723044410086c886f30c2c36c435f81520e420edc01906f105ce16881db02e60d7a17ec30905f91126086810a816f0d6405b43b187621b12223c1b10d4d110618386d8874f06c434d87210d4d0de624e800109f50d6601380230b3502de2eb80250b31028605b80a086a70bec153835906a60e9c3c44335895e0cc601084788633070439e40fb851a0de2031c063051a03ea099c33102660cd20a7c2e3029e0b82076c17b01d9083e1b482da83ab076c121414f854e0baa044c2b5041e02240a7818a827b04f408441c985620f743c181d505bd07160e281c883ab058c0ea420d8ef2090a0e1c251041904fe0d481ab03860c62036c13f0ca601b42f0413f888e110409f866e888f178c09d85e4888304f409c866283b3062c0ec81a888630c34215c2b105490c6612b8464862b06e40da814c807700ec0c240378b9608042e24035806a111c2248313089500d601b803508a500de18b831908ad00d618a8454806300c42158035088100c6018803708610c9619284f300461412253c0d100a9104e01184f482eb05d4209841085e7072c1794325864a0abc288802309f10c9625482a7064a129c26180a90a11130e25384a902221d2c27a81270a1112a60138798894f0a8c39d84ef09f90c96192802309ed0bce07480c105a60bca17ec07b06ee1dc4113852f05fa05ca250c2010d310c96153850c83c3059c0f042f9855e0be41924253854e094a245c1bb0ed507260e4814c890b008c29c4059825201621fac3f50689120608f80c288cb09440a6425d8426097221bc2cb0e150f7615886c285df09cc3d040fb860a1dea075c0eb01f61ba407640af823a02ba138c36d04e10a2e144828b05dd0f060ed82f486cb03241e84337825204ac2d94135804e1632057c0af02690a5e14b866d0dce17ea180c02709e1088e0e587b0844310dc19b83c109fd05c61ee81710c6a08843214171844608943164141828205c214bc297021e04442c742978faa159a138c16f02ce0d82133c365050a0d82080c101060106f61388267052e06f2230c0270b89117601185c4880f101c0844437866e044c08884e487cb10dc1f287530745102e0d887c1081500f607480c1007a0122228c78706ba1e02221c30b05490eee2f485f1032a17aa12ec25d0776199220ac5690b2e04442c443378a0613b428d4239847208ec161426d872e10520bac1950ebd05a60ca833680f705a407b82a500f609b2031c30500c50556107832080f70a9c151817502aa01ea21bc205022a1d52127c1c503510776165824e808b07740224435840218021e4c4a5058e129a135c2cd0d49054e14e83c880ef09ac018815300ed0a3e39f87d905d61cb2039c28f0d39014e039806f02b609ea022c04500a510b608880c9079d00fe39582630e9a052401f807087fb0b5c1b042f182921e02149c37705e1047e0a5811f02ce0302117c16f06f9083610681f305320a4c0fb830b045d036e16d80db05bd0fe6011856283c3057402a403d83c200f2114c30b045207e20acc15902ce01520a2c7b10e5e09940a4814487cf12ac25c8111093d0f762d585b7043e16ba1e5c01f0ab90f0608a84e884bb097432b82050afd0eee2c28658877304dc1b243b7819202521d6c3ad094212a40898480875b0eb4261811509090eb6088810f0915093e124869280d3093c0344103849e040a137c24f04dd0e86127853c853f093c3bb417f849e0a7a0b9c24f02fd053e1278172829b093c0a74055849e053201ec03d00a9069612481a4873f021c16e439d855e1e2a13bc1bf01ba0eda127c24f04ed0e2618686d8866f080c36541a7858e069a019c437006610b2199c2b105c50ca608786b880b3043c296402d805a016218fc3090e750c7616780b884ef1194012845c849f009c0118460846f0e8c10383ac83cb0c242aa415783620f720aac23f03e9040e11b8277029d017602e8389049d03ce0f28102819b08143ae86b880b708143a283a30d72016c18e80f302aa03341dd815680d3039c034426f84de0c7a193c3270c3e1894102856c864f0c9c3888572864f081c10186408207040c0284321860e07da161c2a705850c7e11b8332861f0bec17742f983f60c82154c60b004a169212ec2010b0508561578214810b072c1c24083810a020a0c9c2af0e35042e154819281130c1c37d408184ba06b202fc02500bd01a6071814c80bf007402f406386da0d7a02fc06900be1f2c040806280d3017c3e587ad00c604dc125805f0f02008c19b86f10d3606c428440638496018c03483a107820f9c08580650111018e03186c0857b03a439f8508848300642644213860a1b8202fc0230426017c3178635073e088c09586330d9e18dc18283cb054a0be412087c68427084c011825b8bd6005c1dc42138426017c011862f057a1f3a120c0610f9d084e36d86e30a6d))) (q (ReplayFast.packedGroup 6 0x80c04e839507ae0fac0d0405f804e00bc2e1405d89ea000424a403780321352014c02700520044033805d02de00dc09180290006017c0a48781007e025400c8234812b017c033805d02de00dc091802900061d3406381490f021d0400c84d10222028c04a84c681470444100868f012606c4163847480cf00a4001802f02fd01760b7803702460174014405f804e00a4001871480bb1cbc07281490f020db406882650236042a014c027006e048c3a680c7031200a402e82ab03d60fcc0938129028101760148189006e048c01f821300ba1c5c3a680c702de05243c080b500be009c03383470146037c00c81b10149017601f80b500ce00bc02e4029831200dc091874d018e05bc0a48781007e02d40178029000e084c134827704fa009c0e98681046e06c4120427d8b2a105404ac44b012909de0b780070e9a031c0a48781016a019c1a3805f004e09dc051c46908d6028c33a4277813a037c16381b10002149202fc027052e017c2c64269807e001c05a806700bb0d1c01386710cf6162c237846d00b9062e06481b10d1d050636d85cc81470b1c0514123804e048c39341258032062a091c003004e09a2051c10f07ee1ad435586af0d42049409187af012a0424051814084e3043c167809284d3076c22b82cf0fd202741fc41db805e009c0ed4267858e0c62120c4cb0002148201bc027006d08d626c84db058e0444049420f818e1aca01bc03707121172048c6d50726024202dc2cf074d00de0c480b7006e083c109805b0f3a009c003871880b7009c00c82ab068e1b6c0038011075a08d41f183ed07361abc14883990e26137c02d848c846b092c2688345090d083e01b8027027300bc0038240806f009c11a8189016e00dc107821302721e7433b4139859e04e412583910d761a2417d877104ee0a4a107c1390496083c133868b0ce9099e1c8868b0d09083e16781390d161aec343809306da112201bc235031202dc0b78037041e03a43c080c1026e031c10982670d6619da133c02304d2172a107c2130caa092c32f811104021b4415382fb0eaa06bc10740378426099c01b8677022219d402fc2c7012500de134805f0496079c34282c7006e1b1a134c24b02221cc41c883e3026e1abc3d242678caa092c32e82c70dae197a11ac027005e19c40c4802f016e017c2e1417f803205fa0f5c019090d062601387e8820f091420640a5897e1d0423940938802024c355409d821e1ecc04e86aa813703241678401074a0e4c04d831c81271b5404e809280bb043c101805d07560f143d78095014a028c083405d87ae0fac0c4818703d201740f54107820e0424092814083a7195401f867280bb09f4134823503a60172077c0ef05cd09961b6830502921cbc133836106fe0c1413841a78382069a12ec37707820a4a0edc0230b85062e011849282ff008c24b40cd8562062a017c02f014f009c346402f805e029c13287cd0f6205fc013845c814f029c1ac402f84ba0ef4013825d005e03340ed425d804e097434642d9836e1f3212ec25d0f9a06dc013841302de09740a282d90006088c22b80c900320f4426742d98e0e09743e681af02de0514111845701920b6437280230b8e0d7c2e442d9852e1ea4347425d819a0d620b7c0270851051613287cd02921cbc3a682d9028a05bc1b140df8406043c347403d839600f43b540d180d6015414f80d0819b009c053868c817b0bfc0e740a7804e11e405e80cd04261fac053806101be1c52053c0db014d037e0308003052e139206dc78503761cb4378873f01ae0d540a740cd885202f423c8213019a1e142458245001a037c12e80190002036c262425d8ca619741ef865481bf19b434283df0ced036e36b82c901b503361098429017a11e43f58457019a02a406f8111027214c206fc51901920f441fa40cd8a461eec33440bd88f202f406680df001a12a400c80610002131206fc6e50032000426840cd8676033206dc4e901b5033605e80cd08f1036e1008384819b1b9436c878503760a9c1a8800d05c60b6c06382fb019a1fa408883ef012a04a436a84170cf10336344865f0cda0ed434240bd8dca11e405e80db019a0c2420f825d06b61a1433580610ce9033606d80bd08f21b9436c80df08a21494342866b00c2033206fc0df0ab60d3406180c700320ca41f7812907950d361a9835d0f0619d206dc33b017a1b9436c80db069a1494342865d0d0e19ac094842c869b0bec0e5835681b71b9423c846501b606bc0db849d0aa6156c10083b10f35036e17d82a701b60d321d8c399003e1e5c2ae40bd86761b9423c80bd014f029c066c01900460ca41d884c509a200443c18111090e091406643b1800e16fa194c667000e130205ec0bd0dca11e41d8801900460ca426443b18a4e018428c425d893a037e2a980610ab502f619d86e508f202f400c84c30006097414b80df05920ec4201869687eb0fd43838243000e13a60e5871c87eb1c243b581cb035e0e1410082130cbe1a0c3d480c90156000c26840a78a3a00443c184eb048a001c23980a707ea084c29340bd89d2199c05e865489d3001c00c84c289cb19a42c386bd04061b5412644c98982018410984d0865311e40c081e700060ca406384c9012a1b5412682130f5113260868215052d0ca600180c3026e16f403084c907161394101832889cb) (q (ReplayFast.packedGroup 6 0x7b60f6801b000612b20f6c00903da099c00d800308e107b60018758838b16b413384f0823f01ec006811e830706c40acc4370259047e2008399023e0cac20c8025025b18cc1098636823f16b42d581830b5102c6010853e801b0034022407b8e1a18c2031c24302fa01fc04481c504c90036006807b023e01ec006812d001a100436a815900c607b400684010daa056435a841b00c607f405880df03fd02c6322821b0b5d01ee0588063001a01ec31a801b000612ea03dc4010daa056403d41ff8ca2086c2da407b83da01ec0fec213074219020f6c62d03cf037c319415982221e9c356407b8d6a106c00d807b0436000c248412d88a615ea07dc0210a55018e031800d01f604ac229856e8257001c2d140fb823e03ec229821302b1047e229857681f7114c2be857b06561582075c56f0036120a031c06300220a2a031c00d00c602c6318801b042d018e0088063078d020e00d84ac80c7000c020822b07b6101404583eb03ce08b40b8840f03da07f40ff8245048e06b40d5877f037e03ec0d780b1084e047c1ba828305ca10cc15d8082809f09e43ca8542801b0034022c3cd0c1d003600680418e7e08bc0dd87850e5a09cc02080eb009e0112006c28f0742003411a828f00c6051403c850b0ae6176403a812b000e1262095c08d0ae6043c109811d04320c9c21d4063811a051403c86350ade18b428485d7021e097c03a85ab025a06b40958063023a10e214ac0210a8d0a462a1801d803a16aa147c7df051e0b14386428f8fbe0a3601285b8846b08d41d086fe842f000c25b407b800612f2006c07b0012036c006828e80f70a3414882b10f0606dc1228295000e084c0ea801b090601ec25c41d58ade01ec31940a5836e0ac414e81d5014a1f7410b429585221e0c12281e7051a08541ca83eb02e207b2148c28d03ce0a3c0a2821303c50a3e09e827504290a3600882350517084c1e3828980c218cc0018728850b187412ec0210a8108d6001822b058a1c3c318422b8c6e006c25e42158aee0b142be41e3811a03941938159072a1c141c5824d0a0e1ae42ea41598af201842b6409b8046026c27a40858402021208cc2fb04720a2c11540fd804e1492051c0d30026030c06080a3042a03f408c815883c3038c0f041a585960692056c2b7023202b404c41b38d4e08d434d40e181a6030c06082b3074206cc03780e109021d9c369406f808e01ba0d9c3a101a60acc11f813f03660a6434e814306e21d9c16e404784c21d24023869c81530ab415282fb015105de10380ed822605da070c1ad0566034c06080c301da0bbc07081e283670acc06980c109020014071817902be06ca11fc257047d05de203810906d20f140bb832c8453097411442818046173c16585c284fb110c2e6425d852a0a041424055853e031402a80c082a70c3439d413386ee0c2412e82f502a60734144813284f7009c0118019000a125213bc45f051a1e220b6c09502da05ec1b842718032007c23d426f803e157a067c01f019d051e01387f0819f006423e4055819e051c02a425386120ddc1fe86da847f071c0d641f385f602d20cec1f3033a08fc161409587ba075404a4237819208da077c2f701dd04be166812e817b0a9c16f8253017909b606381370d6109a613081f8825f04ec09741f9860e07e41904073859a1a440394251882209b43e9421f851e0abc10741698e8202da080c3d305d9025604a810107b901ce09d86ec80a7087c0b44047808e014a037c07300dd090603a81b1007508960ca82c7048101ce130878480df050c34e82610e921df413d806f00e6073a10dc2250f850716044878302fa06dc10d8251038a08240cd80cc82470ad409140eb8f0a035c0dd873f01d60102132c0b503aa073a120c40d048a1ce40fb41f984de07e211ac1fb048a0c8203fc1b700fd02260db81c30111083e10786f080d301a4253422f8e5a1cfc0dd80d7029d04fe18a813e843702d40ea8756841f1cb40dd873f0f0a035c0f5c2ef029d0226044824283b7009c2fe40a7814e119a0e2c1c5062a06a2097c0c9025d076616584bc827304e42a241d3881204220e4c421013e0a1a0d9c0b301310686229856c82e7008c00c849a82830fdc3c686b4827b18a41628622823f047c2db411b88be08bc18740e581ca043c08d411f802e12ea076c0c10186059c076811e827300742d640598436007c02c4127821e04f2091c3070549046e08985f481cb1594088857881bf0c1c37040d1861a05ca05ac1b7039102a61518302814b06cc0ec40a3855e1bd204ac1b7066500a6046802880f708141f24067861601ea02fc137041e030202ec2cb058e193202cc01d0b3d00a60148023004e006404a85628053008c02f802300520164013801900ba02dc01f85ba80bb017424a80070b7e084c3b485ca80b309c40c44029804600a4230403785fa110a014c027005202a401b816f00ce028c003818900320294087809d00b21ebc16383a90d42042409b878108561372052c0670022008c00c800708fd00a60148067000e0064266403780ce0624014802f006e02a400380190022122402c842b09ad00de00380368147009c03381890146029405a82cf0136024c00c8111001a084c23b40b5824a02960038066814704e4033c0270e0e009c011801900ce0256001849480cf062409181db07f2) (ReplayFast.packedGroup 6 0x19e0bb84b880a7034c0a84031807600c4029806700ba17b2033c2c7023617ca029c03100520462018c031005204540ed403182e2000c01840338222044a018c171000e00ec03d8171042600c4019811d016e014c0638151050a02bc07280670c6618bc2b78635014a081c19c86f1026e074a033c0210a9214ac2a681750a9d014e029873f0de203a409b805900ce02be058860e80cf03943584053814a014c3c0813700ce02fc06880f3015e1834359862481e715ac359857881a31844359863a817f08840898504815f1da412081950c8d019e1dd85e90bda13f4120856480a7014c02c4037861a00dc14d81f680a7008429a854509c214ac3b4854c806f0c340fb86f9043a040a019c30d06ee110c01b806701ee08a411380d1052603a40e681d7053607dc01982d705de030a019c361017e053a018c21300a60474000832704320c2403c82a5006205440748148806304cc18482a5064a02bc05f803303ca06f417080f3006100ce19282d505a21dc41188031806200cc22240af84a6030a029c11d04260c9c02987810de20294057853480a704dc0008052823b1cbc07482910e5e03a40aa407b807601ec08e816902e3127c10983e7095e0cc401d8113095505a601d807b00520454252411d807601ec08e80290791047625882c7096d01ee03d8119023700a402e4119871a0efa03dc213000e0cec03d800300b200a41c48219064e047402c8029071204640b8844d052e008418d407b854e1e041a982a4807700ec0a0807a810b098409f8239033901ee01d8023004e1f8a01dc2a9059e06cc15482cd00f600ec04281690235060e1d082d90c3d05a60b485d70bb2097c3c3838082d30e8411187d68237191431b85df0fe61a7207dc28d0c6d00ee01d8085823601ec15480fb059a12f410984b9095e021419840fb859a05a407d80030af903ee1098183000615e404280fa8307000c2b7416982d21b3414841698d9a0b342a882030426000401081690a76061c1ec83d50daa0fa43b982450f0e13842a6854f0e860c7c02c41698042084c101818f07e207a40d783e30ed61abc270854d0e86001402c411b878e04ac00384ae807701ec15482cd0076046c0b484af000e18720b4c169097a001c314416980fe097c3c3825c8237187c00384b280770aa403d82cd02d200ec32284b30426190414a876b0006122c0d785730a16001411b85ee80770aa4166807b074212f40c1844303261dac3c381cb0006122c0d782570afa1454002811b00ea17dc32580c9032a00ea0c9c2cd0aa1060e16682a70c96060c1b581af0ed615420c1c2af0ca20acc2fb83d90daa1544001848b0afa1d0c28a4169859a18dc1d0862c82ab0084299407b85520b2403d414985a60a4a08ac1150283009c13d80290d19048613b837d0f110456165814682271e0413681508103071c0404015802a150a083c1070c590426101824d002a1c1439a4107852a012e07487810396012c3c340c583920622057c0af0af215cc2ba84350af502be0578195030e0f641ea839707d20e1c062864f0fea1902062c107082203142894107822a029a062c4110fa61772057c5db0c7a191c28685f10c921bcc08a875b0fa5014e19380a500a603940578109078a0e2c1eb8187032a176c2ba86470fa61432029c60d0c2615ac30c80530c2902be31286270ada188419c811303a5029630785d70c3a18bc31a86330ade1424089825080d7005c2574063803a01862998542803b008400e405d808a003603d805d0366041c0068063028218741d0862d00c20522031c00d020e0cec035808d012a05f412187830022018c1b6836f05de0d3c00380e5014a0314061814d039e0a7c063833d079e048411e80ae828300340838041074202340a2814100f203dc10c80e5064e04740f1843b0a16176403a85728283084c1a082890785041e00681070fbe0504088814981ee18ca083c107058a0a32083c00d028203dc083411f8aea000c25a410782221ed202ec07b001a01741638107023e055430e411f801a017408382c7068e047c0a4862d0d4e055e100812c8293041c1638156823f06bc0d885090de2064c0c1410782d20c2408f81c1058e0f6c202819f016e052439780dd05d20dcc0838366833f0b1c04583e1034e0d020b4c1a1058e067c01285a90b5e07143df816883430c241bc80ef004a08942d441838f1e18ca08fc2c7081a091410881fe81df00942d8405d80f60174077811f02ab114c10d411f80ba0a340ee811f000e096208fc08d011600440aa81a081df017407786370c3a055c3168249023e15bc36b818303f9055e0a0811103cd03be02e81c10dee06bc077879903620f0a077c40107321bc4077813700121ab43b187b681df035c39f82df01ba03ba08fc10f04061b240ab81370de21422006c045001a047c0d9c7bd0c55047e08f82c700f500b62008397021e080c3d9802d0e6d05561f081c108c6055208fc61b023e085c0d9821b802215ba10bc01103ff00942298560834303940a0411f801a047c0d08577021e0cdc35541a1834215bc0d9c10f0f3e16aa0d0c1b30342099c00d81ff0282043c000848283ff114c27341b38ae2043c3cf85ac823f003408f81b30c6218e431181ed0012143a0f6c08b07ae102a0d9c1ed0c56187431681b303fb002428441b3836206cc31981110281)))) (q (q (ReplayFast.packedGroup 6 0x1d407c809702f20574059810b00d210fc321837b0c7e0b0402d8375032d00b606980c3026e003c00980410742184c30f802d00f615ca020c04b000a004c020805d81061872020c04b000a003c020801b022a120a020c0410097119c02e804b00c502660068466810b06c41eb83e10ec2063406640818102021200fc2a708a9007600f801c80f705dc01e40658056175a02dc5ff04f618b2026c27b0b550126159848102be0262021c27b00830014380403f827216aa016c00f014500ae0a0802b007a00b4020807b015e0f0a015c6e5005500b60a08041007e00b41d08340807f00ac15381410e9e184a015c07b007e0e840a0802b005a183430a872b03f603f201fc03f00830504015c02b0c1d00fe01383cd004e01ec016803f004a16a43e681af0036015c0728203023d00fe013802d0f9a06bc0218182805b00b40158001033100b6015807b078601ec01f8049005a054c0d9804102310126007802c8087039431e403f805a00fc0a9850a807f00ac03d8507006f02bc0a7402d80561e640d9807b005600dc109802d007900de1c6802a805b0444093803b018e03243a68608805701ec30e802b0bd600b431680370a12002406c80650ade052c1ce4037805a00ac01b85ea807306fc01c80b5009a010c06e8048806f18b403d861d068e00dc0a681b2806f01ec30e862d028a003c2b7402d805617ac03d861d061a0e8401f81b30c16002c02d8508805701ec30e802d0c5a0c341d0872b007e098c0d981fb0c1603540c58509001215bc0158213007a00dc1dc86a881ab04440a7402d80f618741a3802d0366055c02b402d805a182c08e805c805b0d1c096807b0c3a0444100818b0a1200242b78001005a12ba03dc0e700f6183c0b180e70862084c01e807b0856044431a862d002215bc10280d482c7039c03d8129802617aa073c1890052004403d80130ace10ac014801300f61814009807b042600a4301812901cd01ee013807b029f084c01e407b829e10ac218807b0c26190c06886a1083216ba03dc42b004a006c099820500f616da0a7c01308490126024806081ab1b7c2d540658ade00f430782050b56039c03280d4829b003c2b786370f9a052e0d7820301b5052601d81478ade043c307407f83be1d5a00ac07f002905161018118827b080408c402b878a00ac09a4139802e04d600084ae82671244001856080631cbc074805c805b00c40164127806207b2090c0310d3d04060188100823700c43d541198062111a048c0310121024e0188092822b00c41c1410980621cf2081c0310d2d03f6018879081ef00c41a440f380621a62076c0310f25039e018875081cb00c41a140db80621a9a06ac031081d034601886b4819f00c41fd40cd8062068a05dc031069502e601880ba816b00c405c409580621a8a044c0310d75017e12483b30349013e0188452807b1ed43194015838606dc1588089002a0ae401e809506e205ec0b1820d05bd00f60db80070ed6013a00ac015000e013c04481b70386093c0be80b5029a00f402f4015836e001c04481f30ed6005425a40bd822200ea058c031080102be01884a0814b04ec2c9409d80621efa045c031084d01ee018874680cf00c41fb40598062022a02bc031065d011e018809c80770e3c018c047007600c400d85aa808f005c018404184260c9a01ec19b02d9005600d801480770064018c0310082001401e803b059609bc0188041000a00f401d82cb0fb500ee0208005007a011c01d8138808f09ec01e803b09090106020827b007a00ec138804104f600f401882cb019d010601d803103b212c201dc0470076002c020803d00f5011e02380bd00ae12cc002803d0fad015e05e803b0062016402b80bd000a00f400180af0a55015e02b80bd007600c402cc4bd058a029425b40578076001401e8059017a015c0038067004202c429a4067807602f4002803d000e18742a181090c1d011e02380bd00760294002803d017a018405e801c808f02f4023803b0062004c0698005001e0304061806f02ce04dc0a5815d065a10fc0da87570882185c09e8067090502f613d803d02dd01f606082eb05b901a607382a700d203540f080c280f7087c39681bb01ae071c05e405f836e08240664047808e0b1401e854a808f00f401887db006209bc01ec03d0062017c023407182d6048202fc0270501011e023803d0365011e01882cb022a03ea01ec03b009600c406d80f301a2036c07683ff01e6039401e803b00ba00ec0118041000e1bf403d859d028609541308269008e01f4038805f0ba101ee06f80310ba6043c09383c501fa0e2c3e9807a81db036c1ff80db01e600ec0768135007600f406d80e501da19fc0118275000e1702079c003007903b602e85f281cb036c018871f0c2d036e162803b0062036c02e85f681b700c41628146807b00c401e82c502e612f201ec03b007a133c01d803d004e12da068c135042901ee0138684806300c4017807a816314ac13a853e815f00842b7402f84f600ba03dc03b006201ec05883a101b6001c0a280d100b2084c3eb800303c602ba068c04b017f017405340b1807600c403d849f00ba029601e833480f700ec01880d300260e84002800f018612b425980a3090604dc255820301da12e2018c031000a00c413d803b01a6003c2418013018612b410981370956) (q (ReplayFast.packedGroup 5 0x2600487030c390026004856f002a18b400681b3007e05142844009802218740048509001a06cc0d88013062200540ac862c80270054316800d036600f401f8509027a187400e81af0562007c009802b0bd603ec124801103a9007e00681b3002a18b401e803f0a1204f430e801d056206bc2eb824b003e0754094401f802a18b400681b3007a00fc284813d0022187200ec00d03660054316803d007e142409e861d003a081410d401d801a06cc00a862d003a017c07d401d802a18b400681b301da019200ac0150c1e007c091803d003a018400985eb0066026200fc063002a1874307801f0086026200fc015001a06cc3c0815101d2031c02985eb057a06c4016862f015612bc001801e805b0e241bc80710f11007e00a860f00a617ac0a38112802b006c0aa8015003e00b43c08137002a00d4256849f024600f405883990d5212aa01ac015000e0f0a00ac01b004201840208003002a12d40168151001a06cc07281b1006900560208003002a127c016844100420184020800302a2031c04683e700750106016802100c20544074800d03660114220803d00360104241800108be139c0df8108808302c436a80c7001a06cc10383a301b606c4020404580420184016815101ae01641eb800d036603bc0ca87610f31010606b80d309f900d606b8470805b02fc00ac015003f006c00280130959005600681b300360014005812708e1003602080150c26010400a802d0bde041c0064015808a01241d0805907ae007c063801501860c1c134848102ba057c17c401f803e00ec05e810d007a07e41578257006a04fc0064035860e082c191823b03e9007e0168466802b012c15280c700aa00b400a81b90186021c00f80be802b005401683a101f600f402480c700aa06bc06d808b0372030c025806701ea0a94028808707760b7401a82f70222023c18b82bf0c29015602a81aa80a3030c0dc807f073d00d606382a50616034421180c3026e03dc060805907ae083c1d08151047e04fc0718299053a08cc028808700fa0b8c0d6869d035e09140f781f10902061406d811b017605e40af815b06260cfc01a842f087a113c13f81d100ed01560d480c103d6030a025c02d00c60bcc05f4049802a0f1a016c0d30026002c00280c10186003c016804901be00f407080a900de12040ae832d035e017408d80ea8093012402080050966004c30f863d020206bc0d487670ec9012602481430082034c0618137001e15cc009861f0c2605dc01e808d015a016c02a81548093010406980c3026e003c2b980130c3e184c0bb803d000a12cc005850b005a03ec0608167011a1764024848100f2) (ReplayFast.packedGroup 4 0x4c2b740218002049200bc021002e1b72015c0c50a51009e04880b0804703142694021802e058200fc0470b01005e00f80210046096c01380230042007c00b806b0a1203240018148802f008c0108135002e007a011c023003d009e010801f002a1f12010c025003f00ac0cc80df004e172c00f85c7004e02c436a804d0b42044435e85aa803f007c01080270b92170c00a82a701020e2413e806d011216aa013c005005a0084013859f000200cc278812f00061ee2016c0150fd9007e0168031009a00c42d580310b420d9400f403383660e8407d403180020014001838d0062043c3b78300806315841b284e28043008413d802b000a1072010c021005b00543f6802a804300b42cf8031030200840154031805a00ac2d48007033100b6013802b802a16ec2d5827b0b4200a406285ce80430664012801b004e00042d381330b5213c4087808507560eda00fc00109e9007600084a28013000c3928008802b003400180ff00110036004827b014e00340c480088027080c02b400d809e0032008c01900110036004802707f10026004802100c200540088013001a06cc00f85e70062007200fc00d036600240108061002a0044009809905e200760c880fa802b002400281988023004c004800d002206ca009c01506820022008c09d016d))) (q (q (ReplayFast.packedGroup 3 0x454099400982560002001c0170681000600480430002006400185eb0c160324006861d002206c437580cf05421a5401c40118006004a006c7030007010c3468003001a000404d400d8012115a000c03f001a004401f8029018a00040b94011807e00240104003800600440bf40198086142400485170a0200a4015401380061c02008c0030022006401780228023000c004812480071b7400b8007000606cc31680130c39000e004827b002217e4001801e802309ec0008011005e000c053801d0a5213ac087826a803b032409080470149004613d851f0bfa00a4039867c801b09ec00e40098022002400640138006) (ReplayFast.packedGroup 2 0x16053800904f6000400280828013029c005827b01f60024009400b814e004c053800f001a029c1018201001609ec273845b08b2033c34a856b002204ec1358287084202e409880f102ca032c08b4013802e09ec0028722802300543f78000801b03cc0004009806e0002001c001000600241e1801b004a)) (q (ReplayFast.packedGroup 1 0x1c0498009011e028404a40098002000c00280110126027c0828102800f000c0008027002100160c4800280030004004800700090026247827b0b45) (ReplayFast.packedGroup 0 0x1000a000c00880b1075e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12814 : (runProg 5 (evenMask 217) (s12814,get4 s12814 0) p12814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h83 h89 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s12814 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z2144,Z3774,(R Z7535 u99 99)⟩,⟨Z774,(R u112 Z2428 112),Z6750,(R Z7779 u99 99)⟩,⟨(R u96 Z1242 96),Z2891,(R Z6950 u99 99),(R u96 Z1242 96)⟩,⟨Z1712,(R u48 (R u32 Z3274 32) 48),(R Z7229 u99 99),Z1712⟩⟩,⟨⟨(R u3 (R u1 Z101 1) 3),Z2204,Z3868,(R Z7591 u83 83)⟩,⟨(R (R Z958 u17 17) u51 51),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6795 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨Z1360,Z2994,(R Z7002 u99 99),Z1360⟩,⟨Z1879,Z3445,(R (R Z7311 u75 75) u99 99),Z1879⟩⟩,⟨⟨(R Z297 u69 69),(R u112 Z2281 112),Z5158,(R Z7615 u83 83)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z2673,(R (R Z6830 u89 89) u99 99),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1490,Z3101,(R Z7097 u83 83),Z1490⟩,⟨Z1989,Z3557,(R Z7358 u75 75),Z1989⟩⟩,⟨⟨(R u3 Z529 3),Z2339,(R (R Z6258 u75 75) u99 99),(R Z7658 u99 99)⟩,⟨Z1177,(R u118 (R Z2784 u117 117) 118),(R Z6888 u83 83),Z1177⟩,⟨(R u96 Z1559 96),(R Z3153 u117 117),(R (R Z7175 u75 75) u83 83),(R u96 Z1559 96)⟩,⟨(R u112 Z2071 112),Z3668,(R Z7425 u99 99),(R u112 Z2071 112)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z2164,Z3823,(R Z7568 u83 83)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2432 112),Z6756,(R Z7794 u99 99)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u113 Z2930 113),(R (R Z6962 u83 83) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),(R Z7241 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z141,Z2227,Z3881,(R Z7596 u83 83)⟩,⟨Z993,(R u113 Z2550 113),Z6803,Z993⟩,⟨Z1375,(R (R Z3023 u51 51) u57 57),(R Z7008 u99 99),Z1375⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3493,(R (R Z7322 u75 75) u83 83),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2312,Z5629,(R Z7621 u83 83)⟩,⟨Z1101,(R u49 Z2694 49),(R Z6848 u99 99),Z1101⟩,⟨Z1512,(R Z3127 u57 57),(R Z7101 u83 83),Z1512⟩,⟨Z2018,Z3564,(R (R Z7366 u75 75) u99 99),Z2018⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R u48 Z2350 48),(R Z6533 u99 99),(R (R Z7699 u89 89) u99 99)⟩,⟨Z1190,(R Z2813 u51 51),(R Z6906 u89 89),Z1190⟩,⟨(R u96 Z1601 96),Z3158,Z7208,(R u96 Z1601 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z3703,(R Z7491 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z2171,Z3847,(R (R Z7580 u83 83) u89 89)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2471 48),(R (R Z6766 u75 75) u83 83),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1316,Z2946,(R Z6968 u83 83),Z1316⟩,⟨(R u3 Z1783 3),Z3322,(R Z7263 u99 99),(R u3 Z1783 3)⟩⟩,⟨⟨Z261,(R (R Z2241 u75 75) u99 99),Z4869,(R (R Z7601 u83 83) u99 99)⟩,⟨(R Z1039 u83 83),(R u118 (R u113 Z2554 113) 118),(R Z6810 u83 83),(R Z1039 u83 83)⟩,⟨(R u32 Z1414 32),(R Z3046 u115 115),(R Z7054 u75 75),(R u32 Z1414 32)⟩,⟨Z1931,Z3517,(R (R Z7326 u75 75) u83 83),Z1931⟩⟩,⟨⟨Z403,Z2326,Z5687,(R Z7631 u83 83)⟩,⟨(R u118 Z1125 118),(R u118 Z2771 118),(R Z6853 u99 99),(R u118 Z1125 118)⟩,⟨(R u32 Z1521 32),Z3137,(R Z7106 u83 83),(R u32 Z1521 32)⟩,⟨(R u48 Z2035 48),Z3615,(R Z7392 u75 75),(R u48 Z2035 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u112 Z2376 112),(R Z6718 u83 83),(R Z7733 u99 99)⟩,⟨(R u32 Z1203 32),(R (R Z2835 u115 115) u117 117),(R (R Z6919 u75 75) u83 83),(R u32 Z1203 32)⟩,⟨(R u32 Z1642 32),Z3207,(R Z7219 u83 83),(R u32 Z1642 32)⟩,⟨Z2121,Z3756,(R Z7495 u83 83),Z2121⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z2186,Z3854,(R (R Z7586 u83 83) u89 89)⟩,⟨(R Z931 u81 81),(R u112 Z2477 112),(R Z6772 u75 75),(R Z931 u81 81)⟩,⟨Z1348,Z2965,(R (R Z6983 u89 89) u99 99),Z1348⟩,⟨Z1834,Z3380,(R (R Z7294 u75 75) u83 83),Z1834⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u112 Z2273 112),Z5115,(R Z7608 u83 83)⟩,⟨(R (R Z1065 u5 5) u17 17),Z2628,(R Z6815 u83 83),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1483,Z3054,(R Z7060 u75 75),Z1483⟩,⟨(R u118 Z1958 118),Z3525,(R (R Z7331 u75 75) u83 83),(R u118 Z1958 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z2333,(R Z6181 u83 83),Z7649⟩,⟨(R u118 Z1140 118),(R u118 Z2780 118),Z6865,(R u118 Z1140 118)⟩,⟨(R u96 Z1546 96),Z3144,(R Z7141 u99 99),(R u96 Z1546 96)⟩,⟨(R u112 Z2061 112),Z3641,(R Z7416 u83 83),(R u112 Z2061 112)⟩⟩,⟨⟨Z718,(R u112 Z2387 112),(R Z6735 u83 83),(R Z7739 u99 99)⟩,⟨(R u96 Z1232 96),(R Z2866 u54 54),(R Z6929 u75 75),(R u96 Z1232 96)⟩,⟨(R u96 Z1648 96),Z3258,(R Z7224 u83 83),(R u96 Z1648 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z3767,(R Z7503 u99 99),(R (R Z2135 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z2145,Z3793,(R Z7536 u99 99)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2429 112),(R Z6751 u83 83),(R Z7784 u99 99)⟩,⟨(R u96 Z1247 96),(R u113 Z2921 113),Z6956,(R u96 Z1247 96)⟩,⟨Z1723,(R u48 (R u32 Z3280 32) 48),Z7231,Z1723⟩⟩,⟨⟨(R u3 (R u1 Z102 1) 3),Z2205,Z3870,(R Z7593 u83 83)⟩,⟨Z990,(R u113 Z2508 113),(R Z6797 u99 99),Z990⟩,⟨Z1362,Z2996,(R Z7003 u99 99),Z1362⟩,⟨(R (R Z1894 u5 5) u33 33),Z3452,(R Z7316 u75 75),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨Z310,(R u112 Z2287 112),Z5252,(R Z7616 u83 83)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z2675 u115 115),(R Z6836 u89 89),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1500,Z3103,(R (R Z7098 u83 83) u99 99),Z1500⟩,⟨Z2006,Z3559,(R (R Z7362 u75 75) u99 99),Z2006⟩⟩,⟨⟨(R u3 Z530 3),Z2340,(R (R Z6260 u75 75) u99 99),(R Z7659 u99 99)⟩,⟨Z1178,(R u118 (R Z2785 u117 117) 118),(R Z6901 u75 75),Z1178⟩,⟨(R u96 Z1560 96),(R Z3155 u117 117),(R (R Z7179 u75 75) u99 99),(R u96 Z1560 96)⟩,⟨(R u112 Z2073 112),Z3697,(R (R Z7435 u89 89) u99 99),(R u112 Z2073 112)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z2165,Z3829,(R (R Z7569 u83 83) u99 99)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2433 112),Z6761,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2933 113),(R Z6964 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z1759 u97 97),(R u112 (R u96 Z3309 96) 112),(R Z7257 u99 99),(R Z1759 u97 97)⟩⟩,⟨⟨(R u3 Z150 3),(R Z2236 u99 99),Z4761,(R (R Z7597 u83 83) u99 99)⟩,⟨Z1005,(R u113 Z2551 113),(R (R Z6807 u83 83) u89 89),Z1005⟩,⟨Z1376,(R (R Z3025 u51 51) u57 57),(R Z7040 u83 83),Z1376⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3495,(R (R (R Z7323 u75 75) u83 83) u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2313,Z5630,(R Z7622 u83 83)⟩,⟨Z1103,(R u49 Z2698 49),(R Z6849 u99 99),Z1103⟩,⟨(R Z1515 u89 89),(R Z3130 u57 57),(R Z7103 u83 83),(R Z1515 u89 89)⟩,⟨Z2019,Z3589,(R (R Z7367 u75 75) u99 99),Z2019⟩⟩,⟨⟨Z654,(R u48 Z2361 48),(R Z6535 u99 99),(R (R Z7701 u89 89) u99 99)⟩,⟨(R Z1197 u83 83),Z2823,(R Z6908 u99 99),(R Z1197 u83 83)⟩,⟨(R u96 Z1602 96),(R Z3182 u54 54),(R (R Z7216 u83 83) u89 89),(R u96 Z1602 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z3704,(R (R Z7492 u83 83) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z2183,Z3848,(R (R Z7581 u83 83) u89 89)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2472 112),(R Z6767 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1317,Z2958,(R Z6969 u83 83),Z1317⟩,⟨(R (R Z1786 u33 33) u51 51),Z3328,(R Z7264 u99 99),(R (R Z1786 u33 33) u51 51)⟩⟩,⟨⟨Z262,Z2242,Z4893,(R (R Z7602 u83 83) u99 99)⟩,⟨(R Z1040 u83 83),(R u118 (R u113 Z2555 113) 118),(R Z6811 u83 83),(R Z1040 u83 83)⟩,⟨(R u96 Z1446 96),(R Z3050 u115 115),(R (R Z7055 u75 75) u83 83),(R u96 Z1446 96)⟩,⟨Z1951,Z3521,(R (R Z7328 u75 75) u83 83),Z1951⟩⟩,⟨⟨Z404,Z2327,Z5820,(R (R Z7634 u89 89) u99 99)⟩,⟨(R u118 Z1128 118),(R u118 Z2773 118),(R Z6855 u99 99),(R u118 Z1128 118)⟩,⟨(R u32 Z1533 32),Z3138,(R (R Z7119 u89 89) u99 99),(R u32 Z1533 32)⟩,⟨(R u48 Z2041 48),Z3632,(R Z7394 u75 75),(R u48 Z2041 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u112 Z2377 112),(R Z6722 u99 99),(R Z7734 u99 99)⟩,⟨(R u32 Z1212 32),(R (R Z2836 u115 115) u117 117),(R (R Z6921 u75 75) u89 89),(R u32 Z1212 32)⟩,⟨(R u96 Z1643 96),Z3211,(R Z7220 u83 83),(R u96 Z1643 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z3759,(R Z7497 u83 83),(R (R Z2131 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z2187,Z3855,(R (R Z7587 u83 83) u89 89)⟩,⟨(R u3 Z942 3),(R u112 Z2478 112),(R Z6778 u75 75),(R u3 Z942 3)⟩,⟨Z1349,(R (R Z2970 u50 50) u57 57),(R Z6989 u89 89),Z1349⟩,⟨Z1858,Z3412,(R (R Z7298 u75 75) u99 99),Z1858⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u112 Z2274 112),Z5120,(R Z7609 u83 83)⟩,⟨(R (R Z1067 u5 5) u17 17),Z2645,(R Z6816 u83 83),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1484,Z3080,(R Z7069 u83 83),Z1484⟩,⟨(R u118 Z1960 118),Z3531,(R (R Z7334 u75 75) u99 99),(R u118 Z1960 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z2335,(R Z6183 u83 83),(R Z7654 u99 99)⟩,⟨Z1142,(R u118 (R Z2781 u117 117) 118),Z6866,Z1142⟩,⟨(R u96 Z1548 96),Z3147,(R Z7142 u99 99),(R u96 Z1548 96)⟩,⟨(R u112 Z2064 112),Z3649,(R Z7417 u83 83),(R u112 Z2064 112)⟩⟩,⟨⟨Z720,(R u112 Z2389 112),Z6740,(R Z7769 u99 99)⟩,⟨(R u96 Z1235 96),(R u118 Z2867 118),(R Z6937 u99 99),(R u96 Z1235 96)⟩,⟨(R u96 Z1649 96),Z3259,(R Z7225 u83 83),(R u96 Z1649 96)⟩,⟨Z2136,Z3769,(R (R Z7513 u89 89) u99 99),Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z2146,Z3820,(R Z7537 u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2430 112),(R Z6753 u89 89),(R Z7791 u99 99)⟩,⟨Z1255,(R u113 Z2924 113),(R (R Z6960 u83 83) u89 89),Z1255⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u48 (R u32 Z3284 32) 48),Z7235,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u3 (R u1 Z103 1) 3),Z2209,Z3875,(R Z7594 u83 83)⟩,⟨Z991,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6798,Z991⟩,⟨Z1371,Z2997,(R Z7005 u99 99),Z1371⟩,⟨(R (R Z1896 u5 5) u33 33),Z3488,(R (R Z7320 u75 75) u83 83),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨Z336,Z2295,Z5474,(R Z7617 u83 83)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u49 Z2692 49),(R Z6839 u99 99),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1501,Z3104,(R Z7099 u83 83),Z1501⟩,⟨Z2007,Z3560,(R (R Z7363 u75 75) u99 99),Z2007⟩⟩,⟨⟨(R u3 Z532 3),Z2341,(R (R Z6414 u83 83) u99 99),Z7670⟩,⟨Z1188,(R Z2808 u51 51),Z6903,Z1188⟩,⟨(R u32 Z1577 32),(R Z3156 u117 117),(R Z7202 u83 83),(R u32 Z1577 32)⟩,⟨(R u112 Z2076 112),Z3699,(R Z7460 u99 99),(R u112 Z2076 112)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z2167,Z3830,(R (R Z7578 u83 83) u89 89)⟩,⟨Z883,(R u112 Z2435 112),Z6762,Z883⟩,⟨Z1307,(R u113 Z2936 113),(R Z6965 u83 83),Z1307⟩,⟨(R u3 Z1772 3),(R u112 (R u96 Z3310 96) 112),(R Z7261 u99 99),(R u3 Z1772 3)⟩⟩,⟨⟨Z161,(R (R Z2239 u75 75) u99 99),Z4806,(R (R Z7598 u83 83) u99 99)⟩,⟨Z1030,(R u113 Z2552 113),(R Z6808 u83 83),Z1030⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z3029,(R Z7042 u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z3496,(R (R Z7324 u75 75) u83 83),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z353,Z2314,Z5632,(R Z7629 u83 83)⟩,⟨(R Z1119 u54 54),(R u49 Z2699 49),(R Z6850 u99 99),(R Z1119 u54 54)⟩,⟨(R Z1517 u89 89),Z3132,(R Z7104 u83 83),(R Z1517 u89 89)⟩,⟨(R Z2025 u99 99),Z3613,(R (R Z7368 u75 75) u99 99),(R Z2025 u99 99)⟩⟩,⟨⟨Z660,(R u48 Z2364 48),(R Z6569 u99 99),(R (R Z7702 u89 89) u99 99)⟩,⟨(R Z1199 u83 83),Z2833,Z6914,(R Z1199 u83 83)⟩,⟨(R u96 Z1606 96),(R u118 Z3189 118),(R Z7217 u83 83),(R u96 Z1606 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z3706,(R Z7493 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z2184,Z3849,(R (R Z7582 u83 83) u89 89)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2473 112),(R (R Z6770 u75 75) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1327,Z2959,(R Z6970 u83 83),Z1327⟩,⟨Z1821,Z3335,Z7274,Z1821⟩⟩,⟨⟨Z263,(R u48 Z2247 48),Z4996,(R (R Z7603 u83 83) u99 99)⟩,⟨Z1042,(R u113 Z2556 113),(R Z6812 u83 83),Z1042⟩,⟨Z1463,(R Z3051 u115 115),(R Z7058 u75 75),Z1463⟩,⟨(R u118 Z1953 118),Z3522,(R (R Z7329 u75 75) u83 83),(R u118 Z1953 118)⟩⟩,⟨⟨Z405,Z2330,Z5821,(R Z7643 u99 99)⟩,⟨(R u118 Z1130 118),(R u118 Z2777 118),Z6857,(R u118 Z1130 118)⟩,⟨(R u32 Z1534 32),Z3141,(R Z7125 u89 89),(R u32 Z1534 32)⟩,⟨(R u48 Z2050 48),Z3637,(R Z7413 u83 83),(R u48 Z2050 48)⟩⟩,⟨⟨Z676,(R u112 Z2385 112),Z6727,(R Z7737 u99 99)⟩,⟨(R u32 Z1221 32),(R (R Z2839 u115 115) u117 117),(R (R Z6923 u75 75) u99 99),(R u32 Z1221 32)⟩,⟨(R u96 Z1644 96),Z3222,(R Z7221 u83 83),(R u96 Z1644 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z3761,(R Z7498 u83 83),(R (R Z2133 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z2188,Z3856,(R (R Z7588 u83 83) u99 99)⟩,⟨(R u3 Z944 3),(R u112 Z2481 112),(R Z6784 u99 99),(R u3 Z944 3)⟩,⟨(R Z1357 u89 89),(R (R Z2971 u50 50) u57 57),(R Z6992 u99 99),(R Z1357 u89 89)⟩,⟨Z1864,Z3418,(R Z7303 u75 75),Z1864⟩⟩,⟨⟨Z289,(R u112 Z2275 112),Z5124,(R Z7612 u83 83)⟩,⟨(R (R Z1068 u5 5) u17 17),Z2648,(R Z6817 u83 83),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1485,Z3088,(R Z7082 u83 83),Z1485⟩,⟨Z1972,Z3553,(R (R (R Z7344 u75 75) u89 89) u99 99),Z1972⟩⟩,⟨⟨(R u66 Z503 66),Z2336,(R (R Z6242 u75 75) u83 83),(R Z7656 u99 99)⟩,⟨Z1148,(R u118 (R Z2782 u117 117) 118),Z6879,Z1148⟩,⟨(R u96 Z1549 96),Z3150,(R Z7143 u99 99),(R u96 Z1549 96)⟩,⟨(R u112 Z2065 112),Z3661,(R Z7421 u83 83),(R u112 Z2065 112)⟩⟩,⟨⟨Z723,(R u48 Z2402 48),Z6747,(R Z7775 u99 99)⟩,⟨(R u96 Z1236 96),(R u118 Z2869 118),(R Z6946 u83 83),(R u96 Z1236 96)⟩,⟨(R u96 Z1652 96),Z3260,(R Z7226 u83 83),(R u96 Z1652 96)⟩,⟨Z2138,Z3771,(R Z7531 u99 99),Z2138⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z2156,Z3821,(R Z7538 u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2431 112),(R Z6755 u99 99),(R Z7792 u99 99)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u113 Z2927 113),(R Z6961 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3300 96) 112),(R (R Z7239 u89 89) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u3 (R u1 Z104 1) 3),Z2218,Z3877,(R Z7595 u83 83)⟩,⟨Z992,(R u118 (R u113 Z2549 113) 118),Z6802,Z992⟩,⟨Z1374,(R (R Z3020 u51 51) u57 57),(R Z7006 u99 99),Z1374⟩,⟨(R (R Z1897 u5 5) u33 33),Z3491,(R (R (R Z7321 u75 75) u83 83) u89 89),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z346,Z2307,Z5625,(R Z7620 u83 83)⟩,⟨Z1095,(R u49 Z2693 49),Z6844,Z1095⟩,⟨Z1506,Z3105,(R Z7100 u83 83),Z1506⟩,⟨Z2017,Z3561,(R (R Z7364 u75 75) u99 99),Z2017⟩⟩,⟨⟨Z618,Z2343,(R (R Z6416 u83 83) u99 99),(R (R Z7688 u89 89) u99 99)⟩,⟨Z1189,(R Z2810 u51 51),(R Z6904 u83 83),Z1189⟩,⟨(R u96 Z1600 96),(R Z3157 u117 117),(R Z7206 u99 99),(R u96 Z1600 96)⟩,⟨Z2083,Z3701,(R (R Z7490 u83 83) u89 89),Z2083⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z2170,Z3842,(R (R (R Z7579 u83 83) u89 89) u99 99)⟩,⟨Z894,(R u112 Z2436 112),(R Z6765 u75 75),Z894⟩,⟨Z1315,(R Z2942 u89 89),(R Z6967 u83 83),Z1315⟩,⟨(R u3 Z1774 3),Z3318,(R Z7262 u99 99),(R u3 Z1774 3)⟩⟩,⟨⟨Z247,(R (R Z2240 u75 75) u99 99),Z4835,(R (R Z7599 u83 83) u99 99)⟩,⟨(R Z1038 u83 83),(R u118 (R u113 Z2553 113) 118),(R (R Z6809 u83 83) u99 99),(R Z1038 u83 83)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z3035,Z7050,(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z1924,Z3506,(R (R Z7325 u75 75) u83 83),Z1924⟩⟩,⟨⟨Z380,Z2319,Z5640,(R Z7630 u83 83)⟩,⟨Z1122,(R u49 Z2700 49),(R Z6852 u99 99),Z1122⟩,⟨(R Z1518 u89 89),Z3134,(R Z7105 u83 83),(R Z1518 u89 89)⟩,⟨(R Z2028 u99 99),Z3614,(R (R Z7369 u75 75) u99 99),(R Z2028 u99 99)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u112 Z2375 112),(R Z6571 u99 99),(R (R Z7704 u89 89) u99 99)⟩,⟨(R Z1200 u83 83),(R (R Z2834 u115 115) u117 117),(R Z6918 u75 75),(R Z1200 u83 83)⟩,⟨(R u96 Z1607 96),(R u118 Z3192 118),(R (R Z7218 u83 83) u99 99),(R u96 Z1607 96)⟩,⟨Z2115,Z3735,(R Z7494 u83 83),Z2115⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z2185,Z3852,(R (R Z7584 u83 83) u89 89)⟩,⟨(R u66 Z923 66),(R u112 Z2474 112),(R Z6771 u75 75),(R u66 Z923 66)⟩,⟨Z1333,Z2962,(R Z6973 u99 99),Z1333⟩,⟨Z1822,Z3375,Z7275,Z1822⟩⟩,⟨⟨Z267,(R u112 Z2269 112),Z5095,(R (R Z7604 u83 83) u99 99)⟩,⟨Z1044,(R u113 Z2557 113),(R Z6814 u83 83),Z1044⟩,⟨Z1466,Z3052,(R (R Z7059 u75 75) u99 99),Z1466⟩,⟨(R u118 Z1956 118),Z3524,(R (R Z7330 u75 75) u83 83),(R u118 Z1956 118)⟩⟩,⟨⟨Z459,Z2332,Z5835,Z7645⟩,⟨(R u118 Z1131 118),(R u118 Z2778 118),Z6861,(R u118 Z1131 118)⟩,⟨(R u32 Z1535 32),Z3143,(R Z7128 u99 99),(R u32 Z1535 32)⟩,⟨(R u112 Z2058 112),Z3639,(R (R Z7414 u83 83) u99 99),(R u112 Z2058 112)⟩⟩,⟨⟨Z697,(R u112 Z2386 112),Z6728,(R Z7738 u99 99)⟩,⟨(R u96 Z1229 96),Z2840,(R Z6926 u75 75),(R u96 Z1229 96)⟩,⟨(R u96 Z1645 96),Z3248,(R Z7223 u83 83),(R u96 Z1645 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z3765,(R Z7500 u83 83),(R (R Z2134 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z2203,Z3866,(R Z7590 u83 83)⟩,⟨(R u3 Z953 3),(R u112 Z2487 112),(R Z6793 u83 83),(R u3 Z953 3)⟩,⟨(R Z1358 u89 89),Z2993,(R Z7001 u99 99),(R Z1358 u89 89)⟩,⟨Z1871,Z3420,(R (R Z7307 u75 75) u83 83),Z1871⟩⟩,⟨⟨(R u66 Z290 66),(R u112 Z2280 112),Z5156,(R Z7614 u83 83)⟩,⟨Z1070,(R (R Z2650 u50 50) u51 51),(R Z6820 u99 99),Z1070⟩,⟨Z1486,Z3100,(R (R Z7096 u83 83) u89 89),Z1486⟩,⟨Z1977,Z3555,(R (R Z7353 u75 75) u99 99),Z1977⟩⟩,⟨⟨(R u3 Z517 3),Z2338,(R (R Z6244 u75 75) u83 83),(R Z7657 u99 99)⟩,⟨Z1161,(R u118 (R Z2783 u117 117) 118),Z6881,Z1161⟩,⟨(R u96 Z1556 96),(R Z3152 u117 117),(R Z7144 u99 99),(R u96 Z1556 96)⟩,⟨(R u112 Z2070 112),Z3665,(R Z7422 u83 83),(R u112 Z2070 112)⟩⟩,⟨⟨(R Z773 u75 75),(R u48 Z2406 48),(R Z6748 u75 75),(R Z7778 u99 99)⟩,⟨(R u96 Z1241 96),(R u118 Z2878 118),(R Z6948 u89 89),(R u96 Z1241 96)⟩,⟨(R u96 Z1658 96),Z3262,Z7228,(R u96 Z1658 96)⟩,⟨Z2141,Z3773,(R Z7532 u99 99),Z2141⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12814 ok12814)
