import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33272 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3490073) (lf 84671522357256) (lf 2113540)) (node (lf 95119098552453) (lf 9297861658262689251352) (lf 8707809041183276679190) (lf 95119098552453)) (node (lf 118211393167559) (lf 8043708244528061857822) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 9372081032898448162936) (lf 1056857) (lf 1056857))) (node (node (lf 7379454317793767399556) (lf 3195211) (lf 10334978060) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 7379535382582227583000) (lf 8560199067492894195748) (lf 90673421238059478307602444)) (node (lf 129756332400842) (lf 8855364989270316662824) (lf 129756332400842) (lf 129756332400842)) (node (lf 1941739) (lf 1157507577135939598) (lf 1941739) (lf 1941739))) (node (node (lf 10182981059645553156100) (lf 3383707) (lf 7453178238191565750286) (lf 10182981059645553156100)) (node (lf 12416622757) (lf 7527046286976412385308) (lf 8781695123058330501190) (lf 12416622757)) (node (lf 48933972369477) (lf 7822347324439237607470) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074417) (lf 141297579900954) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194820747) (lf 8043492064049366286352) (lf 7748371182666264117268) (lf 120407194820747)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 8043735281518988918842) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002892771967038) (lf 945864782056669254) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 8707610875103090622472) (lf 2483200005)) (node (lf 100617059377319) (lf 9297870665461944008728) (lf 127553684439066) (lf 100617059377319)) (node (lf 57729259987013) (lf 9372062969021915398174) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 725164211529007112) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3539285) (lf 1062940778772611084) (lf 43433863553039)) (node (lf 131403519221927) (lf 8043708241229526974488) (lf 91267384508454) (lf 131403519221927)) (node (lf 131405666967751) (lf 7527055302971760164908) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 88520216461326) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 981891931620196380) (lf 7453232281387094294542) (lf 47832447000599)) (node (lf 3825655849) (lf 8043591149838238384156) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 9372026949020989390894) (lf 48934106587159) (lf 48934106587159)) (node (lf 15369674933) (lf 11141390374) (lf 15369674933) (lf 15369674933))) (node (node (lf 85835946946058649289785356) (lf 7600842263873569800208) (lf 130851816718356) (lf 85835946946058649289785356)) (node (lf 12819292335) (lf 8855193846986918133790) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 9298113886230101524552) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1157554860700041298) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 8707773004689676255240) (lf 13356032135)) (node (lf 22542605918217) (lf 6420241640352802766872) (lf 1044919783864991770) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 7600869298665473605672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876133) (lf 88520215609356) (lf 1876133) (lf 1876133))) (node (node (lf 113811198828687) (lf 3178861) (lf 1062958370958917644) (lf 113811198828687)) (node (lf 7583703085) (lf 9372062965723380514840) (lf 129755660517446) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 7896134299634698403884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740367253582) (lf 1157554856539291668) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 963870386419851398) (lf 1135039060579942512) (lf 78073244975118) (lf 963870386419851398)) (node (lf 16711622825) (lf 9150422815860589019164) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 8855337975369133785142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 13288874054) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 7822320286348798918672) (lf 6125057705276382412822) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 6862999530218191224862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 9298239989218691383372) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 945830694041518088) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 78073244532748) (lf 92919001325703)) (node (lf 128104447402121) (lf 9371729699350954491928) (lf 129753378816036) (lf 128104447402121)) (node (lf 8634058123378647646346) (lf 7822257249148155150376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 108862456250380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 81373390077966) (lf 82209907429036952849055752)) (node (lf 1523892) (lf 9297870667660967264284) (lf 15838658668) (lf 1523892)) (node (lf 14027432081) (lf 7527091332868290822190) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762366017710) (lf 141297311465494) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 6051207677487115059220) (lf 32437673631771)) (node (lf 4094074925) (lf 9371864809538799108124) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 9150548930943806783542) (lf 14564384981) (lf 14564384981)) (node (lf 139654890078394) (lf 15973228654) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 270367) (lf 9298122862643030704144) (lf 747680009434742806) (lf 270367)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 9298122900026426048596) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 6051198663690790535176) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 8559982879317617229832) (lf 1138823)) (node (lf 810742502202318980) (lf 6420178589958019465240) (lf 7305649328194964455450) (lf 810742502202318980)) (node (lf 118210990497927) (lf 9371873817837565493278) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194915959185433296928) (lf 88521021857818) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 111061010333835) (lf 3375437) (lf 747687700647411724) (lf 111061010333835)) (node (lf 1062952877965025444) (lf 7527172385566955733016) (lf 945846089620799524) (lf 1062952877965025444)) (node (lf 1695823) (lf 7896161319033439420456) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 747686058359308302) (lf 1925323) (lf 1925323))) (node (node (lf 117110136316053) (lf 3506559) (lf 6125057700878335901710) (lf 117110136316053)) (node (lf 65425170161687) (lf 6862972507520915324956) (lf 8781596046065551425610) (lf 65425170161687)) (node (lf 102762089264516544363790356) (lf 9150512897748741242926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014928) (lf 11007172644) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981871590655615114) (lf 7600815242275805528080) (lf 91269397528596) (lf 981871590655615114)) (node (lf 8523341883) (lf 9372062967922403770396) (lf 8523341883) (lf 8523341883)) (node (lf 14832853147) (lf 9298140900131284402234) (lf 14832853147) (lf 14832853147)) (node (lf 17114587327) (lf 1157554859894734918) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 111059801817096) (lf 11074084997)) (node (lf 127005875314855) (lf 6715371531134182948888) (lf 891797393312874522) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 6641611585233067819048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 10805641224) (lf 1892581) (lf 1892581))) (node (node (lf 9961593105864873607183) (lf 3318163) (lf 14093533196) (lf 9961593105864873607183)) (node (lf 855780697969049742) (lf 9371873814539030609944) (lf 8707809049979369701414) (lf 855780697969049742)) (node (lf 131405532717255) (lf 7896026213243641315372) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 1157509776561881108) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044239291973655) (lf 1080971124227833896) (lf 9530015758) (lf 10256777044239291973655)) (node (lf 8120639541) (lf 7822239228152575868956) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 8043618184630142189620) (lf 47834326425623) (lf 47834326425623)) (node (lf 136354744402100) (lf 945847192018108454) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 85837127663781805736230924) (lf 9297942718657935556624) (lf 81371779858452) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 9298239987019668127816) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 1157555961688080488) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 1062924286769856520) (lf 22541129293829)) (node (lf 57728185999397) (lf 6641611576436974796824) (lf 7305658340891777351716) (lf 57728185999397)) (node (lf 1486237360290627659) (lf 9150395800859894513704) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 88520752545804) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174410) (lf 3285391) (lf 111058593857548) (lf 7600842271574581174410)) (node (lf 11879702701) (lf 6420178592157042720796) (lf 127556905664586) (lf 11879702701)) (node (lf 5436465169) (lf 7896161321232462676012) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735783) (lf 10805755926) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945346069) (lf 5829855753602429288464) (lf 7748542316153569624078) (lf 48929945346069)) (node (lf 1414164371881811994) (lf 7600959364060951412764) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 999917328870719638) (lf 8855355989767643299894) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070709319761976) (lf 17248632906) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86440483642843358226989070) (lf 9298059812248247402512) (lf 7453223278585886048278) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 7600878300367170224158) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 7896161339924160348238) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 74774709633032) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 81368424022028) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 7896017195049270280216) (lf 909817289648930852) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 7600959370658021179432) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 115454224113676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 936845490254913678) (lf 3506553) (lf 8707529813608332689422) (lf 936845490254913678)) (node (lf 11363464596172608667668) (lf 6715371533333206204444) (lf 945866977925742660) (lf 11363464596172608667668)) (node (lf 1728595) (lf 8043618181331607306286) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 10335035418) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982769180699) (lf 7895909104260166680592) (lf 7305586274501646270484) (lf 1270046982769180699)) (node (lf 8389107757) (lf 8855364982673246896156) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 9298239977124063477814) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 2105462) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 5829873772398985314328) (lf 115458787917846) (lf 1319071)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 9372026969911710318676) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 7748299118475156291592) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 7453223270889304653832) (lf 1089541)) (node (lf 1026919682631049348) (lf 7379409281792660979736) (lf 738675009203240986) (lf 1026919682631049348)) (node (lf 8486466157489772093634) (lf 9298122870339612098590) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105567) (lf 88519812939784) (lf 2105567) (lf 2105567))) (node (node (lf 42334217805837) (lf 3359055) (lf 945846087204503564) (lf 42334217805837)) (node (lf 1062952877965025444) (lf 8043681219631762702360) (lf 108862791794726) (lf 1062952877965025444)) (node (lf 43435743043599) (lf 8855401018067335692328) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 88520216051726) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733705035423876) (lf 878288798956634136) (lf 7453223274187839537166) (lf 810733705035423876)) (node (lf 12416639127) (lf 7822203199355556839452) (lf 8781713139655863271498) (lf 12416639127)) (node (lf 14564368595) (lf 8855392014166615818286) (lf 14564368595) (lf 14564368595)) (node (lf 9445818463007429755056) (lf 1157536165915082788) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286173) (lf 9297915697060171284496) (lf 8707610881700160389140) (lf 1286173)) (node (lf 4228243487) (lf 6715371534432717832222) (lf 4228243487) (lf 4228243487)) (node (lf 14967070923) (lf 9150503904843137646664) (lf 14967070923) (lf 14967070923)) (node (lf 1056893) (lf 1044946175029739594) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 130851011411976) (lf 10134560903)) (node (lf 819750800968704134) (lf 7600815246673852039192) (lf 1071941381092048922) (lf 819750800968704134)) (node (lf 128107668906183) (lf 7822203205952626606120) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 1157533965012746248) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3473761) (lf 966668) (lf 113809185431691)) (node (lf 8781505959783715618958) (lf 8043744270026546003992) (lf 14093533252) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 7527172396562072010796) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007368015970476) (lf 9932382228) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171548823) (lf 1080971125167358006) (lf 127552879132686) (lf 118208171548823)) (node (lf 12416639157) (lf 9297978754052024352796) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 8855355988668131672116) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 1157554857747251238) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939732) (lf 7896026197850478526480) (lf 8560235087493820203028) (lf 8117414157133615939732)) (node (lf 516145) (lf 9371720695450234617886) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 8855365009061525962828) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 141303217045614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3277119) (lf 747675606019325964) (lf 40134926016521)) (node (lf 97318121824421) (lf 7527055291976643887128) (lf 8707610890496253411364) (lf 97318121824421)) (node (lf 120410416455883) (lf 7822239234749645635624) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 141298250317836) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3408241) (lf 1062977062656868364) (lf 9346855575561)) (node (lf 11879686313) (lf 7379409283991684235292) (lf 127557442535506) (lf 11879686313)) (node (lf 7583965257) (lf 9298140892434703007788) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 909815645481811990) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 7600743184681767469072) (lf 8560235084195285319694) (lf 84122774184073)) (node (lf 1564859) (lf 8855337961075482624028) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 8855364996966898057270) (lf 8120901719) (lf 8120901719)) (node (lf 17114833131) (lf 17248698450) (lf 17114833131) (lf 17114833131))) (node (node (lf 105014031999119) (lf 7896134284241535614992) (lf 738672810179985430) (lf 105014031999119)) (node (lf 1548449) (lf 9150404802561591132190) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 9298122896727891165262) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 78074452492296) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 693636807732150284) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 7600878297068635340824) (lf 90167872880676) (lf 8560118009301034107016)) (node (lf 59929625468997) (lf 8855337967672552390696) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789159081) (lf 127554154201100) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 15944596496389) (lf 3375485) (lf 82472901722126) (lf 15944596496389)) (node (lf 12416622741) (lf 7822176177757792567324) (lf 127551268520004) (lf 12416622741)) (node (lf 6107619411) (lf 7896107279136445759534) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 945844442769276954) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270064576834289691) (lf 9371648630159615164432) (lf 84672327663636) (lf 1270064576834289691)) (node (lf 12685107357) (lf 8855392004271011168284) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 7822320309438543102010) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498287898684) (lf 127554154201156) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1351717) (lf 6862891440528599253016) (lf 10067296278) (lf 1351717)) (node (lf 1459212463588810756) (lf 8855337962174994251806) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587295) (lf 9372026971011221946454) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 6051207670890045292552) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 4630585349) (lf 3490079) (lf 91268592222216) (lf 4630585349)) (node (lf 1324087980348211239) (lf 7895918115857467949080) (lf 10335322138) (lf 1324087980348211239)) (node (lf 8486466157489704943750) (lf 9298140884738121613342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 725160912994074632) (lf 2105565) (lf 2105565))) (node (node (lf 9887797121271134789636) (lf 3391829) (lf 11140382732) (lf 9887797121271134789636)) (node (lf 61027123585063) (lf 9371846792941266337816) (lf 129753513033766) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 9298239969427482083368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329504812) (lf 1044923633766301710) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954862087519248516) (lf 981891931351760920) (lf 8781388847497343172622) (lf 954862087519248516)) (node (lf 105015642742935) (lf 9297942725255005323292) (lf 1062977063327989864) (lf 105015642742935)) (node (lf 14295916693) (lf 9298122879135705120814) (lf 14295916693) (lf 14295916693)) (node (lf 16711852213) (lf 1157555957124677668) (lf 16711852213) (lf 16711852213))) (node (node (lf 33537051025421) (lf 7600833256674315042832) (lf 111060607123476) (lf 33537051025421)) (node (lf 12819325111) (lf 7600815249972386922526) (lf 12819325111) (lf 12819325111)) (node (lf 14698569883) (lf 9298086864632337252424) (lf 14698569883) (lf 14698569883)) (node (lf 2105597) (lf 1157555959674814538) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3522857) (lf 1044909887320522760) (lf 11208351879)) (node (lf 1035927981531652230) (lf 8855193843688383250456) (lf 8560235090792355086362) (lf 1035927981531652230)) (node (lf 1044953874766045382) (lf 9297942731852075089960) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908965) (lf 1157552656710696968) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955787) (lf 3178857) (lf 129749620391948) (lf 113810124955787)) (node (lf 3288719401) (lf 9371909843336049639448) (lf 966724) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 8043699245025388494892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 891801246838079508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 819742003801809030) (lf 963880284506996808) (lf 945833992576860174) (lf 819742003801809030)) (node (lf 12416622761) (lf 7600896313666168111132) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 8043618185729653817398) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 557089) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044242358287) (lf 7379535378184181071888) (lf 6051225692985136201750) (lf 17044242358287)) (node (lf 466993) (lf 7822203200455068467230) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 9298122895628379537484) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 747672307484426248) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083657170948) (lf 3440961) (lf 909805195020582924) (lf 9740205152083657170948)) (node (lf 97318121824393) (lf 8043564126041450856472) (lf 108862657576996) (lf 97318121824393)) (node (lf 120410416439435) (lf 9150404808059149271080) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500509225) (lf 1318924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 3506545) (lf 129750291808268) (lf 44531361898505)) (node (lf 16174686377) (lf 7895918118056491204636) (lf 129757942218856) (lf 16174686377)) (node (lf 14027448521) (lf 9298276000423524368428) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452463) (lf 1157552657650221078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7969822190145161576596) (lf 9297843639466133225488) (lf 8781695092272004923406) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 8043699236229295472668) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 8855392018564662329398) (lf 5973385241) (lf 5973385241)) (node (lf 16980336827) (lf 15838576673) (lf 16980336827) (lf 16980336827))) (node (node (lf 8191210140627843104918) (lf 7896161305839299887120) (lf 7453232285785140805654) (lf 8191210140627843104918)) (node (lf 2105529) (lf 7600896314765679738910) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 9372026966613175435342) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 7748272096877392019464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379382255801213173892) (lf 3457353) (lf 945838390622994444) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 8855256894083166552088) (lf 8707755005684329529380) (lf 59927477723173)) (node (lf 130306155323595) (lf 8855355982071061905448) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 17247944716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 3473789) (lf 8559964868217642598414) (lf 46732801187861)) (node (lf 1548469) (lf 9297915703657241051164) (lf 8560199086184591867974) (lf 1548469)) (node (lf 117661972979906) (lf 9298059828740921819182) (lf 117661972979906) (lf 117661972979906)) (node (lf 111225898279994892218925104) (lf 1157554856941944858) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 102814874558603) (lf 7379409277394614468624) (lf 90169885884436) (lf 102814874558603)) (node (lf 16980091061) (lf 9298122869240100470812) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 9150485882748046737466) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 17247944772) (lf 2089087) (lf 2089087))) (node (node (lf 1315075283132653572) (lf 7822122132363240767512) (lf 7748524306153106620438) (lf 1315075283132653572)) (node (lf 1468220762757857351) (lf 8043699237328807100446) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778273) (lf 9372026973210245202010) (lf 778273) (lf 778273)) (node (lf 3375385) (lf 8559964864919107715080) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 693629113969360904) (lf 1106053)) (node (lf 125905692598437) (lf 9371648634557661675544) (lf 1044917584841736214) (lf 125905692598437)) (node (lf 127007486189767) (lf 8855364983772758523934) (lf 127007486189767) (lf 127007486189767)) (node (lf 729121) (lf 10805583884) (lf 729121) (lf 729121))) (node (node (lf 10403045515) (lf 3244363) (lf 84666958954508) (lf 10403045515)) (node (lf 130304007577765) (lf 7600896311467144855576) (lf 8781559996377811468324) (lf 130304007577765)) (node (lf 1062970472298815690) (lf 9150512894450206359592) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 725164211931660302) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 3408255) (lf 8707556835206096961550) (lf 99516339658901)) (node (lf 12148056213) (lf 7895981168451274506268) (lf 1071965570885075014) (lf 12148056213)) (node (lf 46734814781461) (lf 7896134300734210031662) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 747687708901818404) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073901723) (lf 6420223621556246741008) (lf 8560027921910960783380) (lf 120409073901723)) (node (lf 4228341815) (lf 9371927859933582409756) (lf 4228341815) (lf 4228341815)) (node (lf 14832853203) (lf 9371909862027747311674) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711701987074490430) (lf 1157540566243360838) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 8781397851398063046664) (lf 4630683653)) (node (lf 96218610196615) (lf 9371657641756916432920) (lf 129752707727386) (lf 96218610196615)) (node (lf 40136939708425) (lf 9372080983420424912926) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 738678858701897736) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3359063) (lf 557068) (lf 43433863667727)) (node (lf 131403519221903) (lf 8855364980474223640600) (lf 8560181054193896308774) (lf 131403519221903)) (node (lf 114912858267791) (lf 8043564137036567134252) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 141296774594574) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 878304192522305566) (lf 8560036925811680657422) (lf 47832447049751)) (node (lf 3825655833) (lf 6863008536317934354460) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 9372062977818008420398) (lf 65426915254343) (lf 65426915254343)) (node (lf 138555109966036) (lf 17248337958) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 85837127537679366701088780) (lf 7822203192758487072784) (lf 9933078548) (lf 85837127537679366701088780)) (node (lf 12819292319) (lf 9150341752166807830558) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 8855401035659521736776) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 115459526410322) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 909801899438981128) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7379472332187444281368) (lf 1062934182374506522) (lf 57727112241189)) (node (lf 1044953874766045320) (lf 7822230227550390878248) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040927463) (lf 141296773742604) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 945866977925742604) (lf 6420178585566483398790)) (node (lf 3288670225) (lf 9372080980121890029592) (lf 130855172161606) (lf 3288670225)) (node (lf 1712209) (lf 8855364991469339918380) (lf 1712209) (lf 1712209)) (node (lf 1648379043718479918) (lf 725164212468531222) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1253401) (lf 1144046259834699888) (lf 7748524301755060109326) (lf 1253401)) (node (lf 16711622809) (lf 9297996768450533867548) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176150) (lf 9150485880549023481910) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 66528440295481) (lf 17248600134) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52231030431771) (lf 7896107262643771342864) (lf 90170020102166) (lf 52231030431771)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9372026965513663807564) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 1044909887320064008) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 738671705165299724) (lf 110511187370119)) (node (lf 101716168319113) (lf 6715425574329711493144) (lf 130852890460196) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 7896044225443127574568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 108860308766732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316511015049) (lf 3424633) (lf 666610814739972110) (lf 97316511015049)) (node (lf 1523894) (lf 9371657643955939688476) (lf 15972876398) (lf 1523894)) (node (lf 16174948553) (lf 7896026214343152943150) (lf 16174948553) (lf 16174948553)) (node (lf 8855513644349823500462) (lf 738678859909857306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50029859676187) (lf 7379400270195359711248) (lf 6124994653782087483412) (lf 50029859676187)) (node (lf 4094074909) (lf 7822347314543632957468) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 9298122883533751631926) (lf 14564384969) (lf 14564384969)) (node (lf 139654889947322) (lf 17248927854) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 270365) (lf 9298239956233342550032) (lf 10066886678) (lf 270365)) (node (lf 1630403) (lf 9150422816960100646942) (lf 1630403) (lf 1630403)) (node (lf 17114587355) (lf 9371909876321398472788) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 6124985639985762959368) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 90169080578056) (lf 1597575)) (node (lf 1026919682631073957) (lf 6641539518842936737816) (lf 7748371185964799000602) (lf 1026919682631073957)) (node (lf 127007083520135) (lf 7896161313535881281566) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827037) (lf 1319041) (lf 1827037) (lf 1827037))) (node (node (lf 24740957921293) (lf 3391821) (lf 11006148620) (lf 24740957921293)) (node (lf 129754184655012) (lf 7600959361861928157208) (lf 8781695104366632828964) (lf 129754184655012)) (node (lf 44535523139599) (lf 8855392010868080934952) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 9529729038) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 3539327) (lf 90169483231246) (lf 99516339626117)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 8707908148962381332554) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 9298086850338686091310) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445818464107210014896) (lf 17248321572) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 981886983952629915) (lf 7822176171160722800656) (lf 747678906567671828) (lf 981886983952629915)) (node (lf 4228309039) (lf 9372080982320913285148) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 9371927876426256826426) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708313116862) (lf 1157555959406379078) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 115457848393736) (lf 11074183301)) (node (lf 127004935774343) (lf 6862945483724127797272) (lf 945840589646626842) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 6715398561528040243240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925349) (lf 88519813398536) (lf 1925349) (lf 1925349))) (node (node (lf 1216014783430770703) (lf 3375457) (lf 15570108428) (lf 1216014783430770703)) (node (lf 1071961176731410598) (lf 7896161310237346398232) (lf 8707908129171172032550) (lf 1071961176731410598)) (node (lf 113813078204559) (lf 9371765739143089799212) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 1157515274120101908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1252047979033067543) (lf 963877534318641198) (lf 108861181181966) (lf 1252047979033067543)) (node (lf 3825541145) (lf 7896026204447548293148) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 7822320306140008218676) (lf 65426781003799) (lf 65426781003799)) (node (lf 138553767657652) (lf 1044926379994693665) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 103914386186389) (lf 7379508356586416799760) (lf 7453376399873705295892) (lf 103914386186389)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 9372026963314640552008) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 141302814392424) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133315338245) (lf 3473717) (lf 666610811518697484) (lf 40133315338245)) (node (lf 57727112224777) (lf 6715398552731947221016) (lf 7453232293481722200100) (lf 57727112224777)) (node (lf 181424653697099) (lf 9371756729744811786280) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040911015) (lf 141297310679052) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174406) (lf 3309935) (lf 1044950569250865164) (lf 7600842271574581174406)) (node (lf 11879702697) (lf 6641539521041959993372) (lf 129755928952906) (lf 11879702697)) (node (lf 5436448841) (lf 9371900847131911159852) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058063) (lf 17248206870) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252200188107210772) (lf 6198790635077291409424) (lf 8560199055398266290190) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 7822320292945868685340) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 9298077847537477845046) (lf 1777753) (lf 1777753)) (node (lf 16712016089) (lf 14093533217) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664234464075638292494) (lf 7600977371862391160848) (lf 7748371183765775745046) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 7896026205547059920926) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 8855392031758801862734) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 5460875831733246869512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 909808493555515404) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 6863008534118911098904) (lf 945846087204765732) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 7822320299542938452008) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 115459526115340) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 8781316789903305113614) (lf 7674638256168252850312)) (node (lf 1387141674337476628) (lf 6862945485923151052828) (lf 1044950569250865220) (lf 1387141674337476628)) (node (lf 50033618231379) (lf 7527172397661583638574) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 10805788698) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270064574955225115) (lf 8043483056850111528976) (lf 7748308132271480815636) (lf 1270064574955225115)) (node (lf 8389107741) (lf 9371873816738053865500) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 9372026953419035902006) (lf 16711885013) (lf 16711885013)) (node (lf 1711438235534458972) (lf 108862456250436) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 1319069) (lf 6198808653873847435288) (lf 127553416003606) (lf 1319069)) (node (lf 1459212463857270853) (lf 7822320294045380313118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9372081013107238862932) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 8559955857719852957704) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 7748371176069194350600) (lf 872488965)) (node (lf 1368103) (lf 7526983234382605828120) (lf 91269800181786) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9371909846634584522782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 141296371073032) (lf 1826977) (lf 1826977))) (node (node (lf 9887652997286160605188) (lf 3277139) (lf 1062939679260966924) (lf 9887652997286160605188)) (node (lf 1433647) (lf 8855337958876459368472) (lf 111061815083046) (lf 1433647)) (node (lf 61028197556239) (lf 9150548923247225389096) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 891801246435426318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848893111279748) (lf 878294296514854936) (lf 7748371179367729233934) (lf 954848893111279748)) (node (lf 12819292327) (lf 7895990175650529263644) (lf 1071967769908330570) (lf 12819292327)) (node (lf 119311307530389) (lf 9298113871936450363438) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 1044925284308811812) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 6420241635954756255760) (lf 8781397857995132813332) (lf 15944730714125)) (node (lf 8523341871) (lf 6862945487022662680606) (lf 8523341871) (lf 8523341871)) (node (lf 14967070875) (lf 9298077857433082495048) (lf 14967070875) (lf 14967070875)) (node (lf 1056889) (lf 1157552661139882058) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 9127772168) (lf 11208302727)) (node (lf 1035927981531660455) (lf 7822176175558769311768) (lf 84670314741786) (lf 1035927981531660455)) (node (lf 119310502125705) (lf 7895990182247599030312) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925315) (lf 945844441561317384) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3490145) (lf 111055641018380) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 15570108484) (lf 1071961176664227982)) (node (lf 122609439662223) (lf 7600977387255553949740) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298226494919463764140) (lf 10805739540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 1144021519950659638) (lf 129751902421006) (lf 118209782161559)) (node (lf 12416639145) (lf 9371765730346996776988) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 9298239976024551850036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511255) (lf 1157555957258895398) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 9150404794865009737744) (lf 8707809040083765051412) (lf 990895282853224602)) (node (lf 516129) (lf 6862972508620426952734) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 9298086866831360507980) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 639585914816921608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 9529573388) (lf 40134926082057)) (node (lf 101716168335525) (lf 7600842268271616311320) (lf 8781397866791225835556) (lf 101716168335525)) (node (lf 113813212455051) (lf 7896026211044618059816) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 91270269943820) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854093) (lf 3441009) (lf 1071984262045827084) (lf 26939175854093)) (node (lf 11879686289) (lf 7526983236581629083676) (lf 129756465823826) (lf 11879686289)) (node (lf 5436416017) (lf 9371927868729675431980) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 945844442500841494) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307280507017) (lf 7822104113566684741648) (lf 8707809036785230168078) (lf 119307280507017)) (node (lf 12819325083) (lf 9150485866255372320796) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 9150512902146787754038) (lf 5973401625) (lf 5973401625)) (node (lf 17114833083) (lf 15570108449) (lf 17114833083) (lf 17114833083))) (node (node (lf 122608365592719) (lf 8043708236831480463376) (lf 91269531746326) (lf 122608365592719)) (node (lf 2105533) (lf 9297978755151535980574) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 9371909873022863589454) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 639585918440816648) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 10066509836) (lf 110512261177481)) (node (lf 1417261) (lf 7822239225953552613400) (lf 7453376408669798318116) (lf 1417261)) (node (lf 59928551661581) (lf 9150485872852442087464) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 141302814277644) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3391869) (lf 675618013994729486) (lf 29139004497941)) (node (lf 1515701) (lf 7895963154052764991516) (lf 129750291808324) (lf 1515701)) (node (lf 1522266157846528083) (lf 8043681231726390607918) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991999184944) (lf 1157540563290570778) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87421711769739) (lf 6198817656675055681552) (lf 693635711039127572) (lf 87421711769739)) (node (lf 16980091067) (lf 9371900838335818137628) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 7896107285733515526202) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498287898684) (lf 141302814277700) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 29140078370853) (lf 7379400274593406222360) (lf 891795194289618966) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 9150485867354883948574) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 9372062999808240975958) (lf 778333) (lf 778333)) (node (lf 3227927) (lf 6124994647185017716744) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1409392645) (lf 3522847) (lf 747672309497905160) (lf 1409392645)) (node (lf 161631296618535) (lf 8043492068447412797464) (lf 108861986488346) (lf 161631296618535)) (node (lf 1646665) (lf 9371927861033094037534) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 1157506477221642248) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 3424597) (lf 91264028819468) (lf 1171471)) (node (lf 61026049777679) (lf 7600977376260437671960) (lf 11141038118) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 9372026945722454507560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399271468) (lf 1044913187533422606) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1237015) (lf 878288799225069596) (lf 738668412133474318) (lf 1237015)) (node (lf 855785096552431766) (lf 9371729701549977747484) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368533) (lf 9371909855430677545006) (lf 14564368533) (lf 14564368533)) (node (lf 16980418773) (lf 90170758971428) (lf 16980418773) (lf 16980418773))) (node (node (lf 51129237069837) (lf 9371720687753653223440) (lf 115458653700116) (lf 51129237069837)) (node (lf 12819325103) (lf 7822176178857304195102) (lf 12819325103) (lf 12819325103)) (node (lf 14698504347) (lf 7896161336625625464904) (lf 14698504347) (lf 14698504347)) (node (lf 2105593) (lf 141300801126474) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 1062924286098440200) (lf 13355835527)) (node (lf 1384489) (lf 9150341748868272947224) (lf 8707809043382299934746) (lf 1384489)) (node (lf 972891882211819656) (lf 9371729708147047514152) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241445) (lf 1157554855733985288) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697611) (lf 3211625) (lf 7919403020) (lf 113811198697611)) (node (lf 3288719377) (lf 9298140881439586730008) (lf 111063962566726) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 8855355984270085161004) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574767) (lf 909815645347594260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963857191877664902) (lf 981894683016511560) (lf 1044913185855406094) (lf 963857191877664902)) (node (lf 12416622745) (lf 7822257242551085383708) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 7822320307239519846454) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 1318980) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696870935) (lf 8043618164838932889616) (lf 84672461881366) (lf 34636696870935)) (node (lf 1056825) (lf 8043564129339985739806) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 8855419052257054507084) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 9126903816) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 945833992576417804) (lf 84122371432583)) (node (lf 128104984289447) (lf 8855220865286147522584) (lf 111061680865316) (lf 128104984289447)) (node (lf 8634058124478226456770) (lf 9297978760649094119464) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361844068098120) (lf 2105356) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 5534689832924518449166) (lf 82209907356971112272592904)) (node (lf 16174686353) (lf 8043492070646436053020) (lf 130857453863016) (lf 16174686353)) (node (lf 16174948559) (lf 9372062976718496792620) (lf 16174948559) (lf 16174948559)) (node (lf 131407143362735) (lf 1157554856673509398) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7969822190145161576584) (lf 5829873768000938803216) (lf 1044913186795225102) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 8855355975473992138780) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 9298113876334496874550) (lf 8120901705) (lf 8120901705)) (node (lf 17114554555) (lf 15839010924) (lf 17114554555) (lf 17114554555))) (node (node (lf 8191210140627843104910) (lf 8855391997673941401616) (lf 7748380190965030502422) (lf 8191210140627843104910)) (node (lf 1450145) (lf 7822257243650597011486) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9372062995410194464846) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 8559928836122088685576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7379454313395251101828) (lf 3490121) (lf 1044917583901540364) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 9150404799263056248856) (lf 8781541981979301953572) (lf 59926403915789)) (node (lf 130306960629963) (lf 9298077839840896450600) (lf 130306960629963) (lf 130306960629963)) (node (lf 9150666052579047833768) (lf 725160913396727822) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182836931263069331460) (lf 3506557) (lf 84671925010446) (lf 10182836931263069331460)) (node (lf 12148056213) (lf 9371702679952213475356) (lf 8707773038774536716358) (lf 12148056213)) (node (lf 119860996235458) (lf 7600977388355065577518) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507192107241) (lf 1071945232335880218) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407060603019) (lf 7526983229984559317008) (lf 738671707312914452) (lf 120407060603019)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 8043699252721969889338) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975227999) (lf 1157536168196784198) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1315079681179164676) (lf 7895909108658213191704) (lf 8560181045397803286550) (lf 1315079681179164676)) (node (lf 179225630408775) (lf 8855355976573503766558) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 9298276037806919712880) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 675614718815289352) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1138821) (lf 3162395) (lf 7305604282303086018568) (lf 1138821)) (node (lf 99517145063557) (lf 6198817661073102192664) (lf 90170288537626) (lf 99517145063557)) (node (lf 113812943986823) (lf 9150512888952648220702) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056849) (lf 88520216551438) (lf 1056849) (lf 1056849))) (node (node (lf 13624270987) (lf 3293515) (lf 1062934181702746124) (lf 13624270987)) (node (lf 130304812884133) (lf 7896044216647034552344) (lf 909817292601770020) (lf 130304812884133)) (node (lf 129757137707210) (lf 9298086847040151207976) (lf 129757137707210) (lf 129757137707210)) (node (lf 1958123) (lf 1157509776159227918) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 3441023) (lf 8781343811501069385742) (lf 117108525703317)) (node (lf 1499191) (lf 8043555121041219354652) (lf 8560235117180634153034) (lf 1499191)) (node (lf 48933972254741) (lf 8043708253324154880046) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 1157516374705487908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073868939) (lf 7379454313390888255504) (lf 8781388850795878055956) (lf 120409073868939)) (node (lf 4228341807) (lf 9298239962830412316700) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 8855419042361449857082) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114718431) (lf 1044943976006484038) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 9127362568) (lf 4630814725)) (node (lf 127005338443943) (lf 6420223625954293252120) (lf 130852219371546) (lf 127005338443943)) (node (lf 57729259986953) (lf 7527046293573482151976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 747672307484598280) (lf 1712289) (lf 1712289))) (node (node (lf 1215997190170869775) (lf 3359067) (lf 13288128524) (lf 1215997190170869775)) (node (lf 131404458746023) (lf 9150512885654113337368) (lf 8707755006783841157158) (lf 131404458746023)) (node (lf 131405666967695) (lf 9371729710346070769708) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 725162013311025172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252030385236410391) (lf 981891931754414110) (lf 8707610878401625505806) (lf 1252030385236410391)) (node (lf 8120639543) (lf 7379517370382741323804) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 9372080992216517935150) (lf 52232641470487) (lf 52232641470487)) (node (lf 138555109966004) (lf 141298384797734) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 85837127663781805736280084) (lf 7895990169053459496976) (lf 909808493555908628) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 9297915704756752678942) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 9150548940839411433544) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 141301337997394) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3506479) (lf 8781596009781667708936) (lf 1122313)) (node (lf 57727112241161) (lf 7527046284777389129752) (lf 91270471270436) (lf 57727112241161)) (node (lf 1663051) (lf 7896017203845363302440) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 88520618311692) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 1044946171204288524) (lf 7600770206283894702214)) (node (lf 7583703081) (lf 6198817663272125448220) (lf 13288521798) (lf 7583703081)) (node (lf 5436465225) (lf 9298086849239174463532) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740299874350) (lf 738678859641421846) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 13745439023113) (lf 1144052856904466556) (lf 8560181040999756775438) (lf 13745439023113)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 9298059833138968330294) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872528070710259286072) (lf 13556596769) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696838159) (lf 8855337954478412857360) (lf 738672806824542230) (lf 34636696838159)) (node (lf 1564857) (lf 8043591150937750011934) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 9298276018015710412876) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 1062924286097981448) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432581) (lf 3195205) (lf 747678904554258444) (lf 84122371432581)) (node (lf 128104447385737) (lf 7379508360984463310872) (lf 11006820388) (lf 128104447385737)) (node (lf 1679437) (lf 8043618178033072422952) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 111061479538700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559503) (lf 3449251) (lf 7453151216593801478158) (lf 114910844559503)) (node (lf 1482805) (lf 6420223628153316507676) (lf 945864778902454340) (lf 1482805)) (node (lf 14027399313) (lf 8855256906177794457646) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762365821102) (lf 747686059164614682) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 50031738724379) (lf 7600761199080276983824) (lf 82473304375316) (lf 50031738724379)) (node (lf 8389107765) (lf 7896134290838605381660) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 9371909859828724056118) (lf 16711885015) (lf 16711885015)) (node (lf 138554170359994) (lf 966689) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 270361) (lf 9372026932528314974224) (lf 108861718052886) (lf 270361)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 14967070879) (lf 8855419056655101018196) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 81372987424776) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 738665110243147784) (lf 1597579)) (node (lf 1026915284316102788) (lf 6715326495137909162008) (lf 8707601877799440515098) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 8043735266125826129950) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827033) (lf 141300800765985) (lf 1827033) (lf 1827033))) (node (node (lf 42333143965709) (lf 3457357) (lf 90164517175308) (lf 42333143965709)) (node (lf 129754989985965) (lf 7822320290746845429784) (lf 1044925281423130660) (lf 129754989985965)) (node (lf 52232104534087) (lf 9298113868637915480104) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930637) (lf 10805690382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 878285499884830736) (lf 738668408778031118) (lf 117110136348821)) (node (lf 11437260579666835849238) (lf 7527055294175667142684) (lf 8781695125257353756746) (lf 11437260579666835849238)) (node (lf 12544200348022960848916) (lf 9371873826633658515502) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107209818288) (lf 90168611078180) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 981886983818403978) (lf 7895963147455695224848) (lf 7305658332095684329492) (lf 981886983818403978)) (node (lf 4228309023) (lf 6420223629252828135454) (lf 4228309023) (lf 4228309023)) (node (lf 14967070931) (lf 9372026955618059157562) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 108862456643654) (lf 2105473) (lf 2105473)))) (node (node (node (lf 90169886703749) (lf 3260711) (lf 127552476479496) (lf 90169886703749)) (node (lf 100617059360903) (lf 7379454317788934766616) (lf 1044919782925172762) (lf 100617059360903)) (node (lf 128107132035271) (lf 7379481348182792060968) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 141296371531784) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3408225) (lf 15838576652) (lf 87420906365067)) (node (lf 1071953480082833550) (lf 8855392002071987912728) (lf 13288128580) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 7527109346167288709164) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298240007368016167084) (lf 747686058761961492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1252047979033116695) (lf 1080971124630487086) (lf 111060204470286) (lf 1252047979033116695)) (node (lf 8120639529) (lf 8043600157037493141532) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 7896107282434980642868) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 1044926383820439590) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572230805) (lf 7379517363785671557136) (lf 7748524305053594992660) (lf 121506572230805)) (node (lf 516157) (lf 7527046288075924013086) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 9372062992111659581512) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1157555961956515948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 675618010907656204) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 6862972505321892069400) (lf 7748380198661611896868) (lf 89464347826477860678582280)) (node (lf 181425459003467) (lf 7379517376979811090472) (lf 181425459003467) (lf 181425459003467)) (node (lf 15503777959) (lf 88521021014028) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574514024582) (lf 3342703) (lf 1062964968028782604) (lf 7600842271574514024582)) (node (lf 11879702673) (lf 6715326497336932417564) (lf 130855440597066) (lf 11879702673)) (node (lf 7583965261) (lf 9298122878036193493036) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 891801246972297238) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210760) (lf 6420151563962208682000) (lf 8707773007988211138574) (lf 84628054252200188107210760)) (node (lf 1548475) (lf 7896107269240841109532) (lf 1548475) (lf 1548475)) (node (lf 5973401685) (lf 9371864823832450269238) (lf 5973401685) (lf 5973401685)) (node (lf 16712016057) (lf 14094180434) (lf 16712016057) (lf 16712016057))) (node (node (lf 86441664369572614550765582) (lf 9298077826646756917264) (lf 8560027923010472411158) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 8043600158137004769310) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 8855401038958056620110) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 6051171642093026263048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 1062930883167813644) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 7379517368183718068248) (lf 1044925280483311652) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 7896107275837910876200) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 115457378631692) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936845490254913672) (lf 3187075) (lf 6051207674188580175886) (lf 936845490254913672)) (node (lf 11363464596172608667668) (lf 7379454319987958022172) (lf 1062964968028782660) (lf 11363464596172608667668)) (node (lf 5839167571) (lf 7600959373956556062766) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 17248239642) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404369013426501156891) (lf 8855139796094808195088) (lf 8559964871516177481748) (lf 10404369013426501156891)) (node (lf 12685107381) (lf 7896161312436369653788) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 9372062982216054931510) (lf 14564368537) (lf 14564368537)) (node (lf 1711438235534458940) (lf 141300532297796) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 1319065) (lf 6420169582758764707864) (lf 129752439291926) (lf 1319065)) (node (lf 11953868503918762827780) (lf 7896107270340352737310) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587343) (lf 9150666042126304673878) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 8781316786604770230280) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 8560027915313891016712) (lf 1409359877)) (node (lf 30239724216359) (lf 7600770210677578252312) (lf 747682205102555162) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 8855419026968287068190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 725157614459142152) (lf 1810649) (lf 1810649))) (node (node (lf 9887797112474236461060) (lf 3342675) (lf 1071946878649925644) (lf 9887797112474236461060)) (node (lf 26941189316623) (lf 9150485864056349065240) (lf 115459861659686) (lf 26941189316623)) (node (lf 61028197523471) (lf 9298122875837170237480) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441600868428) (lf 945844441963970574) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 954862087519273109) (lf 878297595049787416) (lf 8560027918612425900046) (lf 954862087519273109)) (node (lf 12819292311) (lf 8043564128240474112028) (lf 8781695129655400267858) (lf 12819292311)) (node (lf 14832804051) (lf 8855401021365870575662) (lf 14832804051) (lf 14832804051)) (node (lf 16980582613) (lf 1157552658589745188) (lf 16980582613) (lf 16980582613))) (node (node (lf 33537051025429) (lf 7379472327789397770256) (lf 9932668948) (lf 33537051025429)) (node (lf 8523341855) (lf 7379454321087469649950) (lf 8523341855) (lf 8523341855)) (node (lf 14698569931) (lf 8855365006862502707272) (lf 14698569931) (lf 14698569931)) (node (lf 1056881) (lf 1062960573539254346) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 909801896486141960) (lf 13355786375)) (node (lf 1035923583082487942) (lf 7895963151853741735960) (lf 7748524308352129875994) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 8855220874082240544808) (lf 128106595147913) (lf 128106595147913)) (node (lf 128658297356482) (lf 1044909887320236040) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 113809185431687) (lf 3514795) (lf 115454224400396) (lf 113809185431687)) (node (lf 1450033) (lf 9150548914451132366872) (lf 15838576708) (lf 1450033)) (node (lf 131405532684431) (lf 7822338316140471222316) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007367613317292) (lf 17248190484) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 981891933633462330) (lf 130851414065166) (lf 100615985488007)) (node (lf 12416639129) (lf 7379535384781250838556) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 9372026952319524274228) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 91270270599206) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224596) (lf 9297978747454954586128) (lf 1044916485330108436) (lf 990895282853224596)) (node (lf 499769) (lf 7379481342685233922078) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 8855392030659290234956) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 666607512983797768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277828) (lf 3375425) (lf 78069889089548) (lf 9740205143287027277828)) (node (lf 92919941079177) (lf 7822203197156533583896) (lf 747687706016137252) (lf 92919941079177)) (node (lf 120410282221707) (lf 8043600163634562908200) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 141298384551948) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 3457393) (lf 127551268519948) (lf 44531361898509)) (node (lf 16174686381) (lf 7600770212876601507868) (lf 130855977467986) (lf 16174686381)) (node (lf 7583965201) (lf 9150666019036560490540) (lf 7583965201) (lf 7583965201)) (node (lf 131407411798191) (lf 1157540563022135318) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6789122479188201341064) (lf 7895891089861657165840) (lf 945833994992893966) (lf 6789122479188201341064)) (node (lf 1532059) (lf 9298059818845317169180) (lf 1532059) (lf 1532059)) (node (lf 5973385289) (lf 9298086854736732602422) (lf 5973385289) (lf 5973385289)) (node (lf 16980467931) (lf 15570575464) (lf 16980467931) (lf 16980467931))) (node (node (lf 7010483411371519295630) (lf 9150512881256066826256) (lf 747680006079299606) (lf 7010483411371519295630)) (node (lf 1515697) (lf 7379535385880762466334) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 9150666037728258162766) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 7305550239107557474312) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 82467935666188) (lf 110512261243017)) (node (lf 26941055082509) (lf 7896026202248525037592) (lf 7748524313849688014884) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9298059825442386935848) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 141303082745868) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190542357) (lf 3416479) (lf 7453160223793056235534) (lf 46731190542357)) (node (lf 12685058213) (lf 8043537106642709839900) (lf 130849803452484) (lf 12685058213)) (node (lf 120410953392339) (lf 8855337970971087274030) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 1044923634571608090) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 102815008792731) (lf 6346391609265000529936) (lf 8707556838504631844884) (lf 102815008792731)) (node (lf 12685058221) (lf 8043744272225569259548) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 8043681238323460374586) (lf 1794139) (lf 1794139)) (node (lf 2072813) (lf 141303082745924) (lf 2072813) (lf 2072813))) (node (node (lf 10773132750418941878276) (lf 7526974227183351070744) (lf 945838390623371286) (lf 10773132750418941878276)) (node (lf 1630279) (lf 9298059819944828796958) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 9372081014206750490710) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 7305586267904576503816) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483134469) (lf 3178789) (lf 7305658325498614562824) (lf 2483134469)) (node (lf 161631833489447) (lf 8855148807692109463576) (lf 111061009776666) (lf 161631833489447)) (node (lf 44535120453701) (lf 9298239963929923944478) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 725162012505718792) (lf 1777873) (lf 1777873))) (node (node (lf 25840603766799) (lf 3473749) (lf 891803990382395404) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 7822347312344609701912) (lf 891803990382641190) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9372062974519473537064) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873069) (lf 1157552657113350158) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 878294296783290396) (lf 747675608032788494) (lf 30238650343447)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 990910679573217428) (lf 9150666020136072118318) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980418741) (lf 141298250989604) (lf 16980418741) (lf 16980418741))) (node (node (lf 33537050976269) (lf 7379481334988652527632) (lf 127553281785876) (lf 33537050976269)) (node (lf 12819325087) (lf 7895963155152276619294) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 8855392028460266979400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 1044950573076250706) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208417415) (lf 3440941) (lf 7748524298456525225992) (lf 11208417415)) (node (lf 26940786663461) (lf 9297915701458217795608) (lf 8781596019677272358938) (lf 26940786663461)) (node (lf 1044949476249747592) (lf 6715425583125804515368) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941733) (lf 88519813808136) (lf 1941733) (lf 1941733))) (node (node (lf 113810124955783) (lf 3309929) (lf 909835981346619404) (lf 113810124955783)) (node (lf 7583703087) (lf 9298239960631389061144) (lf 115462009143366) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 9150503889449974857772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 1044923634168954900) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419859607) (lf 954876383787122766) (lf 1062927584633323534) (lf 963870386419859607)) (node (lf 16711622837) (lf 8043618171436002656284) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 7896107283534492270646) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 2105412) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882915351) (lf 7527172381168909221904) (lf 693636810550755350) (lf 52228882915351)) (node (lf 401441) (lf 9297942726354516951070) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 9298140910026889052236) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 74771354189832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 1044913185854963724) (lf 92918464454791)) (node (lf 101716168335497) (lf 9150368770466037219352) (lf 115459727441956) (lf 101716168335497)) (node (lf 8043708269824413548682) (lf 9371765736944066543656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621357445551554600) (lf 10805084172) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 6051198666989325418510) (lf 82209907429036952849072140)) (node (lf 12550856885) (lf 8855148809891132719132) (lf 15570223208) (lf 12550856885)) (node (lf 14027432137) (lf 9372080991117006307372) (lf 14027432137) (lf 14027432137)) (node (lf 140203773255855) (lf 1157555956185153558) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7969822190145161560200) (lf 6198808649475800924176) (lf 8781713106670514438158) (lf 7969822190145161560200)) (node (lf 4094124061) (lf 9150503880653881835548) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 9371900852629469298742) (lf 5973286937) (lf 5973286937)) (node (lf 15772377275) (lf 17248911468) (lf 15772377275) (lf 15772377275))) (node (node (lf 8191210140627843072142) (lf 9298113855443775946768) (lf 8560036930209727168534) (lf 8191210140627843072142)) (node (lf 2105521) (lf 7896044219945569435678) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 9372081009808703979598) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 8707502788712033533960) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793297612932) (lf 3539273) (lf 1062931982679457804) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 9297978751853001097240) (lf 891802894092255268) (lf 59927477723149)) (node (lf 1062970472298815690) (lf 7822347321140702724136) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052578913616040) (lf 1157506477624295438) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981046451145187332) (lf 3539325) (lf 693632412504244238) (lf 10182981046451145187332)) (node (lf 1482917) (lf 6420241642551826022428) (lf 909835984299442246) (lf 1482917)) (node (lf 119861130453186) (lf 8855355985369596788782) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507192107217) (lf 1157555956453589018) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073885339) (lf 7822131135164449013776) (lf 7305649324896429572116) (lf 120409073885339)) (node (lf 16980091053) (lf 8855419025868775440412) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955625000986) (lf 8855355991966666555450) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 69826975227967) (lf 945864778902454305) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1315079681447600132) (lf 8043483061248158040088) (lf 7748542320551616135190) (lf 1315079681447600132)) (node (lf 179226167279687) (lf 9298077834343338311710) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 9372063014101892137072) (lf 1056861) (lf 1056861)) (node (lf 3424537) (lf 6051225685288554807304) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1597573) (lf 3195163) (lf 7748326140072920563720) (lf 1597573)) (node (lf 99517413499013) (lf 6346391613663047041048) (lf 738675005847797786) (lf 99517413499013)) (node (lf 127008023060679) (lf 9298086841542593069086) (lf 127008023060679) (lf 127008023060679)) (node (lf 663585) (lf 88520619204628) (lf 663585) (lf 663585))) (node (node (lf 13624369291) (lf 3342667) (lf 84670314397708) (lf 13624369291)) (node (lf 103365905588388) (lf 8043618169236979400728) (lf 8560235096289913225252) (lf 103365905588388)) (node (lf 129757137731789) (lf 9371873823335123632168) (lf 129757137731789) (lf 129757137731789)) (node (lf 16040943819) (lf 1157515273717448718) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 3473791) (lf 693632415859687438) (lf 117108257235077)) (node (lf 34638307581975) (lf 9371720694350722990108) (lf 8707809069770579001418) (lf 34638307581975)) (node (lf 51132995510293) (lf 8855364992568851546158) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057660081) (lf 11006148641) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 837756402579759242) (lf 7527028265980833103888) (lf 738671710668357652) (lf 837756402579759242)) (node (lf 4228341791) (lf 9372026939125384740892) (lf 4228341791) (lf 4228341791)) (node (lf 14832853195) (lf 9150566947541339553850) (lf 14832853195) (lf 14832853195)) (node (lf 17114718399) (lf 1157552660871446598) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 108860778528776) (lf 10000343173)) (node (lf 100616656707719) (lf 6641584554839210524696) (lf 10335731738) (lf 100616656707719)) (node (lf 57729259970569) (lf 8855211866882985787432) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 9127075848) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1216014782356914191) (lf 3473755) (lf 13556596748) (lf 1216014782356914191)) (node (lf 131403384938639) (lf 9298086838244058185752) (lf 8781541983078813581350) (lf 131403384938639)) (node (lf 122609439695047) (lf 7379508371979579588652) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307497500845) (lf 725164212334313492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1252047977422454807) (lf 963877533915988008) (lf 8781397854696597929998) (lf 1252047977422454807)) (node (lf 3825639449) (lf 7600878299267658596380) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 9371765743541136310324) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555109834932) (lf 909818394999078950) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 85837127663781805736280076) (lf 8043564121643404345360) (lf 945837291111743508) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 6420241643651337650206) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 9298122893429356281928) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 1157554862176436328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271621) (lf 3391797) (lf 8781695088973470040072) (lf 13745036271621)) (node (lf 31338833158153) (lf 7895981166252251250712) (lf 747687702660694052) (lf 31338833158153)) (node (lf 1486237360290627659) (lf 8043591156435308150824) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638257831) (lf 141297176444940) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 3244399) (lf 1062960569982205964) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 6346391615862070296604) (lf 115462277578826) (lf 7583703057)) (node (lf 7583965263) (lf 9371873825534146887724) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 10066599958) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301653) (lf 5756068777307456864272) (lf 891790799464349710) (lf 31337759301653)) (node (lf 172627486801979) (lf 7527172387765978988572) (lf 172627486801979) (lf 172627486801979)) (node (lf 999917878962077846) (lf 9371846809433940754486) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 113643749955258445145505848) (lf 13557309514) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882882575) (lf 9150485859658302554128) (lf 7305649325995941199894) (lf 52228882882575)) (node (lf 1564849) (lf 7379517371482252951582) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 9372081008709192351820) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 1071931485486940168) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 9932275724) (lf 92918464454789)) (node (lf 128104984289417) (lf 7600869289869380583448) (lf 891802890871013412) (lf 128104984289417)) (node (lf 59928551710789) (lf 7527172394363048755240) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 141300800765964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114910844559497) (lf 3473785) (lf 8559955861018387841038) (lf 114910844559497)) (node (lf 31339638464533) (lf 6641584557038233780252) (lf 1071965570347876420) (lf 31339638464533)) (node (lf 16174948497) (lf 9150404811357684154414) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762097385646) (lf 1157516374034399258) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50031738740763) (lf 7822122127965194256400) (lf 675621312529612820) (lf 50031738740763)) (node (lf 4094009373) (lf 8043708243428550230044) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 9150666024534118629430) (lf 14564384921) (lf 14564384921)) (node (lf 139653681987770) (lf 1319030) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 270353) (lf 9372080975723843518480) (lf 111060741341206) (lf 270353)) (node (lf 1728707) (lf 9371783745845017919518) (lf 1728707) (lf 1728707)) (node (lf 14967038159) (lf 9298239993616737894484) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 666607516205088776) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 106661890015364) (lf 3391773) (lf 7305649318299359805448) (lf 106661890015364)) (node (lf 1026919682362613892) (lf 6862900447727854010392) (lf 8781388854094412939290) (lf 1026919682362613892)) (node (lf 118211393151111) (lf 8855392005370522796062) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 141303082745889) (lf 1827025) (lf 1827025))) (node (node (lf 42334217707533) (lf 3490125) (lf 909817289648668684) (lf 42334217707533)) (node (lf 129754989961380) (lf 7896107267041817853976) (lf 11140628518) (lf 129754989961380)) (node (lf 61028197556295) (lf 9371900844932887904296) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 17248141326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 1135014318145765392) (lf 7305649321597894688782) (lf 117110136283269)) (node (lf 12416639143) (lf 7600842270470639566876) (lf 1044946172144058442) (lf 12416639143)) (node (lf 12544200349672429617172) (lf 7896161322331974303790) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445818464106941382832) (lf 141298250580004) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952621706) (lf 8855193839290336739344) (lf 8560036929110215540756) (lf 981886983952621706)) (node (lf 8523341879) (lf 6641584558137745408030) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 8855355999663247949896) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056895) (lf 1157540566511796298) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 129751499767816) (lf 9597689991)) (node (lf 127005875364007) (lf 7527028270378879615000) (lf 1062934181703090202) (lf 127005875364007)) (node (lf 114912455614601) (lf 7600842277067709333544) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 891801246032773128) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3440993) (lf 15972810764) (lf 96216999387275)) (node (lf 1071961176731410574) (lf 9371900836136794882072) (lf 13556596804) (lf 1071961176731410574)) (node (lf 131405532717199) (lf 8043618180232095678508) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 1157516373631746068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985504407) (lf 963877534855512118) (lf 115458251046926) (lf 100615985504407)) (node (lf 8120639513) (lf 8855256896282189807644) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 8043681235024925491252) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147479) (lf 1157552658723962918) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 7822239221555506102288) (lf 7748542319452104507412) (lf 990879889489084564)) (node (lf 516153) (lf 8043555122140730982430) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 141303082827884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 738668406630367244) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 7379481339386699038744) (lf 8560036937906308562980) (lf 89464347826477860678565896)) (node (lf 181425459019851) (lf 7600878305864728363048) (lf 181425459019851) (lf 181425459019851)) (node (lf 1071984270166769830) (lf 90170758299660) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1187857) (lf 3375473) (lf 1071972167417741324) (lf 1187857)) (node (lf 16174686383) (lf 6862900449926877265948) (lf 13556957258) (lf 16174686383)) (node (lf 5436448785) (lf 8855419034664868462636) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735727) (lf 1157533965952270358) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107194376) (lf 7379382255796850196496) (lf 909805197973864462) (lf 84628054252200188107194376)) (node (lf 12685107355) (lf 8043681221830785957916) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 7896134305132256542774) (lf 5973401673) (lf 5973401673)) (node (lf 1153058409375531192) (lf 14093918290) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 87421577519247) (lf 7822347307946563190800) (lf 8707601875600417259542) (lf 87421577519247)) (node (lf 1548465) (lf 8855256897381701435422) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 9150548944137946316878) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 6124958618387998687240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 81371779465228) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 7527091320773662916632) (lf 1071946878650187812) (lf 8560118009301034123400)) (node (lf 44535388872717) (lf 8043681228427855724584) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 141301337702412) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1220629) (lf 3219847) (lf 6124994650483552600078) (lf 1220629)) (node (lf 12416622757) (lf 7600815248872875294748) (lf 1071972167417741380) (lf 12416622757)) (node (lf 6107603027) (lf 7822320302841473335342) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 891801247240732698) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270064576834273307) (lf 9297861653864642740240) (lf 675621315885056020) (lf 1270064576834273307)) (node (lf 12685107373) (lf 8043735265026314502172) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 9372080996614564446262) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534327868) (lf 141300800766020) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1319057) (lf 6715317487938654404632) (lf 130851950936086) (lf 1319057)) (node (lf 1459208065542299652) (lf 8043681222930297585694) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14966972575) (lf 9298239994716249522262) (lf 14966972575) (lf 14966972575)) (node (lf 3162391) (lf 666607519560531976) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 2483101701) (lf 3408159) (lf 738665113598590984) (lf 2483101701)) (node (lf 1324087980348211239) (lf 7822131139562495524888) (lf 747682208457998362) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 9150566932148176764958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 1157503178686709768) (lf 1810641) (lf 1810641))) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 90167872618508) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 9298059816646293913624) (lf 127554489745446) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 9371909852132142661672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441600868396) (lf 1044913185855119374) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 954862087250813060) (lf 900827138058944536) (lf 8707601871202370748430) (lf 954862087250813060)) (node (lf 12282290327) (lf 8855220867485170778140) (lf 1062964968700084306) (lf 12282290327)) (node (lf 121510330785941) (lf 9150548926545760272430) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582581) (lf 1157554857613033508) (lf 16980582581) (lf 16980582581))) (node (node (lf 51129237069845) (lf 7527046280379342618640) (lf 108861583835156) (lf 51129237069845)) (node (lf 96114251522628260181950494) (lf 7527028273677414498334) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 9150512912042392404040) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 1157554860163170378) (lf 2105599) (lf 2105599)))) (node (node (node (lf 10134610055) (lf 3506473) (lf 945830694041976840) (lf 10134610055)) (node (lf 1035927981128999046) (lf 8043537104443686584344) (lf 8560181047596826542106) (lf 1035927981128999046)) (node (lf 128107132035209) (lf 9150368779262130241576) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1044923633363648520) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198713999) (lf 3539297) (lf 127550328700940) (lf 113811198713999)) (node (lf 3288719405) (lf 9298122867041077215256) (lf 15972810820) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 7896125292435443646508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 141297176838164) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 954873085252239432) (lf 9530425358) (lf 118209782210711)) (node (lf 16711622839) (lf 7527109337371195686940) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 9372080995515052818484) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 141298385207334) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 9371765723749927010320) (lf 1062930883839623188) (lf 1302559)) (node (lf 1056829) (lf 7600842271570151194654) (lf 1056829) (lf 1056829)) (node (lf 14832853197) (lf 9298113888429124780108) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 738665108095467528) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083120300036) (lf 3408193) (lf 891790796242665484) (lf 9740205152083120300036)) (node (lf 128104447402149) (lf 7895990173451506008088) (lf 11006410788) (lf 128104447402149)) (node (lf 129206375243915) (lf 8855256902879259574312) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129453998121) (lf 270348) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854089) (lf 3482023) (lf 1071986461069115404) (lf 26939175854089)) (node (lf 11879653521) (lf 7822131141761518780444) (lf 14093828178) (lf 11879653521)) (node (lf 14027448525) (lf 9372026947921477763116) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452495) (lf 1044923634303172630) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7969714099905612644488) (lf 8855121781696298680336) (lf 8707908115977032499214) (lf 7969714099905612644488)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 7896161326730020814902) (lf 8120901717) (lf 8120901717)) (node (lf 16980467899) (lf 17248878696) (lf 16980467899) (lf 16980467899))) (node (node (lf 8191075032088930599054) (lf 9298086833846011674640) (lf 7305658333195195957270) (lf 8191075032088930599054)) (node (lf 1515681) (lf 7527109338470707314718) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 9298239990318203011150) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 7453124191697502322696) (lf 3211535) (lf 3211535)))) (node (node (node (lf 6198790635083801870468) (lf 3375433) (lf 909809593067159564) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 8043600154838469885976) (lf 8560181053094384680996) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 9371846801737359360040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 10805493772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801155093) (lf 3441021) (lf 7748308128972945932302) (lf 46732801155093)) (node (lf 12685058197) (lf 9150341751067296202780) (lf 7748542346939895201862) (lf 12685058197)) (node (lf 981902380739748034) (lf 9150485876150976970798) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 111225898279995991730552880) (lf 1157552657918656538) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194837147) (lf 6862900443329807499280) (lf 6125057704176870785044) (lf 120407194837147)) (node (lf 12685058205) (lf 8855401011470265925660) (lf 12685058205) (lf 12685058205)) (node (lf 51133398212635) (lf 8855337977568157040698) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072797) (lf 141303216980036) (lf 2072797) (lf 2072797))) (node (node (lf 1315079681447624741) (lf 7600761203478323494936) (lf 82471291486230) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 7600977379558972555294) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 9298239996915272777818) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 7748308125674411048968) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 4630618117) (lf 3195173) (lf 8560036922513145774088) (lf 4630618117)) (node (lf 161631833538599) (lf 9150296712871999160344) (lf 115459056353306) (lf 161631833538599)) (node (lf 48933166964805) (lf 9372026940224896368670) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105561) (lf 1157507576733286408) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3490133) (lf 1044926379994693644) (lf 43432789811215)) (node (lf 97318524477583) (lf 7896134288639582126104) (lf 1044926379994939430) (lf 97318524477583)) (node (lf 131405666967755) (lf 9372080988917983051816) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 1157555955648282638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 878304192388087836) (lf 7305658328797149446158) (lf 47830836387863)) (node (lf 3825655861) (lf 7379508363183486566428) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9298239972726016966702) (lf 1761367) (lf 1761367)) (node (lf 16980287669) (lf 11140382753) (lf 16980287669) (lf 16980287669))) (node (node (lf 51129237020685) (lf 7527055287578597376016) (lf 129752305074196) (lf 51129237020685)) (node (lf 17114325179) (lf 8043537107742221467678) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1157552661676752978) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 7748542312855034740744) (lf 13355901063)) (node (lf 31338833174565) (lf 9371702677753190219800) (lf 8707908122574102265882) (lf 31338833174565)) (node (lf 1044953874296258696) (lf 7379508369780556333096) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906676901) (lf 141296371941384) (lf 15906676901) (lf 15906676901))) (node (node (lf 113811198697607) (lf 3342697) (lf 945864778902454284) (lf 113811198697607)) (node (lf 3288702993) (lf 9372026936926361485336) (lf 127556637229126) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 9371864818334892130348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 1157552657516003348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386017198214) (lf 981897981551394894) (lf 1071934784022282254) (lf 963870386017198214)) (node (lf 12416524441) (lf 8855274910680699322396) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 8043681236124437119030) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69826975031351) (lf 13288128545) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 7600959357463881646096) (lf 8559982887014198624278) (lf 34636696870927)) (node (lf 1056817) (lf 9371729702649489375262) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 9150666036628746534988) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 891787497707765768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 1062927584632881164) (lf 110510650499207)) (node (lf 128105521160359) (lf 9297942723055982067736) (lf 127554355527716) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 7379535391378320605224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621361843598065704) (lf 17247535116) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 6124985643284297842702) (lf 82209907429036952849072136)) (node (lf 1491124) (lf 9150296715071022415900) (lf 130857722298476) (lf 1491124)) (node (lf 16174948557) (lf 7379508373079091216430) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017742) (lf 88520753332246) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1071934784559497230) (lf 1269787)) (node (lf 8389107771) (lf 9298077833243826683932) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 8855401025763917086774) (lf 8120901657) (lf 8120901657)) (node (lf 139654890078426) (lf 15972810785) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 1318945) (lf 9371900831738748370960) (lf 8707610882799672016918) (lf 1318945)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 8855401042256591503444) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 5534689829625983565832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793767399558) (lf 3162443) (lf 738675003700232204) (lf 7379454317793767399558)) (node (lf 11068316686594672459788) (lf 9371765728147973521432) (lf 7748542328248197529636) (lf 11068316686594672459788)) (node (lf 120960239378634) (lf 7896134297435675148328) (lf 120960239378634) (lf 120960239378634)) (node (lf 16040960235) (lf 725162012908371982) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 7305604285601620901902) (lf 10182981059645284720644)) (node (lf 1482901) (lf 7379472334386467536924) (lf 8707809067571555745862) (lf 1482901)) (node (lf 1744981) (lf 9298077843139431333934) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 88521021767706) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008776331) (lf 7895918111459421437968) (lf 7453223277486374420500) (lf 102815008776331)) (node (lf 16980091037) (lf 9150566931048665137180) (lf 16980091037) (lf 16980091037)) (node (lf 12765570287955624935450) (lf 9298077849736501100602) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 14093889002893308837950) (lf 945864784204152902) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517413531813) (lf 8855139800492854706200) (lf 8560199059796312801302) (lf 99517413531813)) (node (lf 179226167328839) (lf 7822347315643144585246) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 9372081028500401651824) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 6125012661583527231496) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p33272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14945fa811b013607a40ea81d7074e0f0c30585ef03665002a06ca4f01422a2aa05c7350e7e2ad2a04c359063e4ffaa03ca6101422aa2a02ca4b014229c2a01ca490142299aa00c9ed014227da5fac11b013607b40aa93bd0a96183430a856d0ae215cc2b381d717da2fac5f98ad102062f0c194852f0b562fd41bf81b2a7ff0bb41e0884711ea215a297c7930a1e22643db88ad11c21824297874497570b445d5836105da21243dc883d04fd4fe62b7874ea0cb0044088480991ba20222fec6150885149629281b902be046c02380490136005400c8013002e00442fe83c527b206449fc8a0506720444831825320c94fe61ea83cd06760cfc9fc93fd841242329fcc287041e4fa631f828ca77f193431a45fd8022011400b8013003200540f380d90092011c0258525023617f49df81b927d24fe483453fb8d021aca9fcc19127e64fc29fbc35106260b8a9f4c3c90322046c0aa93bd0a9615b42b885730ace04645ca8bed17d62fcc2d6879327ea2eac1b393e8a7eb07fc84653bf83724efa9eac64104214efe0c893d5140a4fc49f98e4720c6391483282f5277d4fce17d908c8d5f1a0435753f1822241a29f7c2d106ea07fc728ce511c9e0f829f6c2d106ea07fc14353eb86de0b829eac19102364ef49ea854b0ada15c42b9856717562fb45f58bf306ce16b43c993e98352203c40887b70f7222b444d85210a114f9e0f693bd0c3e0f829f0c2ed10224f6e4728848a7ab07b49f081548bfb057c04d81e903aa057c9ea816527b50ba62fe82e8a7cb191c31a53e38c6e18d29f0c1ed277a187c2b6857102322e549efc37505a20f829eec1ed02a94f6e1e4809b03ae0e9c30685e50bde4ef452c80a115414f660f481d4a7af15a426e8442a7ab0f2404d81d7073a0e9c30685ef277a4f4e54180a114994f4640983c10f7a2172757cead1d5e0f829e7ca3d02b631d29e6cf211e460f829e5c685276d4f265da815b14114f1e17f82e0a78b0bec0884eb59d663ad41f053c38c9608ca9e0c2fd05bd4efe12883e082b707b42b8815aa77b07b40ad53bb83d20e740ea53b9905222029dbc6490c694ed641593b391ba1f62292c049008e06e43d680132161148629285210c114ec628c84faa75f240442747ad86161eb29d6c6850c6910461f18410a7571e3c2ec8782a7531e3c3c153a791ea203a416c7950dee0f0446a88d710b51fd63c887950d2d1eb609287f50f5a20b410e53a585fa0bfc83153a38c8218d2451c90111454e86467939f92022242460c8ed11814e7618182108bfb211c42487b70f72215c40883c10bfa06a29cdc82d263f23243fa4c2785363a3a05fc6230c32121a05dc2130f3a1e643cb86190c220f741e58c270d0a1d7c2ba931f0dbe1b8424482a9017602fc257859d07ce003c008939a90e722a4439539b9e924e569a9844e8f4f1e9c0005393805e031298fcc270d0a1e643cb879d27261b94149875f0c52190c9ca86190c2216743cd935d1d6a4d443928f0b263e0b94010821b03f64e669af8826a72f006c9b8d37100024d044045393984e1a143cc87970ebe15d43219393272a3d5c2448f49089e22043d2886f07f6108479e5395a6ea4e52755c79d0f363aaa9cacc270d0a1e643cb875f0b2a3d423dac7b510d54e4e61386491e854e46000938f8f621eba9c6d34307f54e2e3da8830a71320c41ff93878f6a21d29c2c1b902e202ac40387d791de1f5a9c1c6230c22165425c93818a7a00fc0a0537f8f3a1e6c33a8677083608ec1fd821b10e622a4417537d8f3a1e6c32b86591acd3aae32b86591bd9220e46e8882984f1e643cb8eab184e1d7a9bdc02503f94de63da8824984f309c9bbcf5126eb1c4c7b453738326006c04c532f80024cbc0fe47e591da1f929b8c19302dd4dbe087800ea6db1afc35d8d50a6d700c400753699192224a9b3c29b043d309e7558595184d4d9621083faa6c7064c00d8100a6c300ac08c535f91da20723e6c8ed0f994d763cd87990a321c8a9adc44d26a70004441934191ba1e9a613cf63184e18a42ba879d0f324d0435586ad04e611942ba9352a6af1cfc6915353a6a61ea4438882b1042188c3088f4926ae12dc7a1848f07fe0fec20d862904261e743cd87971ed2193c33e823b043a1cfc9acc7371bb54d5e314864526a23c2c98f8f3d26ab00940fc5353910611347a453518f361e6417e8724a68318a47a493411eb9309e1f386351ec618e4613534fa67a0fba442c8a91109309e6138641263d4d36233844c984f18f432083d907ba084c13583d305121e747ae8f0b1eae1bac613934b84f6396a9a4c48f268f113c9a2c3ff26874c9c44053418f361e64391851909fe3ad479e846700464cfe22683f3267b21fc431c8ed10c54cee01183f2a673188c30f861107be0f6401f853d09f2105c20c813f028212f405c800f00da041c0ae4eab8d121a047558f48a66f0c2c10e4eab8c561e6c77687990e4a0bf417f8eab0f521f3c7ae8f0b1d6a4cb472d533584824cce0fd933180024cbe40e88ed0f3d4cb6010827b08d63c3e0c980989d573d7431587990f361c8c43384ff1d563ad4010932b1e793aae27f8eab1e1e008c995c46707e54ca63cd87990e494c9e477886ea64b18cc991c53d09f937de34886931bed20a64778828a643123c1ff531f9eae090c785531d8c46187c98dc4010871) (ReplayFast.packedGroup 6 0x79ca02940d280e4f4ca00878f06ba068440787b710ae0f041928b8f0ce60bf41384b8f954a028452e427f84fe2a625a9c0150032004c9f84af787c610140074ae7897212fc34386e0923b13642208403047209ba446c15703d2046c0258047009203640f3809b002a0064022801127b20774305860d0c1e18442f285eb0bde17c4446817302ea0b841bb891d147e28dc51a878f0a4a28cc572c10d036924761bb83e102360b2ca0682e30636089c12d8905801e0f8c220488d8f0600540098017274921263c78793158120463df88b68f070044009801502ae044483345218552095c112841908810ede406880f0f821edc45288ad0a4215f213fc78f04fd0eb6339874e84ff29b453288471501055e0f481d50236012c02480d701b2079c04d80150032004c00b8045002209fc18e83c507aa0cec19f833506864f640ee85c90c1a183c2f285eb0bde17c40ab8811075a05d408283b70f06211c62a8c530a4a31423c1cc6318ca149463043b7988e310c2928c44875b012440881d50096035c0f3809b002a004c00b83b710920eb461f8aed06c61e0c0d0484980120aa4157864b046d20463c7879319390eb60ea804901ae03640f3809b002a004c00b804500220edc1d6878303422bcc5738ae915ee1e962a883088f07005400b880f10221edc3dc885710920f041768c4b071e30f21d6c3ad0f4a247457d8af315d22bdc00787350aa20aa415780410d6e11043c18651120a1d1c420c7b911c51e961b18c47189231142d385510346182440788f511590ede0f383b70f4a0d8c9f081a08fe331741c98c2a8f4b2bbc0508ae4876f30a40508c4084ff07a408d8155277a152c306856d0ae215cc2b381d703ba0e041ce83a3074e0eac13f817702061e943f883b70f1e1e4c6d643b7908216841db8d2d281234f2420cd2f281234fa3f8cd9f1a5634ec3c994088f4b35e43c98d711ae635d4292c5a1076d09fe1c0827f18be31cc6268aed06ba1e4c19283b5a7a2068213fc11907020ed45928b57169a2d4c59a87370f1e0c9493881ff15fe0d6c1e0827f10ae23d441d43b5878e0e041da81a1101e1edc42b830304d209c432382390082499c9388f0d0a620f046d283251a790ed61da835d1ae235cc6bc85ad0a5d14262cf85bb0b82286c50b83b78b9614220eac1e701b2035c0248047009606e429281d50136046c0af83c527b20edc5028341143e005c00a833914160ccc5068793108e05a440387a50fe2049c2a8831d10820c22423c383281121060f380d901ae0124023804b037214940ea809b0236057c1e293d9076e281419c8a0b13d20f5c1e68365285920fe11182a8876f0f5c1e6831d02be046c00a8019002e011419d833f066a0d0c5628b9517222e3c5d1857102ae04145cd855706120d640b48475100e2e5c3d285a90fe214bc09343098f260bb442387b710ae23841e083090e89075629281b902be012c023804901ae03640f380150032004c00b804517ea07544f48a05142207ac41f83c3078e0f2c1db888d036217042e285c7142e284c510917b03fe281c1b48840911b0edc41f83cb078e0f0c0dc8047008a005c0098019002a079c06c80d70092012c0af852517ea07544f481eb142228140868a1727ea281c4468a1310820da4a16ca210b8e06ca420c5a9284e287427186710e221a2c420488d8372011c0228019002a079c06c804b02be14945fa81d513d220fc1e184748a1b1a1c31a447583d617140d943b7808a006400a81e701b2011c025815f037214945fa81d5141620fc1e181b9008e01140098019002a079c06c804b02be14945fa81d513d207aca168a170366167c2dd85c50b8e286c5098a21076e1e443b788f711f21ee43dd889b111a14342bd84748a13153427586090a1250c6456889991ea2262459c7bd11661822a14c39b2852283a1dbc5a9107e0e040ea8045003200540f380d9008e012c0af81b90a4a2fd41db8359141e05a41cc839f100e283451187a50fe2049c2a685d50e7e50be30488ab0f8223fc3bf542d907e0f0c0dc8047008a006400a81e701b2012c0af852517ea07544f4942b83d617040d9542987020e841d48a0d1446223e3c79408907f06e40238045002e004c00c801503ce036406b80490096057c2928bf503aa27a40f58a05107e0ddca1481b10b8a171c9f78a131442281c1b4888ea8530bfc41f54278b521a444205425880a010a41ec7990f361e745108a1f143a16ac1b485570d1e143c140889b11ca20f2a11d3d522f520fe0dc8047008a005c0098019002a079c06c80d70092012c0af852517ea07545058a11140a27a4008883f06ae0dec1bf8a071442223c50984dd282e4234221866b0421505e2a585630ade15a450c8a1f142e0ca42d5852e911f16bc3498841850211dc42088b5111d20fe0f380d7008e06e42928045002e004c00c801501b20124025815f17ea0754505941713d207ac50283e105a20b645038a1d06c21e540d9859f0b8a171c5098a210d260a043b9883f11ae23e2a10c3c12752507e42a941d920223faa0dc569022d5066228859ca82f005400b878d0f2e1e643cd8a231442287c1b2832905da211c3db885707820e241c78169024a5056403941391de1fc2a08c78d0f2e1e643cd8a231442287c1c9940f86ca0ca49ff41d5808a006400a81e701b2011c025815f0372)) (q (ReplayFast.packedGroup 6 0x2942140c4d9013a071c0e2811b03ce0ba452e879306522fa452b812304be1ea4140879914be1fce1b293fe850307ac14086268f5316ec2e08a590a4a2952140c55106521e4c2f68a610e660edc5268cdf05a20b645208a5b06c20f0442a885710b21f043db87b911fe20ec47193a905021e963758746876f0ca43c983b685d31e6c1d6426d8022011400b80130032005406c80d7008e012c0ab81a11412079c04d8a0b04da0a4c1659429109e28341748509143d0ba60d081eb02ae011c06b81e7002a005c3c98329108e0ba450780ab06e21f641f087a90f321fcc510812706ca1e92427c2cb04420aa2174c3290f2607ac4238a0f06e20f843cb87990f3a288c5108a1d071e1cd41b286b905d24eaa284c1eb0f3619cc1f082710c820dec108426d941607ac08d81e70136068c9e48bf504da152c30a85630ade15a4a0b8a19143e285c5108793065214941bf852f143606c42d4817b109e284a136ca0b282213640f58c5f143209b41d68a1f0f26318a136cc5f1432282c506826d143e1e4c4238a0f0a120dc426c81eb036205e4446426d89b219cc22084050806247411c82d127aa09b25fad41b03d6282ca088bf5143e1e4c26c8c5f14323154631cc630a12189a631c3290f2617242f68a230e660e4c6318cdf076e283a66fc1eb06e20e641f04c6387260ca43c982d105b2281c50e83610d76508262fc4d9080210ea62acbf5188b287c5068a1918871cdc85d4c2983d606ca5fac4d90ade19cc2214a0983d6046c0f38155277a056c08181050a96185430e85730ace282404e8bf505960b841b8839b27cd2fd60f3817f19de33c466f8cf706521e4c29785250b5233cc6758beb88a211fa5d5c4f90b39282608d93bd0ace15cc0f58155020a040c0ad819117da2fac5fa8bc317e606ac1948793175614949f38bef070205f45ea835927fd06860ab81d50096011c02480d703ce005400981a1063a28246148a2d172a2bb419d8343038a30fc6218c7298530c7419c833f0682299450889f3188a2a52504c1a1063a055c0ea811b008e012406b81e7002a004c5048c47140a27ac04e81c5013e28945188c4b076a0d8c51383311851312e26c83d907aa1e3c3c98795147e28ec51c86dd189319b43874c4786760cd416f4c3d8c76083a504c1a107aa0f1418e815703aa011c06b809b002a004c00b833906660cfc1a08c3d1412418c12982a89413079c12f8a09013a0e2c4f48a0b1886287a504ca0913da292452e8c45838a310e1b1879307693106050809f141130f60d0833f06724192615c39b07c130a65148123146a158c5f4c5e70802151a5dac2c90519223657b843a9113178431341a3911a1eb20d0c8890342068a5d1c5df0c4d1c463ce84e30e212e5e72e8e5f07c12e3e308861307c12d4e2de847e949719a43358634920b178426c83cb079216dc2288627097a12e421882a504dd237e3ce8710911b028404f93c8834700440d18b52911300540099066909f137457b85e108a212e213fc3a907360e8413f47ad942a0274529478390ae0f02290c12314e1097e506809d1495068e022811b277a15b40f68155002204640d0c0190026005c9f9417f82fe028404f8bb482ff2fa404e8cec82eb09a413886470471055e0ea811b0096011c02480d701b2079c04d80150032004c00b8045002207a40ab81a1063a0f149ec81dd0b9217942f585ef0be205fc0ba8173034628fc51b8a3514561e3c1c4825f066e0cc451d8a270e660ede1ac877f05d3507c1e0425f947e1e3c51a8525146628a439f8847144e04348d441a387aa0f140f3809b06720ccc1a0827f1092068c290860f0c1a0f8c21d41a383ce500ca02884727a505fe08d809b03d20f140ee85f10bd617942e481e702fe27ac51f8a37146a1e3c2d383b7034505fe08d809b03d20f140ee85f10bde17ac307860d27b20f5418e81e706720ccc174825f122e09fc0bf8521907e003a12fc33907aa0f14088825f00120034290906284bf0f541e2883f0552097c48242e983ce501ca009403280a0d8c1c782e88343055c0f4811b0096011c024809b008a004444683a3074e06843c18a2d122628940508a310bde13640eb817315ee003c25f93c300851e0e0d0888d07560e9c1d1839d07960f1c1c0815703d2046c025804701ae03640f3809b002a00640098017008a00443c185ef03ae05cc0bb87ad1532293c536827f15221e3c2e781ad109e189c2a58889152a1cd4192877f11fe1f0446f8744911315ac2b28a8d0a4a2a3a427c5cf0f1e136c26b8a9315121aec2d1878111fe1f0444488cf08ee1bdc3488651148620360ff82708f5b136457b84b9097e0f94343800f284a08ac370867108791e0e0238157111a0e9c1d194050756501c025940d0796006400987830ac615bca0590b08f07501ca0283ad171e1cd485d41ad835a41a20d0c88d073a0e040ab81d5008e01240f3801500261e0c4f581a114551e0e44683a707460e741e583c70702055c0f481b703aa046c025804701ae079c04d8015002601143c1880d109e17bc3d681d6909f0eac1d383a3073a0f1c1c08b96901b27cc54081a186ba068440687c1109e0d223d6c7ad0ad2005400c80130022044c83447ad89b2189c00a8019002600445d1804700920064009804500122474334823921761eb484d4ba3a0d206342da8112972f) (ReplayFast.packedGroup 6 0x19049a8431d8106063a174c2e91f410c26000889311921eaa174c7131f5d0a061aa818684ff19240ad426d904e097e47687c283ab1e643cb875f0b3202ea0d6c83103574e1c1fe41a38a7a056a0d0c083001d05ee3cb85ed0c4d05e63c985510b9618220adc3e30831055e26e843a809718443cb8ae680930f2c30881da8087012c023804901ae03640f3809b002a0064022801102ae0684021831d07b2311c0ad8a05145a02740e281c7013e28945188c4b09b205e451981ab0a9618542b1856f146a28ec2928a370a5e16a45f58a2e82f3136448983d903d6046c2e085690c4e17b42f38a3f146a048c5148337066228ec5138733076e28ac0d681790b820f34614417982f2003a0adc33306720b7a0aac33b05bd010e0d0815703aa046c02580470092035c06c81e70136005400c8013002e0114008804302aa2814516809d038a071c04f8a251462056c0bd878d0f321e6c9e78a3b075a0d5c519417b86ee244c08d81a3061228cc0d586150ac628d40918525145228dc614817b001e06b6116942482b7046c513815b0f1a1e643cd93cf281e28ea0adca27145a136448981a302b628cc0d5854b0c1a18542b1856f146a28ec2928329146e14bc2d585a9147a28bc22884b9097a11f420186d50d4a18d20d5ca3309b20a0462f8a370a4a28d20adca2d0ad2056a0d1c793147613643c78795147e28e436e82cf1891056e51684d903d6170431385e7146a048c51483a102b60f8416493fc82b70dec10494230356481a0aac1eb0236079c04d8155277a056c08181050a96183430e861f0ae6159c5ca8c3f18d631cc636809d013e1e4c19481230a4a30b4634852f189a31bc2d585a9074231d4633837f08a20f8425e82a10635010e0d081eb02ae075408d804b008e035c06c81e70136005400c8013002e01140088a090346245c508809d038a071c04f8a4f15160b2c12f837704da0f840d683a90742152c54c8a6d02462a3c2b08565151a2a5439a883b152248cc0bd800f081e088c021426d8f1a1e643cd8a97152a391c0868357151906b61bb82cb03d60f841d4839b07422a645408a6d02462a3c2f381ad152a1cd41848a8d0aae20ec548827f050106b654081eb0e322a3413681ad0c4e09fe26d84d715262a2413f93f5148509fe1ad942684db481c181917284bf0b2c0f58a6504fe089c1f0878d0f321e6c54b940f1529089e1b882e08347004402280170026006400a80d901ae011c0258157034228240f5811b04da0ddc174831f0c1a185430f85630ade15a40d182cb07c20ea41d0822714ea2ae4a0590ba844f0ea41d0812314fe29ec39990ba8347027408d81e70136068c48a8a5714ba2954091879304be14941138a58863f027c0e381c50236079c04d831f07021e343cc879b075a11dc5f48aa5154e2a741abc55706ad11de1e5811b123a1e6c3cb847714ea2ae4a058e7888ef1e6c3cb812314fe223c53d43ad821a391a1c0c2cb06ee07ac08d83e107520e841d6884907022fa45548a71154a1cd41928309153a155c41d8aa10b76177c31384dd09c62a6c55185a90c1222ac45688af0f821edc3dc88ff1116238c9d487a508ed0e061bb81eb05960f841d483a1075a212429084d905020c241c08a75156a2ae45558ab10aae502c41d4381824629cc2928a76863f071c04e811b03ce068c5f48a57061229542a6831f0f1a1e6452f83578b561824a18850e863f13641408a590a4a1e443c98a5f0e2e2972174c1e701360d5c3d48a0d05d2158c2b78a191886287a174c7a9141a0e0450a8be914320ba450f87371cf20c7c50c43818f52283416583810f1a1e5c3cc879b0f3a288c5108a1f143a17641c783250e6a1ae49d488ff0f82215446783c10dee0da4328880d140d0e063d48a0d05960ddc0f583e107020ea451185d90fe60eb450f87350612285c2ab85091076286c2dd8ba290771e3c2d0942e8fe70ddc0f582cb07c20ea451187a9141a286439f90ba8a1317643c784dd09c6284c50e85a90d7218249d4941d11550d5e48881e70136068c1ab860d0c2a158c2b785691432287c50b87930a4a286c6228227844e05ec22c8baa86af13645f48a1906ae287c3c98309142e149450d8281079620f49f78a0686130ddc0f58308844f2bdc007822700850d5e26c879b0e320a0438b8a17143628843c88524863f287c3c984d906ee07ac1408a1b0a4a285c184c5c115c90a060f5888884db004402280170026006400a80d901ae011c0258157034228240f3809b04da07140e3809f05020b2c284854b0c3e158c2b78569107614841848cdf05c10c2616581eb0fe629d455a831f0f26211c1848a8506ae30aa3f9c2cb03d6048c53d8a730f260ca43f9852507c214bc53b85a9120a29ba290ca9f0f521482284c2cb0236213c28482e917d222341d0891d84420c6a446c1eb111a29d455a8793108e2a141b8839b07c21e5c55c87351cf122360918a7b0fe622343cb8a7f111f1ccc73c488d83d60f841d4839b14fe29ac39983b6911316ec44447f386521e4c1ab93fe8a130b2c0f587a914e20c7c4468509154a1e4c4238a8306e20f843cc87f3154d22361d4839b1552223c541484f8236299c5f4883b94d2048c53187a98742213a140c09d0236079c0d18a4909b20a042a586150ac615bc2b48a5714ba29543c983290a4a14bc52c85a917d6))) (q (q (ReplayFast.packedGroup 6 0x29363ce87970c3e18441ec83cb0a8e0c6c6f88121017d2926311861905d24d7431e847c913f1ef444f484d92022132520c68b0ee528fe3ce87970c4618641ef83dd07a611fc22a8085010e114c6fc80e9036601246ec89e5170e307c04f81631d0928ee45a8800946f0af437c4a31810a28c2519c79d0f2e192c15386e0946300e40074a0982664ef247ac36b03511ea647a87a91eda10947b949b78f3a1e5c4db8653141126de3ce8797136e36aa406c3dd07b22032427c655109d28be3ce8799145718f43564a27902a22aa05ac62307be0f7405a80e88fbf1ff447288ae8f771eec3ef4a1f919e205648088148a13142444d42e985d21e643cd8a1d85fe1c9a50bc14f100606a240ec255108d0ba628c8849063e0bfc40e867d11260ba248ac151027d23d63d4842711e9224e3ce87990f2e224c48a8dfe94271e6c3cc82ff0e49282e17f881c8b5316a41f84a098cb2326a503cf7908ce3e6a4dbc65518ed24ce3cc87970f3638043ce8dff0c46187c2218daf0ca6013c71c491d8f361e643cb8e010e6e37d248ac69119b9244e69286bd1bb9018600183030c820444030820e920b190439248ff8f3a1e641ee83d3050e1ac2449c79d0f2e224a47ac4231f0d23563ce879b0cf61e5c6fe8abf193636ac32c80531c71224e346869319ad223e3ce879b0c46187c1ee83d904d210ec3238674911b22241f7488b87e622262d481fa90f31e743cd864704c219da434c7bf0fc5212618f883107ba0f4c1488848909f013471c484990621e5c3cc8dc70f3a370c65f868f1eb9211e320820e907b0104137483b8c460f7c1ee807301d920e631d879d0f36191c12b867690631e743cc83dd07a61ac4412c31f050d20763cd8799101f18f43924803901e23d43fd46b58f762352358c6b50c561ac233ec3dd07a60a4233dc67d0c5219ea3d4ce311c5a108471c41f591ae21e2082c7bf107102fe3cb879d1ad61e6c6b681f51a8e194c26881050f3235bc3c687a919560b0434783690df223443db88f30ee616bc05f8d4c8f531ea431c879b0f321e740fa87250cfa04141ee83d30a411ea63cb879d1ad61e6c6b681f51a8e194c3cc8d6f020a3e9c3478cab08330f741e9828c83eb1e5c20c8d4d03ea011431183df07ba03b43d489b683eb188c30f81f50ca2110c3cb879d1ad61e6c6b681f50caa317403989b7083235343d4c7970f3a35ac3cc8d6f0d1a04141ee83d31cea023c1468caa8a4307fc14841f58f2e1e646b7879d1ad607d43468d4d0833041405f41f5820a1e5c3cd8d6d0f3a35ac3c68e3b03ea106446987b911c61ea42908d5d0aae1d22290c7970f3635b40828e3b0f523e9c21a879d1ad607d420c88d30f7220cc7ba8f89083613fc29085510abe29fc03a8c5d049e00943f9c3fd0f870fc43d8c86310d91ea6196832f18ba01d453f4521820a38ec3cb879d1ad607d420c88d30f72238c3cd8d6d0f1a1d2220cc1050f2e1e746b5878d0c46186437c84cd090e35320fac2c5058e317403989b6820b18f43cb879b1ada1e6430f861903ea04142ab855f1aba29fc28e81090e490416290868b0f2e1e6c6b6879d1ad61e646b7878d0c460f7c1ee8105166616cc1b587a90ee60ee4196832f11e6317453f87b711a21be426884d51a8e26dc03a80ec820b1064077879d0a421a2c3cb879b1ada35ac3c687b10e92238447188e90f6e1ee43de88f311a620040828a7f03ca053c02287c3136e1ed616384d50df104163cc87971ade1e3408281031aba349c2d583650ee51ec6197832914fe040c69344198f2e18641ef83d30832148434587970f3635b43ce8d6b0f3235bc3c6861f07be0f642d9836b0ee61ea447983b9065a0cbc3db8c5d14fe23440ae86f900ea13446a347a986d616cc3a487730dcb23841dbc8f511e507d60fa81f1076d07d637280ef0f2e1e746b581f518ba0b143cd8d6d065a1484345878d0c3e0f7c1ec87b10e9217fc2af86f914fe234c0ae87b9008a20cc12746e58f2e1e6c6b681f518ba0cb427487990a4235bc3c687a90dca1ec43da87488f87188c1ef83dd01d91ed63c687990f2e35bc3cd8d6d0a4213a40fa8c5d065a1ea4372879d1ad60b14340868b1266188c30f85ff0aa2156c37c8d651a8e234c3dc86351066101c127804508751ec63cb879d1ad60b143cd8d6d065a1484345878d0c460f7c1ee88e311ce1ee43dd88d3106a1be412784d5008a03b44db47a98aae16ac3a4850b11322382372c1f50f3a1e6434086ab0d5a09cc29087971aba1b9428c8ebe8f4b009429283f28dcb1e6c23287990f3a19f420d86e50f430b9439246e587d64d7475b43eb87d60094292c86b03ef4de40fe41f58f3a1e6434086ab08ca1ab413985210f2e24cc3cd83dd07b20f4c1e5823b0e461c9431a935d09fe0b940ff85250c8e1b940fa8eaf03ee1b9e9cc821c8dcb075478241f5804207d440e88230f421ec4413886907e6087479245259e2a3dcc75f80210a4a07d22d4c8230a5f22a44344525904a1ed41f945218d021e5c3cd8d6d0f3a35ac49987990c46187c32886550ca631746a3863d0d5a0f3421c450991ca23da23bc7bf100510660da8b32879b1e6c3cc83dd07b218d4392864d03fe09aa1dbc7990f3a188c30c83dd07a60a1c35686b50d0611fa1d6c6e70c5e1b921c0c61f07be0f640ac803102b90d5e1aa82e2863f) (ReplayFast.packedGroup 6 0x53c40181a480c31e5c3ce8061020e166c6fc410780c6046c3cb879d0c3e18441ef83cb020e17342e885cb1bb2307c6f881dd0956151a0c0c2870d59041e030815f088a1e643cb879d1bfe0dac2d9878d0afe22943e088f10edd03660ac8abe80c31e643cb80610d121d7a030c06302361e643cb879d1bfe0dac2d981e30c3e0f7c1ec8061020e2afc0ac80ef034a204c3de88fb01b1041e3cb879d0f3601843cc81c91bd203d450e8ea880c31e5c3ce83cb0c22018c08d83df03b2307c0de80611bd2041c55f80f50301041e3ce879700c237a41e5861100c6046c1ef81d9183e06f430f83d902b203bc0c040618f2e1e74031811b07be187c1ec81c9157e05643cb879d03922afc083806108aa0ba2030c7970f3a1a244a18061001d07263cb879d07961844031811b07be076460f861f023e37c40d5c4f50a8506063cc87970f3a37fc1b585b303c61e6c6fe878d0c460f7c1ee85570ede23cc47b88fb0f6e1ee43de87fb115a226c40986090a1e23d4237884908a2376426484c513ca36ac076883b00e2011464d8abf065a053a0bcc2dd0e4d034e27a851c816b0f4c1ee82870f3a1e6442486b111263d72030c7970f3a0f2c308806302360f7c0ec8c1f0372250c1ee83d907a601840bc884908be02d44f2808d1c8600bc01c93e71c2609a40698abe82f311143ce879708a205e46ec406180c606e408d81910c3e0f640c08e43032639f40d58061277906ae03181b91c86064c73e800303224f120c0c11b0f3a1e5c1ee83d907a60f2c017803b00724f9c5268abe82f31e5c3ce83cb0c22018c08d83df03b2307c0de81b90c460f741ec83d301b623c447988f70f821edc3dc8891115a05e4017803901da4f9c13489e5157e326c52b88d482f31e643cb879d1bfe16cc0f1879b1bfa1e3431183df07ba03a47218e8713ca007426480010c12125c3d985510ab606aa06dc7970f3a1e646ff80d986d616cc3c6876e80c71e643cb879d1bfe0dac2d9878d00c61edc4798a411cb603643cb879d07a60f7418f829119ae09ec78540d98f2e1e7403187b711e61e646ff836b0b661e343b940d78d16188c30c83dd07a6021c146848301ab224c42440d3809a326a031c7970f3a078c3cd8dfd0f1a188c30f83df07ba1fec4708063157e157c197814d008a03b44f2804f1b56296422140638f2e1e740318d350c3e0f7c1ec80d305fe0562069c8e10f2e1e6c3ce8dfd0f1a188c1ef83dd01a637c42a880d513ca03b4537815100de01c464d867b065a39cc75f87470326072a06ac7970f361e746fe80d31be215440318d35115a205c3cc8dff0b66078c3c680d702f20ebc1968325193602fc06d812f02a2307c2eb8609039a036406a8e1282f323843cb879d00c634d43cd8dfd01a637c42a880d710ae1e646ff836b03c61e341e087450e6e02fc0978c1f070e0b746c640db87be0f6430f815d008a0e043cb879b0f3a37f42a888ad0fb61e646ff85b303c6250c3c6807500d636ac269860902f2037c2eb8df90136307c0248181001d034e3cb879d00c634d447088570f3237fc1b581e30f3637f43c6862307be0f740988133183e02fc192838d0782034c0a8810901da37a44f2855705860afc3a48c9b19ae194440640d38f2e1e740318d35102e078c3cd8dfd0c46187c1ef83dd07b2057406980d713ca01bc0748a6f0cf6026c75f8e730326072206bc79d0f2e0b0c15f8c9b27da335a069c79d0f2e01c403a89e50586326a031c857102e1fec3cc87970f3a37fc1b581e30f3637f43c6862307be0f741948a63157e036c2fa85510aae156c6f88de91b56018c0988133183e02fc1c683c1039a026c07489e501a6035a031c79d0f2e250c30f83df07ba0f641e983cb02b24f9c08382e900c628fc00740d38f3a1e5c30f83d907620b0c0698c9b039a01d460f81312779035e3cb879d0f3637f406d855b1b5615446f885f50ff6298c55f832910ae205c3cc8dff06d6078c3c68e4b026204cc60f80bf071a0f040e682c301ae326c03a8e1281b71e5c3ce879b1bfa1fec5318abf06520b9447087db03c6250c3c6861f07be0f643a4867d01de05741c0804514d2003c5358a6f13ca133c06d80e0899f133c51f884881b701143ce879707ba0f4c1e582c3057e0aec64d8cd71a4201d46d5828709a6207406d809b055129be0378071136d29ae1ef83d90f2e1e743cd8dfd0ff6298c55f861f0cfa03bc0ac83290f3237fc3c688e10e8a215c40b836b03c6188c1ee8193039637c40988133183e02fc1c681c90782026c0698a6a839722b440b87990f2e1e746ff85b303c61e6c6fe878d0c460f7c1ee8737017e04bc60f85d70c12072c04d80d514d703a44f2467d8f2e1e6c3ce8dfd06521e3447087490ff6298c55f82e50c3e0f7c1ec8a6702ba19f4534c06d00d626da33ec3810f2e1e744a1800f265228fc320863d109219f44498ec094cf188c30c82e91417282c2434a638652078c2af80f30295298646b8834942f079450b47fd91ca1ff252fc51d0e4d216642c83c094bb18ec31a4a598ca21d22025c79d0f2e188c02583ac907f0f741e5883e94af0b0c02687970f361e746fe832f0abe0794311861f0ffa20cc0a6811b14ae1104328824d0426293252bc00900061e743cb861107be0f2c57b803b1bb2385c0ee809f183d29560f2814f01c229463fe88e50fb9)) (q (ReplayFast.packedGroup 6 0x279c64f832d00da022c66e9351050d01b603084d5058e1e34311861907ba0f4c07087e1116a20dc46c824f0f6a07c43458291090e041a034c3d314ce072c031879d0f3619ec13287990f2e0f7c30c83dd036a2e2c0348ac300de279c14387990f2e33740458e5a80d3072c031879d0f3619ec13287990f2e01a44a283df0c4618641ee814300f203a4007808508fe02d2034c063008a072c3288a670f321e5c3cd8e0100c21e743c683df0c320f4c0da8b8b03c601a46d7867b09a2156c03580671586279c19782c70e92238c47287dd11a603843da808b0d16106466e40698f321e5c1e98a670c320f7c0da8b8b03c600a402281cb0ca21e6c70080610f1a0f7403680691586279c197855f058e13543a488e311ca1f7446980e10f6a022c345829119b9018e311861f064a018c21d43258f360f640e582e90f3a0f7433d86750c8e4d4413441cb94ce0f7c30c83d3036a0c941e687990f2e1e6c7008a67064a0e045618009171601841ef8611079600d4018802f03ba308c22b8daf0ca63afc76c8e9d01ea047c0dc81cb1bd637d477b84f50311115e311861f08710f363cb879914ce0e0456187990f2e0f7c311861f07ba110c4998daf13ce1ea401d80ea864b1e5c3cc86230c3e0c942218daf00c61ea2192c7970f321e6c70080610c46187c1928653079a36ba192c7990f2e1e6c70083250abe0cbc0228b8b03c61e343a488e9116a20040a6811b11c623944578a671ee63afc311861f0c22018c73984391f0e067c6d7841d0c1214b42a38df4864b188c30f8325079b018c21c43258f2e1e64022832517161e6c70080610f1a36bc26886530ab60f3464f82c5065a1d2447188e711ca235c46988350df2093c345841919ba09ec73943cd8f2e1e645618d3700de279c3cc87971ce64fb40458cdc83971e643cb861f0c3214740e58dea864b0ba43cd87990f410ba653387990f2e0f7c30c83d308ae06cc0da8cdd1b8e041c0488b8a83973afc7b985031f3d07260e48d6e81b31e743cd86230c2212f425c8643080a19d206ac6412739018e06c806303660ba2031c0d901aa018c1f1879d0f321e5c311861907be0f741e981b5064a06cc42486b1020e072c07480ed039e003c3cb81cb00ca0f34237c53d0275041e3ce8799020e2122192c61901b20f4c1ef81b5064a06cc1ef83d30c3206d43ce879910921ac44498e75079b224c7d08ec10f2e187c30c851d1eea140c5b9809119950c9606c80d500c61e743cc861107be0f2c0d988490d62224c73a8f7508d23e5c2cb8189064a07720d9c6230c3206ca0e4c7990f2e24740e48df4834b16cc1b58773034a23ec194c8b5102507260908ee081ab188c30c81c901aa06ce0d986890d02120a0d9c6230c3228bc24340d581760f8c20c86810366193432280d51e5d06ce22b863481ab194403080bb08321a043cd879908ae1c8c39280d50c320f4c1ef81b300c60f8c3cb83dd07b20f2c32683cd1caa4dbc757819308dd072617481c9063e0ca20e4c0611092133430c83d307be06cc3ce879b0f321e5c3c686b11126125c73a8b8917162c1c0e485af0ed60b044b888f30f6e234437c86550ca62bec41d8b5681ab0f8c311861901763b9c32684cf0c6a18f422b848701a9133e311861907ba0f4c344868109060a3406ac0d51df10ebe1d78b83168a059c57143af875e2f9c0b18d8a88af0f741e986410c7a0a42192c3e30c461864255845d08c61a0c24341a787c64c8a031c3dd07a6209403140d78f7e206a031c45701ae018c34080850c461864241884911263e5c73a84691ee9018e04280630c320f4c1ef81b30f2e188c517848310920c944498497016202bc58d80610f2e069c7d686bd16d5115e30c83d307be035c0d9879d0f32188c1ee83cb01d20364044832508aa114c22b81a7055e133c5158f5c899f18641e983df036601843cc8797099e2e2c3478b06899f0f7c024862307ba03a403087990f2e133c34789e71a4a377404580a11c85133e0308797198e32945d88cd30d7a058c77e43258f3a1e6442486b111260c9224bcef91cea064c760446f9712195457d43af82ca058460d432987ba0f4c47f8290834f1e743cb86490dbd035e311861907be0f741e980d7010e020c0748063036a069c4248831064b1e5c1ee83d31cea0a340e5c1c912e202444cd41c9811a023c58341a7810e036e31180da81b30f741e9882480c7188c30c81ca80c31e743cb83d30c320f7c0308b87036a018c3118a0a80c71e5c3ce83df0c320f4c0308b8705d206d2030c7970f3a188c1ef83dd07b20f4c1e580630236036407693e713ca2afc0308849011a384c0a282e91c8d041e35888931ce90186311806101b7186423f40d980c2188c30c80d908fe212206cc1e30f321e5c3ce8dff0b660dac02280d91bd2041c06d81a707ba0f4c0488cd703920c7c14841c988ca20c206dc8130f7a23ec06d410780c2018c08d879d0f2e187c30c861107be0f641e5815f03b2307c0b18df90b3a072455f8a4902b10366030806302361e643cb879d1bfe0dac2d9879b1bfa1e3430f86190c220f7c1ec83cb0aae041c0af81d9183e058c6fc859d09d21dbc47b87b91136142c07780f501b1041e3cb879b0f3a37f43cc8dff00c2018c08d836b0b66188c30f861907be0f640838abf02b2072e23f82e8820f155c0f1832f01ea) (ReplayFast.packedGroup 6 0x269c7c548578c5e1e643cb88571e6e238647a876091ab23544708c370ca630b242bc61f0c2214fc0ba809b07ba0f2c1548857128627943cd87971a361cb468b49439e460a6c7b148578c3e184429f86431286215c41d899f13cb3d442938f42933f204c7ab483b88b218c41ee83d904d620ec13748138f36204c4cf49438c3e184429f83d907960c6c4a1862926a20f7431786430c521e743cd879907b209ac4df86ad13ca32a46af8d631ac2314c34786551f4d2796791830b1d9526fe1ee83d3050d26de24984951ef523ce4d8809d1795204e3cd88f31d56204a4d3c4911f31267e4798da50caa31b24cdcb7b02c2360a463c8dd118d23fe414886491af1a3442448d58f3a1e6c46b482580024e3c417481b803a07e2400c79d0f2e206c68141759d1e3da40ba87131ea105d646a87970c5e1e644a2864d1e863da43258f630c8e3d5c3af859510023d2422b8175091e08bc11288ff104923564a28f690c9a3d0c3258f630c8e3d5c01c87970c5e1e643af876108b2187c308859b030616644008f510a7e0334293822f11a925163cb862f0f321d841ee83d907a60f2c47a93cc91ab00e422c879b019a089446a89450d7225c66a787351b9d25163ce879b1bda1cd46af494392863e0c2958ece9287149c2988ed491e71e7447948e78c62116400786290f361e6430f861907ba0f6416f8231040a239a499c7131f3d247618b814082eb18c401c8459001e0f7c30883dd07b20f2c06680c703b20c5c16f8231040a019c0ba49138a52224a47fc73b112123d61aa80ba90071e743cd8799100523ce6488eab1b4520c63cd879700c226dc41886571b59239e0ba802711c7147439148d38f3a1e6c46948e18caa195c67b48d79a3a30d432c8cf491ab1e6c3cb80611be6195464b48d39a2e30cc32a8d14914b14c4449c3ff10df000443788ef0f4522463ce879b11224df46a086551a851ebe45487af00220002448c79d0f36315c62c86531899215e324864308ad20ee014936a906f357c62986551ac120d66408c830ca631a2418c79b0f2e26dc64e45518f361e5c2a848258f361e5c4db8dda9037374c35d8dcc8aa3154440d87350e66338a40dc7970f36154405f87371a35205e9c4821e9027194c649480d8052003a401cdfb193219646d448018c461844325864d096d1fee21083ee8fc7095410647e18d7e1af403047df933e272c051897a8fb71f644c080a3134d1f6604f80a117751f063ce87971812300c35d8bb68f7f36f46dd868f19711ee6424879d0f3236c435c8cb30d1e36ca040c62f0c4618440408649097111663dc8f571e7a18bc314879d0f32188c30c83dd07b20f4c1e58e5b08b23d2423f84690d563d7414687bf0c9219347b193cd05561bac67e8c27010602ea3dfcf571e7a1e743cc86230c3e3d0c21c84211b2632c43478d8e88b31ee431783df0c460f741ec83d30796021404380e91d1e116404087bf1ec612547a1864d01764f3222cc62f0f321e5c22c875e8f7f3a3c1ef80491eae3cf431786230c3e0f741e58081055e02ec791864d1e8610e421087bd82fe26fa3dccf3d07ba0f641e983cb0c86191432382ab1ec63d0c9e68e5b0f723d2404380ba8f731e7431186190c2211142478469096e11fc6d888490d7633ea3dbc1b9015600049a087d881031e743cb83dd07960eb436f864b055101fe040800300fd1dce0f180f50656053a38dc71b0c691d1e3ca82c50cae1be237bc2d301d119f6361844b110a232a33dc5e30f1515fe2f4853e8aa3339c9ab8d16887f0c54171839d027110f621e861d087d14b626e85b70c4d133e3ca86f6892f139407441b583d606d220cc2d305190f361f082ef050d0e060a0813d00620cec0ae432586d61dc2099c5f107561e2a083c133066a041a174c5630bce1364313424f806e030a0e5c609144e07320e4c02b187906a60f3808d0b6206a20d6c3e72761067e30487df0295041e2b3815881bb06b410e40b5865a093a037c7e310c221f2036c8d900bf22d43f0405d8f3a1e6c1ef862307ba03ac02f805d0cf501a616384d501b9018e3cc87970f363804533806307022b0c19781cb0ca21e342af874911c623943ee81e500c20f7c30f861907a606d45c5806913ce0b1c26a806d00de026c01d80dd01be02340278dc702ae36ba037c0610f2e1e64031806913ce0b1c3c6879b1c02299c1c08ac3065e072c328855f0e92238c47288d309aa1bdc35b86230c220f741e5806f016a00fc01e84bf0562244a05ac0b501a239f40a28e80816b391c0a28e4a80df1e5c3cc806300d2279c036806109aa0f4c533861907be06d45c5879b1c020e04561832f039619443c6855f0e9223a445a880111c6239445781e50c220f2c70b8e131c3605340cf811b0c1207740e38c2280db0184163878d0f321e5c3cd8e0114ce018c1c08ac3065e072c328855f0e92238c47288d309aa1bdc35b87dd03ca0f7c311861107ba0f2c0228035006600c401780df03ba12fc1588c231bba028c692406987be188c1ee80ed005e03a2031c1cb0ca20ba453387990f2e1e6c700878d07be187c30c861107b20f4c1e58063008a21e40348435036a2e2c0f1806d15860cbc2af874911d222d4400814d0236151c18d81c880db1e643cb83d314ce18641ef81b51716078c0e5806300d2011432882e90f3638041ee807100ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0e28b84fa93cf106c4f34b6b8aea2d4e28f84fc968b160c2c68626966700848c54b0795360fba57bc7c500a92b9e00a87aa95cb1f4404c4ae38dd6197255fc64705422ad612d823495631f4c4354aa9a69e112a51fc241147d2a9e00b9390954b15d42274aa182a2009c03e4a9da67a112a54dc86300012a5600d9390951310941fe481d86062072542c42720092a0e12a820894ef12449a2844a94df051400a812b263e1eaa535c0150f650d4e1a682e0869f0d3c1a983e094d315cc08b4a67876e1dba531c251046929661d181dc94af034404b4a4d85fe23ba524c5270a56471a4f3c9e7082929062338503267528fe00b81f891930d144644a37854e08d23bbc7770ec928be18b82e2944f0c5c1ab4a1d8d0a0f8c32493a294170bf447749e78912112a477c35505c123b63d1932707f9239601a807891bb11ac22548c985ca0b82461c49107fd22ee37a88b98d6a22aa45bc3e726710f361ba83cc876b078c1da41338f2e04ca0d2c1e303491eb662087ac916b01249bf480d810e20323b9c5590ee50c963c8832491531e5451b487b86724f7a3a4c7930e911dfe3c7877e8f031e3c3c047458f261d123b6c7910ed903860f380e08de71e5437946f98f2a1be20a7c1e5029d052e0f2814a829b07940a6476f8f221dba3b5c7910ed51dc63c887708deb1e5437a4853916a21ea40cc8b510311ece42987b28fef214c3fb47ed90a61fb23e9c8530fa51f2e42987ca8fa322a43e847c991521f2244dc8e511350e5e46483969017232440547eb91921faa458c8dd11851f3e46e87ce915f23bc45d47c591de1f12456c8ed1171182645b8608915722c4304485d915e182242dc8ad0c1121464558608878321741e0479f90b60f021cbc851072d00063cf80008f671ecc00047a38f4600024eac79d00921e5c36f40df83ce037a0e6c1e103991d1e26887468cf71e5c33d49c78f364fe237bc1ef0ded125e0f78496936f0dbc5da40d580560352034c1e700d11ed63ca87b4903b00a440e41a3807e068a025c049009526ce2b48156922b13745a940ed83de03b2075c1ef01d506c60f581b081d307bc07441af83d606ba22fc3e508bd07760f481dc83b307a40ec470f8f3a1c3a386c79d0e191c2e3ce870a8e131e7438444f987ce13e227bc3e709ed105e1f1841688270f8c209441587c6105227dc3e709f513f61f384fc88b70f9422d446387ca118a0aec1ed02b905660f6815888bb0f9422e446187ca11823c5c7970f151d3e3cd874e83af07a40eb41db83d2076a083c1ed020d11d61bd847490bf00c448a483391ca20ca408c3c10c12204442f485590aa0f02430c3c110c2217a4b8c649096a130601d815a863b073c18e44bb85364a42159c4c10c1e12ea156c2ad078e0aca447c4ff128920e641c80490f3a1e6c33b8879111d240646a87e10aa1210e480884291ab23543cd879712e1247601e891c93631ec41fe49a7a686113a3d5c7ab0001267e21087c38f860fea4a2c02507e124ce10e830505bd222e02486348f830f9422cc6390c69100e013936a87bf009444542258e420b7a0d9c53107fd0606201883082eb2f2c04f89b0810307fc3924049830205d404d84590c6218bc314879d0f32188c30883dd07b20f4c04089450c8e19341158225045212fc00782df040a09c403582870d5a06cc22f88f512661844311809b097e0f7c30f80490272151c4cf87c111aa3ec23e0c3df013601243e088d51e0206e477049338c5e1e643cb88e786aa1d82470cc05013a275246ac79b0f2e23549ac80be91ab1ccc39f8d528303251432686110c4605d404d864b097e191c46a818111ea20d47ab408182ea026c0c0808091ab1934323845691a72f4404f89b290af2fcc04f89c6906b1e7441a88570cb219546ca48578f3a1e6c6ea86571b2d100e20188129077091410e480d8b2e118a0c0c1810c5e20063cc87970b2a1d7a3d7c02507e5100e39f8890830305d404d83dd07962004324864d0562203428f8943030215447b4418183022004326864507b20f2c41d831a8303100c3d7817510021934324894301360f2c1ee82b10c8a1164318862f0c521e743cc86230c3e18641e988571f56235420588d309263e6c22f800f0886121c014818091a71e743cd8c2f1a121954683485788061ebc0ba88010c9a19244a1880d01360f2c1ee82b10f361e5c42b88d30e5e348a469c79d0f361ccc35c8d1c90af1e6c3cb8d0d0e663422201c17510021934324894301360f2c1ee82b10c8a100c46a8f568f5f05d4400864d0c92250c406851f01360f2c1ee82b10c8a11643188fb11e663ea42a888d5060a102c10f882f0f5e003a406c8010c9a0f7432284590c620f6442b826b04de00d4406485782ea200432686491286026c1e583dd0562191442b840711aa24cc7d5485782ea026c32683cb07ba192415886450c5e1e643cb88d311c23cba400c9a702ea215c32586110136187c29f83dd07960abc400822b0452239a400c6110c4605d404d864b097e200432389b708ae204a4f2c033001d200632586470f3a1e6c3cb8dcd1ba6373c4008fb11f521cd432a8d4f045231fa4dbcf87092a3ea24b8c9711ba5267e3cd87971ba6373c6a7899f0e6a3eba46ac79b11a920d63ce879b1069269e4f28f68906f1e743cd8836933f1e743cc8dcd1ba21a3c66048f5936e) (ReplayFast.packedGroup 6 0x18e47b940b79b5e196403181791b061bac15887b90f361e6405b832d1b6637142008db90e6618e47d5432d9002036a05bc659100234543cd87990c46186405b847d1b8902de32c88011a2a1e643118619016e11f46c940b79b5e360c0bc86eb0cb2018c35d86ed05621ee41fa88010ab602dc42988e9100234543cc86230c3211f463d832d0e9102de68a87990c461864308842908fa36cc67f8c7b097a02dc02889cc82f3188c40087990f3a19641588dd70f3637ec0318d831a2a186431c847d1b82281c3998def02f24c7423388031ee519666c18daf0c7219643758f568cb318e43cb87990c561d7c2ba806108da188c40086191a2a11f41588d830c821e743cd83dd07a619643498a070e5a0a2466a465980c21e743cd8dbf18f2111c43f88630e5a3eac7bc8f1d0cb2155a236c8011f3605e66d78d83100218e47c986eb00c218ac3ce879b0f321e5c3af87610e261cec39c872d1f1e359c0bc8dec856336bc4008d150f3a1e64311861908fa11b442482b10d723702236c46d0d2f360c1ee83d907a60f2c238c46708d62e5a158cdaf1b06188c40086191a2a11f446b80610c821f8424487b900921e743cd8c791b7e33f41588415083611c43968f1c88e3188c40086191a2a11f43ce879b1b7e01842388f3d0aaf00941f74471865a219c45886990e5a0da40f98d310e4236d42d585570ede1b943a2446d9b5e1f8424487b91b06190440080490f3a1e647068f111986018c4a186b90bb20ac464c841508363dbc3ce87990c46200430c8d1508fa37042368471004a1e6c6fd832d198a13fc39083f11a66219c0f988b10d2d33163cc879b0f3a37ec031878d1bce155c45988e90e5a1d12661cd831b5e200468a86230c3211f466188d78d72235a661c0611002188c30c8d1508fa360c3ce879b198a1a4c6618dbe998b190468a83dd07a60a24030879d0f363354661c8010e5a3e6a3dcc8011b5e1ee47a4848f1e851ee632083d307ba345414488010c46184425b8d830f3a1e6430c87b9198a375c348847d1b651ee632083d307ba345414488010c46184425b8d831b5e186466186930f71330e32083d307ba345414488010c46184425b8d831b5e1e7430c8cc30d1a1ee623e87b882f313d40bc4db1804a106c1f84daf9a2a3eb44008f990f3a1e6c3cc86230c320f741e986411eee11f423388491f621cb46e28dbf0d1e0a2465e494380c61e743cc89431a1536b6030868d00c5200640093769b57021c2cb84609aff1a443478d7e900318ac4004da59a2a188c30c83dd07a60a342418e5b08d61ee47b14d9189263d8a6c7c49118cf4e3422540819a2a02046c5879b0f323dd4633935d0e463b0427f802307e221ac9bc831f0f361e6439282e51a2a3c5c6bc81fc98cf1e6c3cc861f0c321c8c509851c81033d246c586511a2a1e743cd87990c46187c30c83dd07a6369423e8f3d0872119c6c78d9119621954144808118cd369632886230c3e10e47a48d8b1a2a188c30c847d1e7a368e2338d9f8f3a1e646c7868f1b2535363cc87970c3218446a64d978082105a6c6c04907c64eb26c5cd831ae234543ce879b0f32188c30c83dd07a63d2418f847d1e7a0a242338cbd1b8a1a3c6df483d8f361e643cb87230e4a13d416e8762906b194441e88349b0734547ae4a6794ce216a6bccf5d26963c2a6bac61907a6020c6144d73806600a412a807c8fc700a43f14d718ca601843968f68907b01241ee83d9082a00d441e4d6d8486086a6b2c3170271358e1f38d089ac3122440b4d5fa71622fa696cecb062e4e0a68ac7970f321a043af87611a2a18643088d470d020f9c6964d5d860a353e17282de9a9b1d843af8d4786aa1672292c52507dd350e11d935485630f741e5803b00820ac26a0c243043934fe41181f89a770a6c10d4d37806a34d6013800e9a5f1a046934d2d8092349e31e86349a4b0edc42d49438d72347a47ac825043922d647a89431169241e35a89069a47095468b4d1d8d024e8a68dc5750ebd345e01982349a2b18f41f28683111534363d883fa9a1318fc31a4d038dba1e2a67bc3370e9d0ee60f388ab10ba1eec3fe80df0772053a679c1af18520ddc08b4cf18b820dc46144cef810a003a5fec37b05192d7e5fe816116bd33b6020823899d715a42b0841099cf166427d4ce390de0fea66fc41b0cf1337616680ec99af123c2254cd39db23b5c1f04ccb8fa6221a663c56702b933063b78cbf876e1e0a659c46707e61134655c4ff0aea13ea654c19301321f3c3d34ca58142037a64ec2fb05c1324e27f84f89907190c31a4c7789fe13da639c59909f9318e00d882498bf0f9c0d04c5d8f56202c0b54c5983b2033262ac37505920f82625c649082931267378e6b07c1311e7798ef107c1311638f8764988711ac233909a98830bd41a94c338c8e30ca61fc8410e9130f62119008986f149c1fe4c3589b61052619c257046930ae0118a9b14810c061808846984f0bf41708c238eae1caa60fc63b04ca10d433c46c388961a443614c1b8c8a10525fac53d0346105c26c8bf4980b13fc27d4bf5882e13f42188b4497e71e9c583888313cd2fa65f48019002a45ea5f4d00d00463f825f3c4fb09f214d45a24bd18eca1d841d2867a8a47107c29183fc9797122c42d4bb5885a10c45a284fd09f614e428a8626976313fc5d1ca9b07e5)) (q (ReplayFast.packedGroup 6 0x3454146806101b63d2430c86110b3a03ac1248f5088af115c02e431f9d96018e0308d150f3a1e6c3cc83dd07a6018c18f86591bf61a441468cd88cb3018418f80631a2a1e743cd83dd07a61a34349828d19a916be1ca8780863f0c7c2d74125a63e04922d7c06300c234543ce879b0c4618641ee83d309060a440bc40bf8f3a29144cb8cbb109e3092031c0bf0512018a204c5dd072a2042144c6230c32345423e806100ba0f8c05b804907ba0f4c509831f265218d408782890362102432c840f0eba0b74075832d0b5e1cd47b445af8f3a1e642d7465980c21cb450345af9a961a3c6a4455195b204744fd44cd959a047c4f7446d96b22fe40b08d7a88af02dc6c686230c2212f474780611e9236446d2440f8f3a1e6420784571afe35f222bc79d0f322d7c3478bfb02c22d6a207ccad160205845d644098e5a3c02202c6971e910cb62368b00849315ec77641d58e5a3e920a4cac7175e05945d4410f816e1e6c3cc861f0c32075447140bf823618441e581d903ba020c05b879b0f32187c30c80bf0e4a1c8c08781d50a3902fe02e83e30096003a031c6230c32345403084830301018602e80b71a2a1e5c30f86190c220f641e983cb1f5e1c4c6c68fa103aa4d7406c80bb1df206c479882231db607640ac832d00c21cb439880bf107a0b744cd8c1280c334547d787131f4202dc02e8d8d03aa02ec79882231db618441e581d90c3e0f649ae8159065a3be4760831f1e2e3dd4012879b0f321c8c27f80d905ca18641e981b107ba0a24311847d1f5a383c3c680610e761dec3be8a6f1c7621e47d38d8b07e2219443588af0fda4de432d865f01fe04040fe86ef0de209240a48367032e2042030c79b0f2e1e3403080631092308466d8b89158213342d7836b037a06ec1608149028f051c408432d8f361e5c39c872f1842047c560422380ba012418b88b683ab1e643cb859906aa1d8a0c0cdad109103ae3ce879901d632e4668868d199d03ae139879d0f3237dc19640d9816e4ca2040c35f1021017602e80810d0a07546a6408181b203ac02e80bb0106084c05b80810096188c30883dd079612dc15580c71eae02dc024879d0f360f741ec86770cea01cc13440d980ba084c05b86230c2212e432c80d91e8622d474740eb80ba02ec1118083016e0204025818101d6003c62f86331a9903ae68a86230c320f741e984570052120c14687a901d632c2111c0b700921e743cd86230c3e19dc33a82650875060668a8fa71e9211ac739405d80ba0362075c6230c3e110468a80b701023e9c7a4861908fa3dcc3d48da281b302dc0c0405d87ba0f641e983cb279a02dc41c404b9e9202dc68a80490f3a1e6c1ee83d907a60f2c02e80eb01023d0c7ae93cd1eae00e433b80d91d1e088c248804b1b4903ae02e804107b20f2c1e983dd279901767a480b71a2a01243ce879b0f2e188c30c80eb0cee19d4207803f00761014204805d107e11f41d685511d463ebc7d88a070536124c67d455187b20f2c109831b0f3a1e5c1d6861103ba23542a889011dba3a7c185872111e5103e05b879d00921e6c0758675083619dc11d8f43081e00dc7658f690f7314c418580dc881f3d0c3cd879d009202dc0758677042620fc747804b116903ae05b80eb030302047ab40eb8426188c30f861107ba0f641e5803f006a00ec9de81dd01d609bc0c0840508120c6c20787b91d02385c751824506162e44629811f14511ee61ec83cb04260c6c3dc88370f7e091471f830b1c3d1efe5ce8c7f013e26323dcc3d90796084c18d861f277a1ee43df873d1dc11efe1858123024238fc1228a048f731e743cd87211aa2313c32a8d528e4302fc3cd88d30e663da2207c3d90796084c18d861103ba1e6c1ee83d31d3a334c7d588d5061602fc0ba873311a506061ee83d9042600d41378623007603ac01f861f0c220f2c18d81810a3e103c2a187211b1620d441888911ed218441e581dd0f360c2c39a88571d011c8605b83dd07b20f4c1e58cd31c723eac1858a6f26ba3afa0c0c3dd07b2084c01a826f007618441e5803f03ba3d5c1ec83cb04260c6c6c58813030222447708e3f024609145ca46ed802e4cc2372c52f07e1196634289d48ab736240b08b8082f305e46df44719e7a0f641e983dd07963ad468a8f5d0f3a1e6430f86191ea214742818cb51b6e1a3c6da40b78c561e5c3cc876106aa1e5c3cc862b0ec20d143af85750f3a012405b86e105261b7c24488010c3218441ee83d907a60f2c05d859d1dda4f3451981db1d1e4e14696446d82c62eb2196c79d0f321efa158c8c110fd02de05b82b1040626fa158c64110023454311861908fa345440082b11f2e3e6431c8f930dd60cb47338d1510023e5c2398f6e856318e4158444784c20aaa158cd151eba19042238f1905623dda223c46d0dd6111a236c6411e2a3dcc158c0250561111e1ee83d90c82188c40086191a2a11f44df83d3079611c419642b18c82188c40086191a2a11f4233879b0f320ac439382e51b5e212405b823b0c561e5c0fd882310422214458846d0d72346c223446d865a09cc34c42b19ec619044df84ff08ce188c40086191a2a11f4158832d9a2a1e746bc8cba8563188c40086191a2a11f423388490c821bac35c8f15004a2a7499541798f361e646e2868f197902de6c18179016e36bc375846d08ce) (ReplayFast.packedGroup 6 0xf5c1e88e51002201140168c210dda07ea610c01103da07ac172811509fe02ea58fc1e903da2e5408e8a2c84333974001801107ae07bc0f483d107b60f240f68e53043201fc7088b1f1c8a00ac7288241130a2e545168bf51842085c182811d02723922610c1eb03da20bc413852f18274d7c5fcc3f103f613fc172811497eb000c00281ef03d22fd258fc1ef03da086403f8e1107ae0f24077802d045a2c7c18d8bf9152208640f781ed00fe03bc016800303d204ec0698a8d01f22fee17e8a6481a7188430d80d2952307b40f48a11000a07ac0c48a9102c639325fcc21903de07b403f8e111ca603bc016822d000618840f4861b01ea03cc0a28e490276147c5fc804d18d6037428e853d1cc12fe60f782fd13552c7e0f781ed189a29b402689ac845b0c149e042199ca6000c0f481ed163e391410c8305027239241858e76843308ec001800503de07a40f6822d129e284410c8bf5852602740618e408433397400883d707a20f6c1e48bf51c2200a47288219105e209c297935f07e203e40fd4bf580b209b410b422d8476397400180110c420f5c0f483d10c360f6c1e481ed01ea03cc02e8e51005208041028e111a5605141168e490276147c29e80dd1cc12c7e1eb83db0056009c13446e5808a397400883d703de07ac1ed81ed12c627cc0268aed176a0a4c5f38305044209a4729802b040a085c7228b1f105e03dc3724be783da07ac4f981e915a2000c09c8b25023a39225dac1eb03d22b440f78963000600140618b0b013a39025d7c003028a1cda5d4c427084238ba0e4c339066208da065c2fb03910326064800901950c7604181cf063a061c2dd81b4971310d401a841496bf01dc03e84e50ded0a3e4bf811d12a90a2e14583cf051d2d6e31b8c8296b312444494b45841e4fa41044aff892a4d92566c2c709aa133a560c3e307ca1b3426d84b694a30cbc2af814d0a93294406f45458a9218342a24a83813a0e440e64a4587c60f9426c84b8946f0ccc165822104dd28ce1978744943300c40a04a1394260b8c503d3bb073a076c29d8a0694270e8c3be81db140f179427e49ef8c5e275611c823705be0b8c1cd82cb06720be405f49d18ad2158420b4285850a0a0c05f49cd88ce19f24e1c3a50bd21e2a4dfc0850956117a4d2c6850dc5215e42b8c350e1d1c463888c3511bd266e32680410d3a056c2b18442932f00e43258a369287191c33c49018d0e12bc22f4319807a0c6411c47ed8fda21aa479c647046d238e12a8029006618ec3238c33041e1f8c46bc23707420cc402448d5875617c40ed45fd89ba17f424348d38752204a0bcc5df02f122de3758698916b11a454e83f2915f17140da48918f8a222e43283f0911317040da47d58f9a1f5243dc42707dd21e62b085468d3b010434e485789c61c3a427c0390c960a9c11c48498f96015a41fc20d06ea083a41ec2570c8e08340018236907301040ad48378fc609543148236890b135c25e4481890a185c240483580522a0a3e5c7cb10d520c621183ee902717b468148038c9a33b2400c14500b11fde33982708fc317842f384fc8f53165427e479d84c2345a3cdc4e705b603a20bcc56302f11e66249844e8f2f16dc23f478d86660dba3bec3a3026e17ac0ee436f85a20dbc05f477b9d8a3874384c1ef03da00cc38447379ca61c8472447359dca064c756470980521c22397c1931c311c860f481ed1ac91c2612a80768de300ac0f581ed278908b606a851c82eb07bc4e881e912fe028c4d286c7023a05d408d80450c420f5c31283c906360884116822f0f7e056c029843b13851bbe0f581ed02251b1e0f781e903da2a7c4aa809f14311a7632684148d2f18bc31486b30d5a137c387469389c61c22347c12d07fe19d63fb88748cc7158432dc5e701b119662ca84608c4f0e742f2818303b1188e414932707fa1cdc10e42c18d1e0b0230fc5650e9d06ae2b081aa8c331a1432184588c230dd49f546038bf618043018389198114b61db877085830b0437a44718196031c2f581370746020c0ec44578ae60d0c0ae440f881e02340488994881f2bfc0478962880b091432f8d5f04390f862b9815887bb1a74363870c87b3237c38686630d0a11621e9c63b04150f36318862d0ced0f2e2ca84fa869f190c37d86e2863f16ec2e084fa85d316dc2de84fa85131a049f1404980923152124c0491769088e0248bf483ab01245f341a380922d120c0c049069d05e6024852c821f012417440eb80920f3206dc04910f503660248626817f01241f040bb95360fc205bc73f0d890126024868907ca02dc445406388ca122422f4061804a017644483f0809712ac231404981d602ec024820501b101261ee862301d602ec01480ed0c3e0f64015815d00c2036c02e81a307a634541468f490d2e05e4031804b016e01243ce879b0cee110c05f84171b3e14f46b88ed88177018406d805d03460f741e98d15051a3d2434b8179016e36340c08611079635e49ae810f051202ec0ec853d044632dc3998f36834734541ee83d3051a03ac20281d5034505e63ce879b02f1075668a8d79005611c20d1c06103021e6c65e937503a903ae7a48697016e01741f180490096003c22b80830c6a0f741e98d15051a35d403080db063e03ac0d1932501721d742078eec81d7017402583e3001e115c04183dd07a6))) (q (q (ReplayFast.packedGroup 6 0x13543c08c150d6e1c32079c1e905da05844fe80f3065e0c9c60b8bc503d2058449283830e2e1d8a1c1c6210c260f5c1e4832997ce1d3a079c2ed02c207a449281eb01e60e141c1838917762f341d7822184420ca41ee86d30ec90f761ed83c905550ca630983c90ea23084627878a857718941ed86cf0e1903ce176816103de07a44c081eb0c4a0f6c07982bf05760b1c0a48bbb182a0f7438686cf0ecd03ce176816103d203cc5e289fd03de26040ef866906ba21643fe83c100be1e4c1948861114223f442a871f181a16b40d440f383be0bb40b0866906ba21643fe89fd01e611b40a741a981ea053c0d4850f008e2c1a42ac2ed06ba05840f48a1b10871dbc60c47f78c4a0f6c33888de8f27013c2698731829e064c070466983d21e543c98c150cde305a236c1e905da05840f78981124a27f431283db009e2fbc236879507b23052236c2ed03d205844fe81ef1302013c5f7804501e624941ae862103be07ac312861b07820ca40d4846d088611f43358669070f1a2431a435b8c4a186c24342ed93fa0f5c0f781e903be07ac1ed81ed15b625ac1c38be317020d6c38b8715164204545b78359064e03dc2ac8e07040a2bd43378b7d058e21643fe93db029e0bb4022804f03e21fdc5a74205809a0b0c102814e86b70f440f58be3170207a456d838713fa18941ed8b7f065e157c61288df16fa31243a8873106b60d645828b2105fa0a42398c1eb03de25ac26a82c70abe0cbc3c981df10c221541e088eb102a210c02f87491466194c32a8b4f0e6207ac0f7896b03d22b6c31086250bb6175c0e08b6716ea037c200804508811cc630983c90f161adc0f58af503de25ac16381e915b624841eb8731165a313c58a8a83013a0a7408d82130635313e1eb83db0db208849d1826a989307ac1ed862513fa2dfc197855f184a237c5be87670d0a30d67b08f550dd63d6a612c1eb16fe1e4c1e881e915b60e1c0f7896b1242077c31283db0ca2186431c87490e1a23ac5be82c710c20d6c1ac8b05164230843b3862f0a4219da610c61307922f9a5f1c7690ec61da430983c90f161a143b2474583be1d125a0c1ef03d225dc1638be0941f07a40f58be302c62d024f8c1e903d607b44f88163141d1d1645988e90e89304e03481930295286e0b085b3183127f60f481eb03da286c0b089fc8cdf18941ed866f11bd1e7e06f87bb0f3d03e601180f907e51dde2db877686970d2c170407183c6079c0f0895b00e22b425fdc56d02b92fe65fc8e35048638925fcc24104963caa5fac1770b7716ec6144be78c321e2a5e1c1370bd607625dac2d301d92ebe13f817918952c7e20b84d902b52a6623084d708c52a4634087750ec91b2e36584db0e1d20c600c88308f1b0e64108878d108d198e26b82e909fa198c27d4a658076031240dc27b103528b617e8846937301fc03c802904d526b60f781e907b60f2406480c500720aaa4d5c7131ced26563898ea0911700dc06248498a4e14a476f48138c4a186c31a8637090d1cde0f781e927251bb631081ef0c4a07b421c807e8dcb07bc0f48525807612ac062446f883601e2147d39903f1091e0f481ed08dd08be17e872a84330f5c1e883db079231242818e5c842f009429242058ffa2162069c36b0edd017600883d703de07a40f583d107b60f2472e822f01a625e4568828f172a085c079805d17860814728421783de07a40698979045e0a3c72e801107ae0f441ed83c91c8a00ac72881eb03da1ecc000886b1825034e1178e5d00220f5c0f781eb07a20f6c1e486ed01a6091c4b186e5051e384401488490001034e376822f03de07ac10b89631372034c07987371359085e376822f1cba00441eb83d107b60f245fa828f1026394c10c8be70dca0c1470882170052209c424c3b51ca1204e117828f0dda397400883d703de0f441ed83c903da204c708870900fe394402e8bb504422f9a409c2130dda2ebc11746ed845e397472280271c221b9412386ed051e0f241ed83d707a200ac72880271c2200440f581ed154e1ecc411886b17f11bb672280271c221b9406981ef135a26e4376873785ba26aa376c0271c223974015801103d607b4172811509fe1bb442483f08ddb0f241ed83d707a239440f781f3050e26521dac86326be0fc407b81fa851f07bc0f6823b009a01fc708422f83da07ac11789f2848f00140f481eb068a05840c38e4c845f086406981ed14da07bc4a781e914222fd4527822f1522084c00186210c260f2439087371cee0a3c2a381ab0d3a091c409839515310a3e0f68a8f082e14c4730424783de07b410c80d314da253c0f48a1117ea293c110807f151a091c07780f917f600b2123c1ef03da253c10c80d314da07a45088bf5149e088451682c300fe38441eb81eb07a20f6c1e48e450056045472882dd048e2a040b08e450056380c00281e903d60f441ed8e4d076a061c1b1836705ba0a1c65340d38432000c310861303de07a40f6830502723924069823b00fe08dc708864d1cee151c7308531051e013454740d3800607b40f483050272392458f82191cba00440698255005608147088e45028a016453287c501f2222a069c00303da07a418281391c92397400883d707a20f6c1e48e510dda38440138e4500ba28445488123151e034c54680f92665017607a80f300b91bb672e83c907b6) (ReplayFast.packedGroup 6 0x2d4069816703de07a40b2895b01e62b74163879503da27a40ef862507b60f245658359064e0a441d7876707121a241e0886100be242c3c086bb15920abc04d806909060a34569808f0291052e05a81eb03d2184c1e485cf075e1e2c0f580b501a605940b381e90b9a2b542e783af12361b5c0a5835f06b22b84565819b8e3a4eb20a5c0d3016a059c0b281e903d6173c1d785cd15aa1b7456483850dae1b4435b81ed13d2246c2e58ad907062b7c19781ef12b603cc56e84d5058e077c416865315a2100415d40f381a607a405a816702ca07ac48d819a81a707bc0f4862507b6052c491897701a613542698be107b22f52069c1e9029602d44f881eb159e034c507855f0442169c0ef80f3075e173c45988e90e5a28ca079c61307921e2c11080b513e2034c507855f03d207ac0a58acf0b4e077c07988b311d20cbc31283db0352237c3288748835307a40a58221016a27c40698a0f0abe07ac56785a703be03cc304847710d20cbc0f789770c4218945a081a90f262f540e182ed808a110a0e1c47710d21cc2079c0b501a6283c0f4814b1246172c2bc85cd17ba2f640798be103860a4436886d7057607a420084a917aa194c7c842bb8c42184c29f8765053b1c6c27d41c38c260f243c581a9829607a4491861881e718941ed86cd0e19034e11081e90296248c05a81eb038606a406985cf01e508860f4814b124607ac31283db0f2a1e3c5f083af1842237a0d4c1e9029607ac49180b513e218841eb855d17aa0e0c1d782210e9e06a45a081e917c2070c0f7897707b60f2432886731726013419580e10fba017c41988d9049a133c10986b70d760aac5d9422183d207bc4bb81eb159e189430d808d090e2f5a0d4c62507b606a20e1c1e903de25dc31283db09aa134c5f08bd5035319b446f40d3816a07a40f5814b159e169c0f7897713e2077c31283db1166216c30488fb274e2264434847701a62f8446f866f0cda2e4c5ea82c306561e4a069c0b503d207ac0a58acf0b4e07bc4bb89f1058e07a40f7897703d62b3c0698be50e2a1c5c5ed8bc1064e0d8c3c981a8829702d44f881ef03d2077c0f581ed02c617444b0814b075e1e3c0e18b3f09aa0a743b386890442283c38a871716762c7408a85a10ab203dc42d8ebb113215ec28542218c36052c3b3868903d602d40b18625057607ac05a816303862cfc0f4814b075e1cb411042bb8b4611f459b429d82961d8a102c6850ecd070e0f580b502c6247c0cdc62507b6066a0a5c1eb016a058c48f862507b6052c0cd8b3e8297052c0f580b502c6247c310861307ae0f240e18291040a0ca450742058d6e07bc0f5816312c22c2404e84d5058e1e542e889f103be157c10288b310a2182442288d9102a21a414e84cf1506037c32a811d043a011c412420583d6247c31081ef03d218942d28b430c321d4410286490dae032474c865308722cd2148c61307921e2a0e1c0b50c260f240e1878a844302d44f8855f065e07bc0f5816312c213543ca85d10e89070e0f781eb02c6258448f85d113e21adc36986d90dba2ce404f820503860e0c50741c38abe070a102c1eb123e16942d08b430e362cea0e1c1ef03d6258426a82c70f2a18840ef86251166214430488d9273e21a4267849b01be194432983f5008a110459a414b83de07ac05a816312c2247c4f881e907620e540df81bb07220e341d78b0916460aec1c18b3f141e1354528804d04422baa05ac0b5126a18941ed814b1b0a066e386861911bd05862ee85ae829707b405a8a8702c2361c2af832f040a07ac59e81ef137607a45ef81df07a20f6c16384d50336052c1b18367032a06646948caf14aa01342908c64833724d40f68a8703de26ec0f48bdf03d60e540df81bb07220e341d78a5119d234e46108045009a28dc632414b8386135416388110782065c0cd805f147601a40dc814a83870b1c0e181c1037a0f0402f8a3b1825058610280b5126a07b454381eb03de26ec0f48bdf05da0584195832718ca34a433783831b0a0ebc26a85dd03da2a1c0f58b3d03d22f7c0ef87190e2e36042ad85ad0ab2299a102c0b5126a07a45ef81eb0c4a0f6c3ca878f0f2236141d7855b0ea21c3446f86c908b1058605a83dd05da05840f68a8703d62cf40f789bb03d22f7c0ef83c10f0628ec1db829118ca01343b982051b010a4605a83dd05da05840f789bb0cde0a4426a8d8487bb24d40f48bdf03d60e5407942ed83d602d459e81e917be0d8c1b58d290e2e156a148c1ed150e07ac59e81e917be077c1e0878314760edc1028d810b5a156407a8811037a052a102c7150ab616cc3b7416183de26ec16182c718ca19bc6c240b583de07a40ef89fd05da05841ae8981016a18042fd85590aba157c6068bef182e081414883dd10c20b0c1638b9f0fee30521eec1e9064e1c645e2429183d223f438a8842840b07a449281eb071203ce1c183ae816b07a4176816103de2604492835d13fa07ac0798b9f009a0b0c1958205075e0f7460a84d50706305c32a80b501c230fc3ee40b586560b0c02681e903d60f441ed808b032605240a782910ffe07c453080b487bb07bc0f4898103be18941ed870d0d9a0aec60080c9177613243ec83851c0a1e7a102c9fd065607bc0f4816113020b0c026835d03be18941ed878f0712081443083c10326242c02f80e10bee)) (q (ReplayFast.packedGroup 6 0x279a5bfc30b1a812df60dc8b7d0f55172e20a85cb02b52a1e0dc8a870f552df698f812c96eb1a2423147cb80461f2a485c7132509035e9d481cd01ae242a2e5c46d0956172c4df4923803e248a5b3c23b1459279e23389e691af30cc12b820f11ae08325adc75f169f0e7c3c54b438b86121a5a0c4b5054e16ba59fc72b0e462cf619e861e9673187c39446698d0e19a24f3c9e707dd2cde2bd8467267d2cb6281838314d621aa570c24315c12c8e0c9897696430a6c0554b1d803e424258ac019084e2c1a584c293060a200a582c63d21992bfe20d88b08fdb11a43f64af5884e200251dc63d147513de06c81a30a2a13da54eca9d0aad2bae31e92c095c3209469d4adf8966128c06c4adb8a5e22144f38556959f18f49694acb8b361182564c143024d2b0613d802308e6064c04c83f295371c4c91349718e26468a427c71323691c5e4b884b5054e213c4cb8a9b0e2e11c254dc971096a0a9c427899708e201cc20a4a87901605c2530c2450435295e2bd934c8e1711ac2fd46938e161a4c16d82d900f5295624893469087190442149d38c82274a528c1e303ca03ea3cfc4210f3d28ee31c92d8946f18e431e930a946718e492f4a1b88424b223f6d3630fda0fca507c025003e423a3e8c7d1104527f63d9887515fd27c62108b0693a718e494049bb92d6423249ac01f126902665588098934b18f485c41f784f607da4c0c5ef03b125de239827b013125ae00e801b22f5258638990ba851f090c1478d6c926b008c831492588ca2e8a491c473174502ee01180ba8f73140c3dc4921a116007c92b491f803e006c8ca491b88e62c1a475c6410c7a424a126c47711f90416126810511b523a623987fa91c71f5c05348df892a0a6c3db48bb804a008c8bb48b98b36118a458c465160d22b6011918690bb00848d44859819e01ea42ac51109ed211624a88928e2f0b5c38b48438c724732420c503174520f621090148e2f08d411c833304e11a6638b86989073092c212865d10da1e7a41bc42307f50d8e1b1807a9067182c30b84b6904315c403b481788423434194480d8842338a3ffc2cd017d1f2e0a2842707061f2c02c47f7802e00847f347e18e2649f23ecca9b07050e9e1d381d8861315ec18484f28f73008c1f887b10f3d1a4638991408cbb10849af8863115a4d5419486910cb91e7e29483fc8f27149c1ff4571a7ba05642b8807a8f1b158428e4751817e2e3c31085408e93119c5f94745884223b2030c42704960182398c23b03f510260f084088e2f22c4410471582fa1b72386c399017d1b9621183fc8dbf0e6436f46d98c521b6236fc39b10051b761b881b08db314d44e884f88cb7118c54c865a8da700cc11b46a18c5618a436f86a10ebd1b468809105091e43fa367c33502b11b361d381dc8d7707b40f581108d1b14d421883c08cef1f8425c466f8af61132334c4a908c62ebc22f4663862e0b7a32fc5b50b7a118232cc42107f9195629b84f88ca71654311c5a30cc6118a304c3f30f620ffa301c5b501b1180601a8435082d17ee2bd935a8bef090c21080608ba307b40f581151cf5173e23287ae8b9b108c12080608b9705e423144098f1e10220cdc7950335034e0f380d28447191411145af8c9226921dac0250769169e320878c865f18ac61342bd8c860cba148c2bd052116960098a56834b1e440d240f389aa03ca117c641045d14960428524869f19fc1a741ab8bbe06aa2d1c6890cb1157e01988368ab718ec41e45218c8a307a241c3e710190c962d9832488fb0e8c5e1437b86f622ba123c03f048d11b604286e487c3193441c43dd8bda2b021ecc64517110f063268d9687631c2447143af86860f821c4c6230cbd0e0e00c842707e10d8e19f815886b30f8c9df432f8df619da194c4210aad0c9e24a829b102d0bb6325803d054208e2160c53107f90aee16482a885231af42674221a28a4564247914a840b1b5c3c541c3803e2e8a0d4c5a50ed5066e26a88b90f69059e33f8d26808f2a44023416583de07a460089d3013a34120a5c67f0df6190c37041498cfe2d6a079c2c70de9034e16384d5117502d617e83830e49011e02381e903d6062c775406984ca0832023c069040a01a435b814b03d602d4069816703de07a40b2895b01e62b7426a87951236077c0a4804703362b3446c88b30b4a16845708ad70ea21c6a0cdc0b501a6059c0b28069029607ac0f480f315ba194402381eb03d2246c0f689e90c420f5c3a7868515be0cbc3298ad10352066c2d285a115c21c6c56b419b808e052435b81eb03de07a44ad84d5058e1e5448d81ed13d2077c42e88ab0ffa1eec35a814f01c21bd400d87a70f9e070c570819b0e362b2c07b8ad683870b0434680988353188431282ec808f07ac0f781e912b6135416381ed13d218841eb86430c92192c36c86d70e9e2b240648ad515be02847508e931d323a2432986550c461ee43d1804714a105260f581e9123607b44f4855f07062b7a034c14b03d602d4069816703de07a40b2895b01e62b7426a82c70f2a246c0f689e903be01a457085a506be1dbc47d88b30ab2157c56b8adf0e320e0c56583af064e180a034c14b03d602d4069816703de07a40b2895b01e62b7426a879503da27a40ef80690e2e1c7c56f8ad7065e157c2d0885d10821d243288c3480d3186c1e8814b03d6) (q (ReplayFast.packedGroup 6 0xf6c14686a90d4e1a7c30d862508fe0a1c05a800508c6081c3788595176502d61f2800f08aa02d43af49c780a6254a2e8ce150ba23a645968e948457271c1ed83d1051a1aa4353869f0455297e1e482bb02fe3a2474c82451c2905fe0f781e902fd08ae1ed83d1050e0a341158a5f0006188430d81ff0d762ea428e822e9753358c333872494bf000c516422b80060f6c1e88287051a28b4001862107ae186c1ed826f03fe08ac35d8d630e9e297a4e3c61b0c4a11fc1f283d107b60a3435486a70d3e0a1c2328ba91a06271c5d881ef03da3434101807e9a1b00d43108625087234243328722938f0f441ed828d0d4e0a1c01486a907ae07bc0f6807900ee07fc13289c70e4934162a384f899db0f946764d038046007c7224ba987b60f443788286933b2ea471b84231f091ef624a84230f7905fe0bf87bd133a028c4bc47bd83de07a43de4cff8c2607bc0f486250072030c06282a7096d33f62ba8345008d33be7a083d703d20f441ed83c903da3d849e68e8d1d92124c14d8a7714a6047c5db4c1f8c76307a676c02f19dd33a63ab872499bf0bbc16f422984520b7a66dc2fd0c821ca266cc4210fe5332e234933e9973159c0ac4c0d89fa13ec2b085e70a8d2ff604280cc8c3f1d3c30f856b09f12fd611b82cb0471241e12c829f1a2d16be02082a1046a0b642d747ff8f1619ec2f484fc8acf159c2b684f88787158c98d420383fe080c39540698c7601a20bbc17703b60f0c5fa43a38ac216fc06c41d7874604fc0eb45f983b2076c01b813e899f00c409c43bd87ee10a21d9c607077a0ecc2fc86b9099e241c3c043ad859a0eb20b9c17303b518ce314862f0d55089e1f286330c5a1ab435985c509be11fa081c1af0206089c61443a187421ffa528c4e108fd201616982868fd30e6418d47e78fca303236ec2fd19710dc61688bfc80b7016c0d8cf4b02531c4c7b24107889a332c04a405b860a041c02d8ee903620bc417b812906e204342dd84fa86e307940f181df03ce07844f489470746284c07180be825307940f181e10212054427c84fb1d8e147c2ba8129282a05aa0d8c05b020e009c17081b109f604640dac3710b7506c628c810680b7041c1f381b105c2016c0d641b185fe041a09bc2dd09fa13ec086818b031a020c3be41078dba0b9475881e503c6078418288050fce504c0d887e909f213ec28f81070b0a04a40da8ec7026e27a23f4ceb10dba0b9440281b11cae006c3f487cf03c6079c52885971e8a02542348f38836b0ddc0da4a5183623ac436e82e5100a1f9ca0982dd03ca078418284fd0a3e04a47638137031620261bb888883633ac436e82e5100a1fa440481e503c60784774816b0aea13f427d847d020e27a41bb81b0900b336452846dd83c60784170834511de3ba40b488050fca336c18f86dc99b73ac44778cdf08fa336a66fceb103ca078c0f089e9020e336e27c84ff181a33660118f389413145427d470d83ca078c0f381e113d201944ad4185866a282202dc02703c6079c0f0818502fa060c007811100b6256a198c3310e192756318800b13a9298e14f8a6286331dd43408a910ec2178c2da859c854b0a9418c4a698c72146427d84f90bbe29a42a3426d907609141368af499ab0444a15811699a70a144db4ae78c8a18d2504c567141103fe5378ae7060a1fac16f82e501fd33460c18a128cbf00f409c465b8cbe196a667c2fd199d3316187803d198a0b7a667c64104153316188833b027126060618981018d330e01c823089cf139c38741b18b8206c22e3c5c71851330601e8317046132f600182fd05be32e62d382e0876b008c12f8241076a016265bc72b0e4615bc19e874e81ff051400a80fe8c4718bc311465b8ac2196a65ac5b50ac2177c06c4cafa7da19e2534ca690e5132b6234844c994f2a640bd846298f70cc419b872498f34adc14d928e98d71c4c8584c658c8a11625edc303108d22be31e8bda817b02f40c7410b821622ba62fc64525b9315604392048fdb006c3f647178c921c5a474c01f11d1066e0f3819a81a71e540694223807e088a1c3c3e5070d200600a88008ca71a2432948d78c76235a4b5c01f12d50a462638290857b18dc15e4acb810e2b2a45cc0871171180632286008e4300f43904c4f87ca00ec677481d9f662074825471185b21c42624c6810c7a0d621bec2d106fa0a3261fc60d0b3930d63ba875e84ff12a413f4c2787ca191c612c68908b11b4e32382610da530861f18d36983f099460cc029041d2166013885891af001c00588d68b970214255803b0b9528c61f28a30898312ac2604c178eea4fea60ac6ab0d921d7a5edc68917b52f66993882907f62f6410d4acb8d122b2a45cc68911711cc61728730959306e45644c1385ca4d8a479c25711e530360f181e501f91b0624486c09803007c3d948d78c8e235a5f7c52b16f92f961828b7c97c720bc69d4be18eea1aaa5efc57b089d1a5e3ba8a910ec21a5c1e3867a97bb1bec33c4bdb8eea2eca5ecc23b19bd2bd60118af497af0eac3c54bb38e561c9432f8bb28e2f1c5c37d8b4097ab20949b34b5b8eea2d6c5484bcd8eea1caa095c14502552f1623490a0978706e40b84bc1914614ca5ddc46920f92ece2b5851c973f1b9c0fc4b9399ee1ca25c7c78b0ebd1a6634c81f89713090c47a4b81905e08724f3c86b110e) (ReplayFast.packedGroup 6 0x7b401b813b0272147c27a83050a5a001437782951cb23acc714801b11da108c79d452d806e07bc0f4824f0a5a0312399c0230f651c2601281fa8db7119499f46d583de07b4677405d80ba103e0f781eb081e2d1c4de808b19611b1e24888c326861122354c017266917462e88e908d470f5c0f783db03da00c44dc446f891e319a15dc75d08b10a560f781ed00ee01e406ec23b083603720ffc46b0896221c759801b0f6505d60f781e902ea07fc14a809112ea028c4c9429583de07a40f5895f0146256a0ffc1e903d6023c04f808d158d05d60ba808d057505d60f781eb133202444b240f187ae0f441ed83c91c2239842118b96808707fc078804317521884309872102ea33fc2a38005052a13f2193c1e903da0c245368a1102462a3a184c3091a7a047c5e34309824204745f641ff8086184c0f481eb0c3607fc2ce820181060a020ffc0f1175205d402180f11752184c1e883db19fe003414681ff176105d61e883db07c61934693404381e2010c326804107c62ea41e883db079205d411a8d1b055d05d607880430c9a01041f18ba90e12184c312820104ae003c18484bd1335010e078872117521bc40f8817500861dec73f8ed11d4a3b347698491002a2124449404397521bc4078872102ea188430985470c4a12e43848327008638f4116c7131c65010e23786f1045a3aec73d8491008508b6237822d14dd11be29485311f450c9e7178e931f1a3ae47bf81450a561b1a0bac62101e21c8430985470c4a12e45d484fd02ea0a561f380f11752190451682fd05c208a43ae863482eb0f9c39086f10e1218841e8862507b60f24001820708760a3416f830503fe0abc619823302fe3a4c73f8ea10a6205d2119c46f133a3daa0ffc64b1a1105d673f8e1514de39ea021c1750086224a0c3c2570c8e08ca0b2ca7b14ea1ccc53f40f197521bc40c3800501e23c9c75d8e65152a20bc516823b03fe24ca078c29517521bc407886430c52061c0b28d2b060a3c841eb86f1001200140f483c903da0c6c09d83271d723e1473086a31c5e318c41d46a38c4207bc31281ed087201e2193c51f0c4207bc31281ed064e083c03b82dd0882011c2ba846f01ba0ff4438887511064e2c227821f09120a4c2388a5e88df26747b884251c550c9e1eb81ef07b607b411d826f08de0372078c18702ca002435180f1064e3c82078c6a307b60f2415586130c4a12dc0f481eb03da3d1c7b08f411d923acc2488c2f161e294c5db80f1023e224a193c1e903da04e409d83050a3e3d841938f408d4707bc0f486130c4a12dc1ed83c905560324746429597524f045d4818706120a541eb83c9030e00240f681e902760c6a184c00d07a20f6c68d42958a3e0c140c38009000a05945d4861303de18941ed83c9096e0aac2388f411e422d9c10e882f10e60ffc74684911e8d061e0b286210c2607bc0f481ed135a0a540c38037049e1a9c36a86db02761a8c29f418782ca3d040c38295005e002c00189ad17520f5c1ed86851a2a190c1378a2c830f0a547a389ad175207bc0f481eb0186031436d86d5030e06243788d1507ce3b247758eb31e763d3401185290a060c220c3c6130c36061c351859c830f07a40f581871a521a8e1f38d148a5b0a4c6b042bb83d207ac587809d15a90a560b286130c4a12e41e482bb135a0f5c1e883db1e8e4f347a08e8d134214b47a0849103de07a414a829707a20f6c1468e590d461f7c2348f3a8d470d3c7aa868b03d607bc4b28e0b0c420f5c0f481df0d52275c1b585b30e9e3d9c47087710e8632fa296c9a109221adc0f481eb07a20f6c04e8ad5051a3964345808d17ee1aa43518c070a5a300a4d0c491134133be0188078934307bc4d081eb161e1adc1e883db051a3964345808d19f61aa43518d0b1a0e14b61b585b301e614b446849ad82ca2ea430983d703de07ac1e8862507b60f240f684b7055626b47a38f61279a3d047468e591a1a0a6c58789a101a202347148cef1b1e00a42374cef87b60f2415586130c4a12dc1eb81ef07a207b47a38f61279a3d047468d0d19de0a6c6c7803114a626840278e2882cb0f441ed8165051934b61f193ca82cb2ea40b283e31a3a19247b04d2ba7822ea268dc28d1a1319fc6844a6583de07a425a8a6482cb2ea40b28d2b1a5a07bc0f483db07921adc15580c907a20a346988d1a9a673d9c3898f4c9a630f8c0f481ed0276103468e4d2d82ca3a32695c03b1d19349e68e828c9a2b2ea41e883db1a120a320b2cd270c26189435b809b097a0f6c1e482ab007e091c68a82e11a5205941aa8f471e9a15ec7754d298c26186c6a34d15975207bc0f6820703fe01dc68a4d2787922ea468dc3d706364f02617c3d707a20f6c1e48c2e881707a40f68407081604ea68ac6130c4a1adc04d84bd07b60f2415583d707a23d1c71493cd09260a6c3ed4c2f85364f323edc1ef03da294c4d0804d185d05960f781e90fb60592686c48f09263a4a5d9c1ed00f2292c03b4bb18d022d6a5d4c3d107b60a1a445c02503de07b4583800108364d7c6a1807e902f12541ff46ed87ae0f6c324864304d61bb2353c1ef03d2222a34fc6250c3611fa22ac24b048a3c0a115ce231c6e205c71742058c2618943228643097d02d630983d10c4a186c1ed83c9051a11fc34f86a70d5202d42288387040a1d7a05ac22b07a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18941e481ed091214b43db81ff040212fc21c864b06360c9c4ce807f27da0b7a100c4a906b21dea0ffc04707ae0f441ed83c9081a1d420bac63f0d12011c2ca84fd070e116c2068c0c82d3010c5658eea828f1ecc44a83c907a20f5c1ed8c4703d607b427984ff0a06051c753408f8086023c0428e8c811f010c34481ef03d20f6c1e481ed0b46117c244808f1d2a11b42208f7f0f6621d41fd841b084610847198f9d005e01fc22380c2811f010c047846d1329023e134808f0a5614a47c6408f80861a2422f848911261c4c7c640439cb2023c02181eb03da2e8c27f814785fe0452047c08f008711a42398f950086114a047c14702d23bac0f481eb04010236047808c82d33acc0a38e8d00863bac2298f471eb6010c3d9886b07b60f249958c2b03fe2c1c27f84890922106c67381751efe1a741544091837205a467e8294811f07bc0f481eb011e2b4c045897a811f07bc0f481eb0122023c4ad41bd8cc21d3a0a3ce591802221c0f481eb0086114c0a380d51e8e3d6c784846904f60cb42264147808609a400087cd1802221c0f481df03d607b47058f471d663d6c234819312462c04569809513ea1414283844b057e09f40de81bb0992051a229c63d182d11261f393a288830214480440f8412224a046c1ef03d207ac5d68ac7011a25d2205c023004a39143788e4e8803009c08943c3a6a632b214ec67f276d0a560dc8c5c84d3011c764424f87ae07bc1ed81ed04de09ac01a802900f1091e0f78bb284670f8c6324209808e3b0c2988efe832f013c07e4195832e06544084205860a23d20bfc51909f101762498bde808f396402e82950c42184c0f781e907b60f240f6817f006e04ec3908205008e1a9c12788d305561bb43428a650ebe14fc1f3829c808f0a54023817f0e4208140f481ed006e04e416e805d07ae07bc1ed8005001a1b5403b826b149619cc3358ce8840b07a40f6817f006e04e4182805d07ae0f441ed83c9279a38a47848241002623d20bfc05d040a189430d847f0e4205fc7468f3b1e8e11a41ed83d704d23c241eb81ef07a20f6c1e493cd1c520904068898682ff3a340f681e9040a00c409d83db07921c84154861b0c4a11fc021861302ea12e425e84010d4618e4696405d8e4208140218295008e07a40f6805d099e00a416e93d480bb081402186210c26189430d83db0792091c1fa843b00ba00dc15484b908fe05fc11980f082ff103c0bf8e4080bb189431081e9040a082412383f508760f24021861307ae07bc30d83db03da04ec29f83e7001e1904667847f04de017411580f1055612dc0618232841308140218295008e0f5c0f483db03da0014004813905ba0844104863b04dd091e102804307ae0f6c17e824704de333a123c3c9040a010c30981ef03d2189430d83db0c7608440028003000e08ac23f82ab018612f47a08247089208ce0ba8e8c8457190c9d64205852a0f5c1ed83e50d8e1c841e18009000600c4344846108c608141378a2d0c420f0c01f862500620f943638009052a0f240f481eb03121a242308463040a11041eb872107b609bc2448465055208cc115840b0e861154796440b83d207ac5ca8aed18de102c0b18e82845708ac715440b83de07a46168b95013a2612102c20510250f0e39086c707ca0a5402381e903da04ec09c830505ba0f0c00286890816116c22986a50ba2081422c45d187921a2422d851f07b60aa435d85d11d191aee3108625080211022e8cf2109121aec25485d10e860874417887307fe3d0235dc3db07ae09a40f781ed0ef638a43a18c2d1306013c51246a587ae0f441ed852d04de2d12296c20514b9114e14a83c30d12102c22d81e903da001409d83e50c4207bc31286d500ee1004525843888170a541e181ed000a1c841f2862107ae07bc31283db0d4a114c351807704d610e4312861b081634742434453852a0f0c35284530eba106c2968c4b046519de61c8c8501462e922e8ce111c5e388c00e86768a5b0f5c39083db052a07b40f4804702720f0c16e80050d760f24352826f0eba106c22986c70552188430d8233048e1054314820f0a3a14b42e88e2903de07a43a187710ef6260c04f8b8c8ef730bc7b0477183de07a43ed8989013a2e62352c68907ca204c32186a48ebb0f0c2298295008e0f2434481e903da04e416e813b07b61b1c39082a907ca1884309875d1026191429f8e8d09f626cc0bf475d8c420f5c3a7835b0eea203a352c6130c4a186c5ad848687870a5402381e903da04e416e813b0e420f943108613001e1a2423084630d4a12a429f81ad07851d0e12082451e250f0e31083d70c4a186c30c874f07861a8c243802d0eea2412352c295079207a4344846108c60f940f6813b0d8e184c312861b097e1e2c206875f0c6a1a9424346c783de07a41ed83c9006e021412780c5095e1c841554295852a1654699467783de07a40f6939111da224c417821f043a028c0508e2900a625220bac1ef03d207ac0ba87df0cee32840458b0c8cef02740508bf6852b0a54699452d9e521c4c79a4449935639aa14acf47048e010c390857507ae07bc0f483d10c4a0f6c1e481ed1e824f3414a867705523a34248852d08921b1c440851f264e20a409e813b07f60c14018821d1c52014402989508a5b05d472c429587920f5c1e8872107b64f341238f4103d2) (ReplayFast.packedGroup 6 0xd443b383a505c50efe1c685db03990eee02783230aba05321dcc39903d501b6566806d07b5010e02193c0829f0ee41dd83bf0a92053a36ec7dd0f761ff445583bb02990d061a080be8dab176426288b28d8f078c2d98d2506490eb616d83ac8857195c21546bb8e960362353c5e503b51a9608e83230299072e2ed81ca8d4718ac39141dd873a0772097c12f0be2076234fc5bd09ba036234cc73f0efd19fe33f8699146a048c5144699823a047c629467f973a28140908b9087b713541ed4673a4b24b0413d90a48cd74afc96086eb258519a611c8bf503920b8c32dc36d073602fa329c647007a0c5c31c81ed055e18d2312c01d04f611ac311c6eb0d31188600c801f1f6d186e321863717b9184e50f81cc8c073fe47f882431fe5174627a872a8b5345dc12291828b4f090c80d8421203916961218fe28b47403c41e900c8aaf47cc8fd84271fe915461208fde8a5b475c8f0852723b5128625080d88a0f009495c44f7804a16a40fe41d783ae076a25fc025265512f616886ac88db4234233908e88ab420413d9222888f014407044438c2a1d3a207c6ab08170b541434401a59611a495a43db858e037a1ebc59906ae04dc47743d18c9a0f8458f85e101b10a5600d8193052903de09d81410ada03da1e4c5e50bd613f21d1c21f273604b21d0c1510275097612c825d017d0e061f3828886df10d401a807a83df00ac0f74361a25e0d6e3899136868f4994389925c86631a242e5432d800e18d2193c2e305be1b7c173c36d017d010e02186dc857f010c65e42af80862752154c04307410a1602183a284fb010c32d42758086329a134c0430c4509860218cb4849f010c669424980860cc2123c04311ad08b602184f68447010c56f42198086194a104c0430cd108060218bae83ff010c1424179808605e20f7c0430b4d07b602189ee83d7010c1b74049808601220f4c0430491077e021822283ab010c0ea41a38086068a0c0c0430301043e021810e838f010c1c040eb808603aa0bdc04302f5036e02180da81b3010c06c40bf808602fa0e2c421134e0fea0bac0430c52056c2f08b1f09f21b643014147808600ec0428413196a118a07cc01f19b103de19a815c81e31f442d240d58aa22caa068c7f9275e0d1a048c4910895023e27c859c811b19141444047801201e2021c043012207a40f580870501010e04883e50086011c06a8683011a1914409408d81e20244023846d1e7602347388e99003e023c0c98ebd01a207fc013841b028d034679d826901e20244023846d011a3a64738801f0f4e4ecc0dc862103de07a431281ed088638dc06889791292029c029848912e61a74127408d81e20244021804708da3cec2328b15011a106c07b81471c22385400f808f0e5e011c046841b01ee03e40a3c1ef03da239207ccf3b0086119458a8e11003e2e8c27f86ee81ef3cec0218465162a38a4008808d083609a4078804703de07b403f824f0d3a0f04244851f01ee1edc5848b7c81ef0244023846d1d1902360218f3b08ca023458340f19e7602440218e4d003e09a4023846d1d06382423281ef03d2077c0f581ed0f664e44435882301e2388401a814700fe01e411d8029004e3b8c75385570f5e07ec44585550a0e0d8417380f701f209d44f48947038e07142698810828f3cec0218e4d003e2bfa078c0471e76010c2328b151dea191404880d50d060f9440940d586b6010a023c0471e8102d61858b80808f010c13481471e7602d423280470c42184c0f781e903da05d410087b30f4621d4435882901e203542a380690412106c03f823b04c2086403c802f1ece14c499b8f031d12222c0dc808f011625fa10cc1ef03da09a43d9887510d6082420d807f04761e8c4148005004e3d9c0d984890e6e4cdc7448735011d08261348f3b008611942ab82c11e3501a6014806881ab05d410080d50c423cec3d9886b0086119402386130a8e07fc2118e3d1c461ebc27f84f9045903560a380f102ea080431082691e761ecc43a8091008602d4023861307ae07bc0f481eb079207b406a854703fe108c70c8e3d032614c40d9808f0aa2122470a8b2b010a031401c831a81e33cec02181750402119410480f1160d082679d804302ea08049c888230f6621ac23280470c42184c1eb83d107b60f2410480270052391472887af09fe341410c42098402010c79d80b508ca0f5c0f781eb07a20f6c1e481ed00d239442ab87af083613fc03f80790476044c01781fb1c8a390407c808e8403010c79d80b50022009400f80191c9e01a4708417580863cec05a8175004a007c68180d51c9d05d60218f3b08ca1ecc43587fb160e3cec021846503d607b44ce8ba309fe05d47ce850308023af20bac3cb0121051e79d804308ca189430d8eef090e39340a3801f13e23bd20a3c1751dde02441f28f3b0c4218941ed83c90d0618dc0a3800500120214741822b048e3bec1578e2108761ef20a3cf3b0122393400f868302ea3bbc2318575041216540a341ff9e7622c402141759e76393400f8489081e3bba0b4c64517e5024634f804380863cea047c2690f56202c04840438086023600f840a8087010c04783db07a23964134816903720234143828d02ea1a2437881ff08b615d414a81931d6507fe1ed83d1050e0a3431f838704d2026c34483e5008e188430983d703de)) (q (ReplayFast.packedGroup 6 0x10ea3e3c7751455011e0a88046874f03141d380c68f630904125918e8e1b29fc0918a228bab45a42ea916e8d9b134c42d455787ee155a334caaf15561cfc53945ef96522db439f8b728bab149c8b54047800a011a2e8c1e703c6259a2d2c3e30ada16942d390388b4b0144029890c8b471e143a783d50e1d163e1c880d68adb145c2d18427084649da15cc2b9009a329228bd00d24da091492344b39fd616947f044b19f6e3f0c7de824308423ee41ac8fbe87f3174c2ea8c86868715cc1a1874e85ef1fc41c7838b18750986923924f0842492211cc237138e270211bc051009a2a320f5c9df12fa254c4d78393023a035a0bcc241048640b20bbc2410486411a085c377021505b601e8317021905962f4811282b71fec3d88658827f18f45e6407380e63272094c2430dcd049e2b5871919ee0b7a089c6811869043e22d826102b5043633482de820f4f0467b8cda81832fd411c81c90cb502e617b8352815313d40be8114814b021410c407581ee13e2039c2fb03d60b7a038c68704fe192400484110d3e117a035c7590ba1016e210872f0cb1015605280551e7e04a47a581e303ce016c01a86011ea601cc50c8071027e01d478f80b9082617bc05481a709f200a403580650b6a3c1c111824302ee257205cc05b014a04a47a5807300aa3cfc01a8071143210bc0d384f90bca16d406c40a980aa3cfc052805b02523d2c03980351e72217c758802314320f9c0f381e10912003c05c88111d1501d601a864d078201d411b407380aa3cfc01a805b014a07940f381e11d8e02a478f864d07820f8411b880300e601d44a485ef01821b32054c0551e7e02940948f4b015210bc2198103834613f2054c0551e7e029401a805b02523d2c20b84130c9212247b28f5f061602a474584f900aa3cfc2598f65014a07940f08103044615b42b58a0d17ae0592081c4ff1e7204a47a585171d62008c25840a59e72238c02a8f3f02523d2c29e80a51d8d02ce211801907f2113c28f857518ee0fc2052c51f0165015602a8e5680e314dc0a9813e80ab3ce400f81e303ce078402a8e8b00e2147c0528ee90f560004449880b0f9a12240b580950aea11942348f45010a1172059c1e503c223a2052c0710a3e01547458f39003e07940f380a509fe02cc4488e268167016c0f281e10f5612c498f8eb1024e3b1c0e780a782a2133a052c1291e963ce427d801f02523d2c0f181e70aea0292038c0551d163ce400f81291e96078c0f384f909fa15d40388ee9014b165c7a28469020d01c627f81291e960f9c0f281e303ce07842588eb1014a0434084807113d202b44a340a59e7207940f181e703c20b7c170805b068a389c0b6842315ee201a038c10d02124dbc4a380b313d101560818f39003e029c24480a500aa13fc0878f4502523d2c0f181e709ea01c422d41039e72043c7a281290f523d2a053c1e703c22042052cf39021e3d1400f81e303ce078434386831ebe3d6424a8473014d01c6232809515620fca02acf39021e3d1400f81291e9601542118e2700e2016c04d81291e9607940f181e11dd213ec50982df05c615d41a2836d26e22a1c2dd8eb11d8e05444f4405580aa3ce40878f45013604a47a581e503c6078405284fb1426160456881031421043e00f81e303ce07842348491014f02543ea80a6814b04a47a580718b2e13ea02ac1291e9601542b184f880ab01c420d8f39003e0fd40f281e703c2389c21e843b00aa13643e387c52766219405380a50eba12541498f59069e3d7a038c05b0836026c79c801f02523d2c27d82df05c6043c2ba834506da334477493710b7601c438681131d61043e79c81291e96079c27d84f90b2e16142c781791e8a043c06c8469092213944e544b18fce0002250c4b109412246211889100a923a63d19413024d1fbe12f87ee91cb0bfc16f48e3803e395a470c83f051902a60f381e105364d9c9da80a891af146459c817e91a7234c17f887291a700640128873111a004480b871305be404c28c817f030a045a459c2fb0cc522c62108c3687470c2c1d1488d8022010a445c3e70455212642488738046007c00c8fb4909321247f3801320d1212600d80151f7920f618d8251017d09be1e3831304dd20c64189037002a469a418c02300323fa2409c30f19bd204647187a280970214025480f89fa1f7e27c815b163e17842da89d101b11f762118b068fb71dbc284850a84930db412447d18bc2135c06c42478c76091c9f247bd87c62b9a0f5c3990422083c19981ea8ef71c4c970477188d22a7232ac29f0461144e28986548ebb11cc418451b85fe18f43ba851b0e55086e16e8bd080af015c10d475180562f6a3a1c743084230f23a1ca85246d1cde0188aa0887300c4013815108711cd637287b110611b9e37381fa887301f403b84e5087107762338bba831306240ee818c8e5f147c64983f08e43108c120888c8de300fc20a46ef88ce363a376c47304f6085a36fc4270496223235fc2430e11018e439852f07f6018c1f746998ff60fbc213903c8abb14f42ae417582ea13f2309ccf30225177621089b111d1015e05080568abb13f401f817484fb13f413e84fa824b04943d545498baa1a620cfc1e50b5a03d40cf41058e8e014432b810481af177405186bf01ad0a4614880a30722184a24dc4c70d7a0a449d0849a87b7) (ReplayFast.packedGroup 6 0x22c1f286310d021aac006820303fe19e426e847f0b6e1ddc1cf8112801b1dd4340863d0d561c8c3a581bd07ca18c4045813f001a030c0ab8679086e11fc15ec60b0b6e2d6a0abc08b27da04fa097c1230521030e34086ab0c6232bc1f18156801b1dd4340863d0d560f8c1f28375100a4fb415e80450d6e1dd4340863d0ca2002c003800d0c620dd4345828727da0f1c15a82c90cf201dc370834f09b21e14522817b0136030c4c0859f05ce04bc08d876b11e223e442686b50de624c4494892d056f0c8410a838b061906f61f2813f01160dd431e87750e460cf434081bd0d560adc23f83550eed0b9e4a0806d121d0b3e1d48048856f1dd4340863d0e4604fc19e808b06ea06f435586310c3a137421d42af8642041610a8104837b1a043ba82d5030202fc3b287610f0e1e242c481bd0c3a1c0c3a741bd8d761c3a045c63d0eea1a0422986ad09be022c1f281bd0eee11fa0dec1bd08a6022c1f283e7044e0eac2f886810c7a1dd43568723027e0cf41b680bf0dfe2f5a113c6810eea1d8408985b70bca060c2ce41bd8c7a1dd439184530d021ab426f808b07c60f9c113800b027e0abc0de82dd0eca1d842f183a50f161bfc17942af8d021dd40a0813b0ae624cc1d28cf7121a1bec3c542278aca07ac2bf811283d716dc2ef80d8837b04fc31e87750e460cf422986810d5a022c11381eb0379089e11384df07ca1e5a113c00b001a044c54883dd06da0e7c06680c5059a02fa0f5c3e707c615120dec08b07c60f9422986810c7a1dd435684df03d612e404583e700160f8c00383e508a61a0431e87750d5a137c232813f05ca1c8c17f822f06ae0b8c1a882af075e0bcc38282d9059e0b6c03b822708fe212421e85b7056e0b9c0de83090a12155c266893e8a1324ac4978215124d13361f1855709d624f2184c939126e13ac49d42e787c6001c0058077087a19fc1738309122d0b9e1f181790ad90ade1f18007001601dc21e88110cfe035415b8917122224642d281630e850ade1f1843d0612014c2b685a7203d07ae340863d0eea1ab4391813f067a07ac38281cd0bc61d841a882f283d718343a741cd82262a443c482e681171a0431e87750d5a1c8c04586610511022e09f87750c7a1c8c19e808b0e9d048609081cd17fe027468041cd813e02845dc4121939e07ac4d140a38f5a25444a480a31299035606a84cd024604844f4411f8b56143c284876a811718f43ba87230aca15bc2b9854b0c1a114c0e681130b6e1a043b0808b09d21ab4232813f05ca1a2c16e82ff045e0d541a885f90e2a0adc179813d056a0b6416782db00fe047c38983928a9345848b691670dbe3f7a08fc07f1092047c06a85d1112e0d9c38984479fde46a48da86df230d102644b8366839b114c340863d0eea1ab426f8723027e07342db85e301b21d2c34b863487273fec8e8920323ee006436f41cd88a61a0431e87750d5a137c19e8a91073e0db405f87050dfe2d6c30685a2811718f4340808b0c6906f68e591db23f247d43908ff681171a0431e87750d5a1c8c330808b0eca1a5c3b0408b92a604fc31e87750e461a0435686610116147c22984df12b616dc3ad871509f20b741aa8351039a0adc28f81b50c7a1dd4391813f067a1a2c0de874f06d3152c2b7811e856f16dc2f09418839b115c2b983af1432179406c41bd89f206d409e91e881af06f43fc86a5140627b439f80d6837b175ca0e88150a9207340518b1a823f047c0918121142a28444f481611441047e26681bd0bae047c3868a6d14e229f43c78249898a1b1a0decbc9178e2f4c0b0c5d3098a1e44363408b8d0218f43ba86ad0e4604fc19e808b037a34ba045c4530d0218f43ba86ad09be1c8c09f874b01160f3c1b6870f0ec21b2431a408b827e18f43ba87230d021ab44a9895b0c6a18f43ba87230aca15bc2b9874b0a96114c2db86810d5a137c09f833d0d161a5c3b08715011602fc36582490cb61c3c1ce86b702c237846f18cc91a1e366c5558b6d1b92355c605836b056e16cc1c94161912e05841b38b7916f62d344fd8b0316262d945958ad906d20adc1c9c4c5064610221b3c1e301ea2a3c55c8ab7153e1e3c3b586d511f5022e15a82d9059e0b6c2e888970726369c6668ab7192a27845bc832b00a6022c1b380f5142d0e4e3c8876b11ee23e447e889b0f76142c22389fb16062bcc58981e506d20cac430839316f5111e07a8a8f148e255451a808b09a6111a2e8cde10ba2378c6648c891a1e2aac5b6879106d20cac1c98cbf0649256e19e868102262a441cf836d017e1c1437f874f0c1a2d6a4a9c2ff027d225e2d685ab16f105862858897113e507447d876b182205846fa46978d0218f43ba86ad0eb61b2434b47db8b561f6a486c6810eea24342f1893385ba1d82486c2dd1521145e02985172072090c80d42f385e60be617c80be8ec7166467388ef06aa0d5c38f8c450ec60e9434287fe836b17942fc40a985fe0b840bf8519035a045405481b492031a242ca845a91d3021401d820891c700a402148bb8846123c67148918022009402191c090230f9c8ed871323c1201e1819360900722ec59992468fe300ec62547e790d64de443288290fab08742e0cd5d0e1112762108ae28313165c043845d094e127427d84fd031215842e080d8887732bc3a742bd8902186c15e84dd0ade))) (q (q (ReplayFast.packedGroup 6 0x1aac045868b01ae055c26184e1023e0b3c09e812f18fe2e746368c89192a176c0b0412f825e174c2eb8b98825f04bc1ee8c85193231d461c867707ee126a097cc51173630c463e812f191504f60f081e712e5047e0ab84c3023e013430d863d01ae1dd409f86810e460cf410d86510d56022c345876101a605f417b821707f212cc09e8791044e1cfc5748c4d07523142113c4b9191d085e63f8c9718da322464a8c91076617640b0c5550379055e026861b0c7a1dd434086ab020a11fa09ecc9f0e7e316a08fc04d0c3618f43ba86810d5604140ab8b5a820b1a0415e40d78eea1a0431e86ab026613e411340d387360122061c04d0c7a19e4322861b12861dd4391874b0d021aac232813f01160cf4172868b08f211ec3d488b901b211d42c88113039a118c09982cf05060b4c0028009010a184c09d821b0cfe030c06990db21da43dc879850307bd034e05187bf0aa617541a480d301ea0a6c61840c3a1de14b43df408196d2375c3b9824d0649013e4b18b5116922d345aa81051695013606b813f0c7a1dd4391833d0116013c167874f0a96183465b8b3d06861a04355800d06ea1a2c27c82ff045e18d41bd8081073e1d6c16e835501b61e2c2fc88050d6e192c324807f01a610dc061804d13e6258c5a88b49169a2d545a581e5020b13542e983dc818704f40618053020a0354301410580a603d408f8657020a377c80b8a492025047e7e181932011041632b82431bca303c0b18ffe8187032408e80a300a23f3c7ed82431f9902063ba86810c7a1aac045813f05fe0dec0068635045e1c8c59e84f901ae0cf402782cf0e9e152c30e8615196e0d0c232837504e60b94345876508fe166c14393ed100a0f1c15a807f0cf6212435b864b0c92030c0698437010215b408281930962014c028811c820b2fe4082811d13ee27ec4fc84d30ba60f74500410580a607f42588ae51045020602689f312c62d445a48b4d16aa2d2c5858b3503ca0cac3ca84d50ba616ac1c28080809b03cc3c88325009a08dc4a740f3952e03d46d0404d91ee23e43fe86b501e62a4c6ce804d0ee5034e1a48105130a31d46368c7118d216cc0694105820a09242698791064a1b1c47c86b501e632442e98c80820b26344c481611321030e03f810501860b1c4c28743023d030e21b834f01ea047406187430a06085c905434f8472400c7fe874307d5041603f8349020a0d3c3b6820306be2cea1a7ca01069e2d52082c8f111f24ebc35a810501e61d1c4b1410593fe04141a7c7430a2d0d265778aed12ba2bc45798af90ba613140f381bc858f09240d2836b064a23c447c93af0d6a0b1c07980f514710b1e6308c31070a0d22124cc8d192a321464c85ad01a5047e4ae894b1316264407a811e846f03d44ec89cf13ba27042e98248836b25b407a89da82430c9407a8de6820b35dc67a810516a1030e061823700a22a5c5478a93151616ac069c5d301a504764aa894712a2253c0b08958818704745598abd13fe2ab45518a930f2216ac19285d3076e030a08ec4d50dea233c46c93af10a610ac5408a4f13e604161c2835d0691035e027863d0eea04fc3918b3d067a1a04355800d01ae1d9422884f90c6a0d3c36b8bd106ad035e027863d0eea1c8c09f833d0e9e1834006839f0f161b5c0b3404f8c7a1dd4391813f067a1d3c30e86150d021aac0898beb027e18f43ba8723067a022c34086ab167a1d3c3b08113196e111c0be8575068a152c1a1846505ca1a2c09084cd078e0ad414182c905a20b4c03f84f905ba0bfc0da813d0192212408e8549020a0b1c02780d706ce03d4051871321ed0d9e11c87131fed035e06b8c510e7e323a06bc3f901ea12e439f8a28809f17bc1b4836705ee2bbc4ae8ae9158a27ac02780d686d32c9439f8b5686cf195c56e8b69170a07842ed84c507b90b1e8df937120f50416163840913f62bcc589896916562ddc5a6832b02090b1e03f8c890472366c6ef86571ff104762a5836901aa19fc08e889706ce0b1a08ec11d0cd10b1e38991812362092c7f44121827e18f43ba8723067a022c34086ab167a1d840898cb7088e05f41a1846506ea048416382e5078e0a0c16882d300fe0b740da813d0725111e3ba868111cd05f60be847482431dd434087610226046c313863d0e4604fc65b8b3d06861aac232808b099a0a0c16482d105a60b7403f80d506aa032417282ff1092048422344cd8eea1a043b0813f01160dd431e8723067a0b1e1a880be824304848308193220d0abe16382ae896713346448c511736048c25944cd89721dfc4818909076e20641018c9518b62e9433b8c8502460efa25ccc97193e321c64d8afb0a9a1e4426386c68967323c5cd8c310b1e31f208ecc0b023a355a221c6d10326414a04ecad512ca02745874121814603d4090443b9f9e408c24a901c886f12cc3d885a887bb15340de43a98aaa1b1a101c5ab0ed506f63c885ab0405003609f808b06ea18f43ba8723067a1a041f283e7037a00341a783a905aa1aac3a783ab8c2a187423f43a9867a02fc1cf81130e9e185461f434f8d021d943b085e308861672184c2d50e1d0b9e2db859d02af183c23f400d8eea04fc31e8723067a022c1ba800d05aa02fc1a881568407216c1db876a82af00343ba86fb0d022f4417140c383ce153c366400d8eea04fc31e8723067a) (ReplayFast.packedGroup 6 0x1944345806f022607ac2ef84c308f214fc2a38ce702360d4405f82b5011e04c4503809b013a038406b88f1109a03cc0748a7901ea3562074c32101d2085418640f39a2203d452d40e987160e3c69040e196d22e145c38b5112da2dc458b89ff0b5617642aa81e700a21b7415c40d782420c9455e409d8f2a058406a81e311b223441db832502ae066c079819f01ea16b436a8ac2811f03bc064809d03c6023c07a85ad01d2055c221818101461e5409e8457119e236446d8045109a017c0a780d70642078c186821510c226a40ce80e0829f35146b785550da903a60f1879106d60c9447888f911fa507435a80d501d221841908d6b1aa233942ec936d0f0103a606b8d6b072a2f3a06bc38b071a0e3c5df408f83360c9447888f9102a1ad406a808e813b027406b8b5512de2e1458c82af166101be2f48b4e80db003402681490d0201bc03681130bd22d6a036c06f0c7a1dd4391813f067a022c1ba86810d5601343a5800d020a047c06980a10c6a191c0a4821b0cca1ef409780c30ca21a2c0f585df0eb605f4261853f0a8e13a4673811b01d2053c0ab819b0b5a01b4098819f0a16228444e88690d6a03544f18d1f05722af20cfc5590aaa2a5a036c0c900d9066e6d08de71ab627741578d1280db078c2d68181058a04f446c889f0a16155467c806d1391060660e8da913c6347c6ff8391013e15543c781ca829f046c34585b3064a23c447b88f9102a213444d86b5029e0354047850b0bea15544e28cf515062fc2047cdcb181e356404789da829f046c3458131073a02fc15a86f9029e344415b8d58829f142c2ac8555152503a608d80e902620e7450380bf01360ad40b08b69170a2e1c5a8896d16e227fc2ec855500a216ac0a741618df2233c46c88d1283a017c1db8181040605840ab418192ce08e406f416197162cc41c785d90d721e02074c0c9013a035c0ab896f170a01b458c40d78ed6080c2f98b7116c62c441488ad6813b23c447c88150d6a027406ac2c50df102765b48b2f15ba25b4047c09f077d01be31e87750e4604fc19e808b06ea1a04355804d0e960034082811f01a602840a4821b0ca21a2c03780d50986183c23c8b5b0eb605f404e808f0bde080c47c86b51756060415a86f9170e2cbc39f8b76811f1dd4340863d0d561c8c026874b001a041408f813f067a022c1ba80d30142052406a84790c1e2d6c037868b011d02763ba86810c7a1aac391804d0e960034082811f027e0cf404583750142052406b8b5b0c6a191c10d87bd025e030c232868b25360274047c1a502be023a04ec0c9013a451c97e93030536124c587409d819203a4989915f09220272074c0e9229e123c237896516d22c9c1578b0e81d30a6c24a8b0e81ab1dd4340863d0d560354006804d020a1c8c3a580d90b22164c0d182e681ab1dd4340863d0d561c8c026874b001a041409f833d0116036407481cd056a0a0c23f81130ef21dd4340863d0d561c8c026874b001a041408f813f067a022c1ba80d3014203240378791068a18d432381490436199409780c30d1622e413a8475000a002417f807b0282212422b812311fa058406a81e306d606948bc9189047e09044308fed1f960c1c0df8299072e1eaa0b0d1630aa24582091c1a904060c945b740e9829204cc2f28112814313841698bb501d2036405f847f03a600bc5fe406f827e18f43ba8723067a022c0698681009a003431a814904361994355874b020a047c09780c30d16055c05080d90b9201ba050c68b0eea1a0431e86ab0e4601343a5800d020a047c09f808b025e030c31a8665067a191c0a4821b01a6055c3de86510986183c23c8b5b01ae1d6c06480a11bde347c6b48c1d1bfe048c39f858e81430b140bd86f911b2214c0b0806d8d7a02840cd806d224e0c0c120911882af36646aa8d0b13ae0abc6eb406f809a18f43ba8723001a1a0431a86650d561d2c082811f025e030c32881571b52278c6f78de71a3e15542628051058602841de806f01bd055e3ba813f0d0218f4391804d001a18d43238149043619943de86ab0e96041408f812f01861944345815702f5066e35e80a121d505ee4e489e1136a26a41fb82150d7a4a9a0abc2c5027a236442988cf273e131c0ab81619a26346467c854d00a20ef20abc4c70d7a028424c844508fd04f626386f8825f1a0431e86670c6904160a48104823f135c3e8817b0225030e31e87750e4601343a586510d021aac006813f01160dd419e868b018618d43de81490cca086c082812f0ec2044c069817d03d6177c26184e10a8e046c08f8131073a02fc15a813d02ae323464f8c7518b62be451e878f0aaa0c8c64285d9033d055e101832515e104f647b88f90ffa1ad437c8c711472263c1dd8c56825f19443458133059e17a42bf80d90a8e339c26184e1023611d408fc11f0be604bc46883b70ed632142ed8ba4825f04bc2ed89890f6a3202097cba111522e3208fc11f15de31a44c48c8118fa32142d985550335047e097811f193230e41488ba4825f2e6c61882911915047e09e8203037a23c42aa8815172a30b4541898481870134006863d0eea1c8c34080c30cca18d2061c63d0eea1c8c026874b0d021aac09f861b0436041408f8479018603642c8811308c604cc00482ff02820eba08fc775027e1a0431e8723067a013430d821b0ca2)) (q (ReplayFast.packedGroup 6 0x2404100c1d32561046608c90a8830b036424385df08b5026600f809907dd046695892d324ba487c560919a80e30bfc038410f821e0074009900c821f423400b8fbc813b09043844081a0a60274885407186a608242548649023233ac0408009007e08645ba85910a8601c2040c64904120464254827f082a22e466a868701c224040878081030a0b7a070c649082a137410080e10b7a17a40898486841300140018208823312a445c8687023230a42dd85c508b5094e21880d884a3094412980be83db0c5c0f642f188ce1a6a16dc2fd19b64f04170874d0fd1078e0f185b314cd0b3e168834085534bbc38992f484931c4c86441dd96fa2dac54340618c5200cc030823504b20924189821705e60d4a030c0590d1601840ee90a3004a422a0eec0330492077431482a9120e0c4c10142a983ba00cc12482e1068a0c1414c88ef216241cc8299081150e2df42ba851f0a5613f485441dd80660924189862b05ba0bcc38e82a117a1031683a81dd20ed02be2f380c480c300cc124830f053218a40578d2304aa00a403082cf05f60bd41548570859f20d4157c9b705c104fe020813e831b2194435882926f205ce12185c11a81045617280270231044626b847e815b147c649894480fb0544018804700fa0b5c056826b078a0ce40b9811080b301644d240af8c5a00a44f240619a4609540574059855e063431e82cf214201841728a3b084e23ac12580251aba20ec202882f104e1d043e4852f076a01641c1906d028613fc08a872706fe23bc2e342cf8c7a0b3c14c907c859f28ec157818d11d6092c31e82cf09fe1f2c836851905ed0b3e157818d00c20b9431e82cf160a0b3627d863905c21d6414142af8c7a0bdc31e82cd21820abc850803311d60094314816d20fa436429882da855f23ac51d82f1160a016e1218025055e1f9c43a805a85e328ec47582430842009415787e710ea0fc42768658859b23ac012863d05e2428416682f7859e4332166ca3b11d6090c1fa863d059a4364412933685e30fd431e82cf160a0b3401a863d02ea147c16dc76305b64212173c24306161b9a16dc63d0c5209249fb830516fa417c483817d85e6080a030c8eb004a28ec31e842700c241b40be90cd0c7a0b3e38990d882fb23ac0be881f0f8a092c02c81430151018651d817d103e1f14993824b00c22bd427f8503160a13e428f8a890c7a0b3683e855d2181063631e8fc4815f0024002807d00ee02bc1668496821700141aa88ef1596166c085818c858f096408f413789f60b8c170818d026e2022162c1b907450b0e0438218857b147c2ba8a54857314c434742b78a2610e20f0c1e103c605aa15ac02503f700043d1935f10520a940fd42afa7164de43ea42a59aba087214cc03d062e0922148c31f035d030601c80c085070b7c39383370c3d09d60d6817f0152177c2b3854684df0094127c7a70f66220c126c86b19650926314810c8473020c06642378c7a1cac359822789fe173a0edc3c703b5085e12e8d16839301045fa832703920b7a10ac4950365080e1a982df061e02fa0f7c0b9017e0bc418882de83d71c4c88d41e78e2649520f2c4ad01b1076e16b89808037006c3d541d38e264ae20e6c7132465072e38992f2838f007482a41bd8e264bc20dacc79225106a62c080d8834b13fc006419f8c920f8c0b3419d8e4a1cac2b58cf68337005c12086e683071bf4355413f8b6a274409f418188d22c520bec24b002e07ea0bdc31900190206307808080e312a40384161866620f20abc0190fb9051e2558146829f0f14137413f80820f4209ec01f116904ce1cd824e825f192c2d7412380721c5a090c6411465026e077809a823f00e432a411d804a1882084c0310741041618181ee81eb00e453140f386660ee2074c4b50fe103862b4869e81bf191c3ce40d58c960a92061c0190fb1028e16f8109027102861ed8b8e813f09ec51f409d84f644ca04dc021004626ea047c27b25bd022e2b184e501b1020630e8151085e1502036c00d090d017e16d84e680a712446714051a29a44f4234905e809f0b2c155404d97822142006c775027e18f4391833d01160dd4006804d05aa02fc1a886810c7a1dd43b08787009e198431a404f8e1e18743a7404d801a04fc3ba8681009a052410d82e30eea04fc340863d0e460cf4026800d0c6a191c0a4821b0cca1ef4355874b020a047c045812f018619441ba868b01a6028403680ef06f6023c0708133073e1d6c5f380bf0b920ad40e383af00fe013c02980a300be1ad402880d512ad017e47c88a702462aec0cd8a0114422adc2d084eb02c615f2028c7bb0d6a037c06a80511525014e02780c903ca014c074805f02ae048c47c86b501aa02046e5405f8876017c06a809b042a027202fc8d911a2017c1db80df0572048c04f8bbc81d306d406a88d1076e048c0bd8156809f181c30285ff01d2047411b8053009e259a074c4d309aa13246ca40e1811e04fc31e87750e461a04355804d0e960034082814904360384089404f8c0e03d402784d1098a0202029c23900a603d402740e186ae0384307859108fd038606c84791755035e2f2839d0306076a04ec0f3162d026e53c8d5901ea2cba047c13f0c7a1dd4391833d011601b407786810d560dec1ba804d0e960034082811f01a6028431a8149043619943de812f0186) (q (ReplayFast.packedGroup 6 0x486490e80c50c8a190c9028025069e0e6e1b186430c5e00343ba84ff0a220c1c307870301420e4631985750db50d3e1c8921885f7119c17d432980720a7c55a427f808203a45a0827f132d0b4613d87a4818b2a6c06242758652219c4418cd684b7123c0f6c89316d64e52062c0c5243d05162c18b82818b0aec0f680c481e714c40ad40c5a43a03cc12d9205243209ac1ea816d243a486c13a8cb92442051401c80c4828b1084012814506ba43ea0a2c0532205031690e829f120e08d43a1843d05a2120422a8cb11486119c23480c5069e05148ba425ba40a096c90c412f894204ba17bc2ff0a320b3212dc02500821d2491140e58a7214d406c804106920a7c072847083db096c90f922707020f9c22c8639111603cc90e839b245e48c491481ed237a14c417b846b21050e6e31c888b244a48741c083e708b203cc0f6921b244646ec233839284b7487c079817d8d1a18e49fb813f03d20d8c29c869d01b2136c4a1825b02f90e5e06c842d05cd0e4e29882f6871f10841c2c3fb0f8621c427f8883154a13ea1bac01d2721066e182819a86d313b4476407d801a1f9c4474047808e029c42f85eb00f90b7627d84f904cf15d428f9348839b11a456d418d88ce0242079d219244e1c4c91380f304ce481490e81cd24260b741b4838d004a488490f838505ca0b340c6838e86d300941828b89247d0b761c6802507c618d41c282e506e907363ba8d2f0c7a06741f382dd02f503ce1338369039a4874389921101e6490c23380250f660bea1b4d21904ce0da490e920501e60e4a1cac27b26f50e4e90f863911160e46911921b244a119c66b82f710fe147c431838f09f103ce31b8681070200343ba817b073231ec1a680bf0e0a1f1c35580f3122a19e21b4d21d240a0f8c144922304de487a173c03b06d2105a133d22705ce484c389826686671a0400682f30e321c143e393ed0799099e90c921d04ce4814199838da446488490d846704861f9c19443339a5e00341f384ff246a48e46a785f685770f9c6974267a4324874199826707ce487a133c267243e488c1c682e310da0aec43184fb071f13fc25f438d8c32486c90f922505c64c8415d8b5284cf0e04144923505be0b8c1a882e5001a0bcc27f87190e0a17341e68267200d0cce90592090702483423383e705c6186415d920f09fa147c17b42e795360ccc1739211242e48cc9208243004a0e2e16f82e526650b9e199838b245a481c90a922b05be0d9c17291bd05ce0074841438b8666481490980251a9e0e16910921f05ce0d9c8dd433395360f8c30c8289070a489490c83d90c02179c1f18619243a487c911922724260ccc29a846706c6088c15690fb090a0a6c6704385a44e0ccc800920524260b7c0cdc2e503350cce90f921303be0c2c8dd42d7902607fc66741ed807a07b2135d3f702f902c6014826507b214841b780b10f35011e023873705ae0ccc135438382a20c6a1bfc64105fa4f041708759033904ce12b881305fa0afc66782e1026630ca039c02b00e504ae29882c10cea04aa118c4231289034e12a80330abe034c1184187830e034c2ad437b89fe1fca054c0a905fe009c5344375833a1d5c170436b870623fc5304369869210521b3c53d007e1f7c0d3414f85fa19049e0819d029e0c5c0b0837305c10d8e2c18a0886bf00d406c84a1085e312a1aec4210ddd0d4e2308a99168501e61b18078844308841a9930d09224c021a9c49509264be21a7cfc5207611a482043498a6a088a1a1d0f123ca12448f3413b83ae04ea0b3c64b02cd0d0621780d8867b49748e181a724b10796343845b093e07920c4c085097644aa076c0870b2e36ac22e93250311019e16b84e100ce03b219bc03b08250cae01a8412864f10b404280e101b20ba422e418989560622045c08500760e9c0458414864b04ac3f7880086474c2c940827b21890c861d380ed19ba0f1c62c431f8c8a0e020aac6cf02aa056218cc5df0bce116a186c9bf0b6e012a183c0d9034614ec27e40a982a202a217dc88710d61134277932a85ef335c9a19320849b221c126413f8c9a13e409f84fc84a7191458f8253082d09a6043859704d109fe338871084130b8c1b682de8397009458e41a984f642a2092c01911fe21ea070c58b0351026623d847901b101c625488e9117201c404c8009007e08645ba8575039603848fa90b5234e48ac14a913881c3072c07080990012086401f8125033e4802092c1cb095202640048b750aea086401a8071117223a40928fd9200e3fa414a8fc0824b026401a807110e6072c07084a90012086445c88e90082067c91d9153262e46cc95481b90616051409241cb89520264004868708be119401a807104fe08240cf80e1039509fe03880e10e26067c8db426d861609b2104c873108104661858b7c81c312a404c800916ea161c343845f0d1600fc10c8591090e192430e84dd0a86104204cc0710952192420a819f0412038413f809912e2466a04cc3e50d0e4e8c20d88b90232140c92e90a9243e11cc13d81930131046634383e5274622e408c871324ca489c56090b084ff03840cf877b25a5038613f84a90796038448042098952192420a83e5033e1a1c9d1827f0ac601c445c8209085e06142c3845b08ca4ad492b90a3232a48644b5827b195108262548649082a0f9430c819f0bfa) (ReplayFast.packedGroup 6 0x13c04e80a5215102760278c6a812706948cf404f80ae021402783e5014a024c05581892562007404e902a81574ac404280aa813b1a24120842300c6208c41782a5013902ae00e87ab0fd61e9c3e7919b028602ac9694143803a11cc0d48f0e815722bc0d28c128127015c1c4801d0f661c4c43580ab2572064c00e87ab0fd61e9c3e782b50a0608ec4a2936301fa106c0f981430126033c03f40ab810a0f940c491a280af02ac02b83a907164aca055c057225202ac02b804f07520f94958859509fa147c44984950c324ada1c4c147070f005c1209391105e0e0e10e830505be05e617286a88157074c02bc0ab00ae05e415a40578156013c1c1802506ea1ecc9c887a310ea20bc3e2912f2056009412088370846015a1c1c0ab07ca009415a82410d120e0c30c88e5060a3f445ea90308707009415a8241061a3f94281871317463f242399048836b14c408c40ab815606d4012804f06ea009496b92d1048610843d987a3117e0e22186c30d08b102ae0da8025009e02ac89783758b2a13ec27f84fd0a3e224c5d1848908ca240219ac027066902ae34483e50156116219bc4ff124502ae012804f0f6621d40da8643061a0dd419b80aa86eb4b5496f90af06df16546028922866f12541d08bd481571e8c3eb87b310ea4b8c46f849517aa0a6c05583fe861b18a4012800d0eea13fc5d1846508a618cc13986610f424cba13ecbd525b506d60da82b5048608de38992dc836b06d41f28619040b1c4c97141b5809e0d6c01287a30fae1ecc43a88df092a2f5414d83ff0f2602ae05583050a3e06dc50c91f08147009c1b7408f8c8a09f2036d2b90232478a027c3a9040a013c1988071014601b4040d025256e0dd4894406d840a013c19880a300e21a241f28d2f18ca01b40bc808f0101028e0518205009e08dc19880710d120f949c8882f1ada090c10981b5010234bc0474237866201c41f29391105e09f489890ab25b634ec11d92b30f4e1f3c01a8d2f25b2248c239827b1236140c04b841b10b2467203dc02700f5051e3899032809f013c0a381fb803a005c7dd4147840a1914027817903f501b6816913106ea4b6a027c20500e2084c344815f046e02144df830d0096164402780d90866051c03642ad804a007485b408f84862b849c890af011e34fa11bc2050c8a01c40518213055a06d49598d6d105e4e4400e8960810300949c887b32666208c43582e503f209cc0408775046d0ab605182050c8a01c4274821302be0ab41c38005066a0cdc1c685032156248c96c433581720bfc9e388e519aa0d4419a8382870f19140388c21066e0e1c01283af215e2b8482943af8a06248c3bd43878a06191438990d512464c6219bc025109e468457090e0855b19143148071001a1dd4093872505fe0ab4305858717610ab63ba800d006a1914038851d0f1a187430684331762104c2288453061218ca13ec3e5184908160b180a283cb0e2c95f41638e264b12051c0a302c607943248645040a021496892d5225e04c457042058c921a24098827d040a26fc15692d4840b4b5415683370d12313c025859108ca090c854820525a6026428d802c866f1a240258591061a1194109815f009e121c95882c5834a2e8a156cae1225d09f632292d08263009400e90b4809f00d4255842f09c20cdc29283a7018e04c40e8804f00fd081600e827b0c4507960b192bc831300bc69a41778b2a05dc344846315321034253822c82ef14d442a41638b2a028c344827d09fa13ec00280090ac2058c0c486490c8a069c20684070a72116c050828509c2146438f807905be05dc42482048313028c0b1859509fa13ec2b084ff06c64b0c0f2846507522e8c95641638b2a13ec344827d07b602940af8a1304261adc15682c503121ffc3b38cf102260a2c0b142c58d12165405286b709fa13ec2b0851f04fa00240028645034e1034203853908b6028404c871f050a146416f84e1060a01e44248179173e0b14040437584822a9c5f140a387ca1a2422c80a3070e4af4198912f05364b446b6882f06ea42a21c3c6b707460e1a162c29b15c20b121d4c025003a428a162d1eb058a4b721d1c7a90a7216541e5868907ca1c6c0504387814a44ac95f90a5003a2b820b1c67315fa328c0b18ba681471a241f28459014601c496a833100e20d9c3d4851f226a4b8c85791ef003a0462051c3a3257a0e1c05282190796002496290a502be284c12183a9103e208c4148a95266e08748cb91e5060a028a1d4c24310362baa1d1d2bf00e24b6a1c5c24307150e7e54d807d243d0e36121802507170e2c1828b88869f1464006407da43248141cf834f018a01f490e41c586c61dd400684ff024e144439282e509ee09cc22987c709be040e0d180d902ca040a03ed22100fa484c32593f7244a1ffc2478275038a119c911407d88420fd4121807d07190e8639e83fe873f486c062864d2426486490e80c5069e4814324922104860e7c912824324461894840439f8c5e18a43ba800d09fe049c39282e504360f7c171846506a2114c31982d505e50716089857503890e76247839e84cf06b4133817e869f0d3c9138713243d0e4e3ba821a869f03143228643243a0d3c1c992190c864894322921b004a123c1ce839f827a13fc16e439da0e222948434393a40e4844904920f20fe46e42348392869f))))) (q (q (q (ReplayFast.packedGroup 6 0xd405140d1a6ce4ee43cc40cfa3d64b7408c830b0a3e09f40ba8d2c816f069c29e8151016e16340eb40a3814634b205bc53d0211028e36c81750a720d7a04fc1e500db000c02787b3013e01340ef831f0c02147c051824d00d9028e970811923d901363d980a3009a4b02051c24d255901363d988cd07ce18dc026829b09261b145ea873b2589027e95d81df0c02147c8f38119259d014e9a1844c8007014c0988002813b0074012896080f700d4044800e80a7000c00b8021003a057c10987131f920cd4837400380f644bc03d800307164b42001c003009e01ec96387b30f46221c46692d700a64b4c0c692b080a718dc029841b16b2147c414849102be06d404e86430df6052430d8bd9001608ec149821d029647a418288d50281027696a829b016e2f5203dc35b009e01ec00140978d02027203dc7b3110e01442488bde80bb28ec69640518e264b3a026c22b2585000e0278003009a014497290b525d244e4976846b01e240dc13d93910002208c3e6881b265a025c11d8243234e033c05192ea80a32584957870b2569013600192b100061a44001804f0f66221c95692af00ba067c1544003809a013c028807b01a2027c82d8e69218639b4866939108ce1eac3d9882317462c1c98f888709fe106c2aa844d089615e42bb84890916124c45590cf03ea1924625814d0de2104400182e520f2147c5648116813f013c04f905920be119c2fd409f87c61ecc44390a714ae017402c93cb21ad01ee028804d009e01ec07780fb013d03f61b287da813f057c9c8882301124b4c610809f205503ee23485fa81df11a4077808d2722208c96882430d7e357447a40ef8af6069499f40d1811a239417f863d0eea067203dc051009a013c068914900f64c1c34083e3061a067c9828ae1261101ee00087cd2722208c13d809f08e6246c40d8097207e106c11d80cf006a01ea046c3e30119034602780010f9a4e444118051009a0f8c1c680d122961914144914d04f6027c4918977265e3f5c27f819102290346027838d00a201341f1815f01de2e8c491846501a203ec98540d187c6034207dc8e50c320c145ea931081df0e3400087cd2722208c07784ff0a0203ec13d809f08e6246c4bb881b265e025c0cc823f09a60bac21481f5109503ee00683e3146e4c2c9e382ff18463192068c17b1a5e1dd4229834d081618ca028c0512152013402880d10f66221c656846917462c1c2aa87b3110e000443187cd272223142ba857901f6237413d82f112ee1fd4262932f06ca078a07dc0bd25a50346027800110c61f3486191af032625dc98380d1017b0034113810a80a3013407d804f0f66221c1f1838d017a295c07e844d195a0144046905c81fb0e343d9888714ae28ec696805d0786434c86b86810f7902f602680fb009e02f482c80fd20d502f6027804d0002218c0b587af1246034405e416b8a06466207dc57b009e429c000886309de1ebc4918575017b1194027810b0801013605e804f0f66221c07d804d217e32b497b414d8d521afc214404d8f56202c0f087b3110e4da4000886302be053485e8e6320ae295c860817b001a0d1427f8a8702e205bc3d7894509e607042d88713009905363d98887195a4aea07dc04f0f66221c07780fb217e450c97b84690af215dc5d18b070aaa13fc7be8f81001a142c97f88991796237207dc57b25750136265854f009902f602780010f9a218c05e80fb029a42fc97b932d08d20b1497f414d8aea15ec28190bd0f5e2b0423292fb02172a44340863d08a61dd41a6840e81f746ac2bd91ac81a3042c068905300021f942ba815f272e0d1417082e5265e4d8c13d850302f6454a068c57501fa42a43d5880b00021f942ba829503264e5c0b58345037e0b8417286a9265e4ccc9b180fb04ee08fc28280d1029903f63d988870f564da400088630fca140c3d7894509e6132c20d854f0a3e0ad411f8243048210a443e847701fa429c6158799272a01642448d2d06563f1a07ec295029a03f2085d0670f66221c2ba8cad233102f63d5880b0002218c8cb92bd017a1c4c8a3815f052a2f0c85e8345148205ec86040bd8f66221c3d593690002218c3f285030f5e251427987130996153c15a823f04860904214887710fa228c23b8533029a174c07e844f2179023e8be802324cd013e05e80a5011e02f40278c550431023e02780bd011e042c92b859509fa13ec845925f0a3e13fc07c410b809e248405e8595009e042c27e910b067a050e28f811924c9023e027808f24b202f4027892106ea495a05ec143009e042c0f980bd2415050e027810b03e604d4905404f828602f40a180a5009e042c90f4143826a050a078c27b01e2027a0a1c143009e48620a1c1350286013c085921f004a0dd20a1c025009e042c90f85950286486c87d86b7053613f41d185350a721914206922112020a3c04c8454831f02f409a4143a43601c4912410b831e050c05ec59b117202141f2810b06aa02f40d0419b91de066c1ab418f828604d6043859b11721a2409a414382862a6a09ac13506aa063c2f68766831f0d5c1aa8a59031d04d6043859b07ca042c1ab8355001e04d40c743a1926a26ea07ec1930a0603f21c4d10d003e413a031c42300c50a9638991d083e7013c92e8143809e02ae3899264813b0bcc37f87c680af00943fb404f80ae) (ReplayFast.packedGroup 6 0x114963813d00021f343d9886b110e01547a792d308ce12fc583844b089a107c20e848d0aee216c44c850b265a42a209ec63702f61dd40678351069a1c1417980bf18f60b7a067c681001a1dd427f89250d5501160018045019e03f6322836303d20b9a067c045019e00dc9588003006e0234322803b016b1ecc4f392d2808b03f4067813d255a02a40229027232e4b04535824c808b011481391e5258a090455380b4827b00dc95e40fd806e000c07e813d086a4ac409dc645027501be3af806f0ec904f607e92ac8253046412790ac81fb033c00181290c8a10d407e813b86c60b9a07ec3d90912000c017804f073e00dc32290a9011a11a43b892d315b6279c0d48823118a04f43e9937b05e2155499680fc8253033c01b92bd214a04663d9888708d232b46558ba2819f033c01b804f20524b1c95d808d0482077c96591e7259e0c2c5cf827b214d033e01b804f00064abc96392bb011a0f6496584a3214e0cdc0ea405d8af604642fd83e906d100de1d4804f073e00dc02e812903a615ec067816302321ecc38984ff05f6003497040cf8426033a094c213070e0cd481440cf91ca4f1c31c823306a21d5c63d831a80bb033c027839f03a615ec02e87b30232024e17d8503012501762bd89710a062cdc99f8469214a02348564037809e0e7c001812900a2074c2bd803702761ecc08c8387056a0bec27f823b00ba009c0a8843f00ee038c0f7413ba78e0bfc31c816307c6023463287570e561c4c27f8b3725c104a64b880cf009e0e7c38990b10af61c4c274870b272e0d140bd92e082331ecc9ca889510d613cc1fb8944822f096c89a411588d24dec5d1827b09fe140c6738109834a4b4a02ec00d205d000e0278003073e01741aa8021003a4f1c833405d80ba013c001839f06ae0c1447782e50ec604a4968804f00060e7c47782e506ae0c14094823681f71a0422987c708ca1ba433e40f787ce186206ec681001a1dd448a86aa81232a44037811280bb03740278003073e01743b1836080bb013c001839f06ae0c1447782e50ec60d54328805d036203dc07d86b702124b4c7a792b108ce1bbc3738091083a08fc11e888110fe20a49af88631182087c9bd932b052e09e43c1882d076e1a542d5876e82134f1c3bd8713234630ac95c40fb86ae0c1447782e501f503de0278003073e0d541ab88ef021203dc0a441098006013c1cf835706aa03be340877517a101760278003073e0d5c477876306aa03bc084805d0d0a08cc95e405d8006013c1cf88ef06ae0d5407781090d0a013c001839f06aa01749e38233232e30ac956405d8ca201749604109809e0e7c1ab830511de0b943b180fb81f64b5408492d281f70d5c18280fa8213124c14d9367105e209c415888526be231c36181fc81f71c4c5ea92e281df18dc077822b01ef1a041998775074a1d82077c681072503760278003073e1d8c02792c7019f013c028407b860a2f52036c48f17bd011e21180170f6623b4435851f192608c201fc48f0709000e00180a9008e033c023807b007e000c02780ef00da0e2c06e90f922760e2c127915704b645643428e9b1d2e00043f287a328261ecc43a9391105e18f43ba800d22b6071427f8127266e06cc18585230a621074392823f047a123409682e50376065408040ef809e011c8968003007e096c02383e70c3244d203dc0030152011c067807a81030084871407b809e000c023803f00f602041c5825b22b244ec12791570d0a0d8c31e800d0eea13fc2888ba3060e11940c14081a1ca452c010838a80f700fc023800300f60204067c01d0042412a040c25b01020f9c30c913e8103093c1f3861922ba01161cd8380807f011c001804f010202a489580cf02be011401f801704820e2c9c890f9105e4cdc8ad40dd8716439a01fc03f034e14f42c684f9027603dc5fd83c50d4d033e895831f002e44b48708a6b225209348994081810200840128047000602a48714081808e000c02780811faa3f5c1c58fdb063e3f4c1278fdc815306b40bf82f7278e0bfc0354081808e44a40238081071644c2040c07b008e000c8958035063e19143a4913280f7013c023912c80db0e2c8a5404d835a0af40bf4047809a011c0fd404d808e000c027804d0f4620a40368241070501b604f9028809b000c023804f00f601340af8a1307160794077806c80f7013c0018047009a0e2c816404d810201ec026831f03be1aa417282df05c20c141a281dd014f478c12791ec810301ec1f3804d063e1864040824f205d01ee81492bb03be1aa417282df05c20c141a281dd23cd01b635482e505be0b84182834503ba47aa023c06d0006057c509807b014e009406784910152011c8f181b9257214c4185868e819f029c012804f255d029e001809f02be000c509804f0152011c1c580ce808f009c1fa83e70426042420180a7056e147c023830501b902a61fa80a880f701ec078c0250042465203dc00300da027c03d804f07164b22067d1ff036a4c3a03dc06d000601ec04f83e7009e18648f388df259901ee001806d00f6027e24881ec80f7057c0018a1300da0f9c03d8619009e4b3203dc49511262f5428f8305143101b6036809f02be013c008800307ce01ea04fc06d004a4ab2036c06d013e000c01a815f14260e2c06780ef8aba4e04696830504f902de01a80b68147)) (q (ReplayFast.packedGroup 6 0x22403f80a3250649a4044853d027e492c0ef928109f213fc888829b06d640443b180b7142645fc9c0802300f5028e044807f0a7a04fc0aa407f8ec6022403e807f2506444494291c90342492c18580a317a9068632681a080ff01f403f808902ab0084949407f836a022487a80410c9a0434182813f0a6a147c054815521ca01fc5378fd6836b02240da41a1814606820dac64d027e147c020810d060a4abc0128b7d23cd069e00f90888317165434483e30c9a1ea41e5871b00dd028e50790b3003a49a2001d12100064442044c0a30022010c044416b85c61df40c540898146043c04d8c21088a0f5c044414b829600944564161a4de008c8c2414b90ba49c200ac873203600548c5405780ae2fa2040c14b010244320a5c0250046437204dc96b013605ac83440d1a212009488e40cf871200940e340a791224752051c0d10162028c05390f0814703440de80a3063e18fc34093c10eea0702051c0d11882046c051821327820bf41708351063605841ea828d199d02c60ef81a6814f06f406880a3019e029c05891ef23e20a6c249939117aa232c0df40a7819e03440a580a7034f0dfc0d3414b83be029a067c1bd014606dc34081b5019e4b8c249829b0f6e489a067c0a3037a0c2c5ea80cf029506de0db80a3037a05f496f824f256d02c631f8681063e1dd405881c1843606720dfc73b0d8906f650e80d082970c2c5ea92b68287083c1b8821081a3028c010910b0286028c0de814b0ec6284c051802109d20fd48e1833d270215d418280d08297028c222876300fa06e43d393b30296050c0dec02124c5052e2498b208287028c01081430f66067c88b824d2219050e051802124ae19241b38021238611143b1807d0042050c01084f909fe1ecc5d1824d08d2052c84941bba5e2046486a41b7a572093c970417d86162f52077c4671551039e30a860d0a6a094a051c17d01461934020813f021a14d467b80e708920bf417087571209039e051813f0a6a19341b3817d03620554077807f827e14e429a826b06c6096406c842f01ce01fa077c0a31892028c326817d03620d9c07791ed23c60934399916481df028c3268763088a0e7c0be81b100820434182813f0a3e0d9c0d080ef049e43a45378fdc83470c3c1898171017e0de410d412f827e14d41358363025d066e05f82a1042d028e947819b0c5e18a4051817d03321dd400684ff024e144439282e505fa086c17183510ffe0bcc08981a30e0e18cc0b4846504e61e9492241b58b3231cc1aa835713861d9a0cdc3e31a5e0662051c3e30c9202a41b38685036a34bc1b193a30146093c000919123be4944810825f033506d61f18649275a093c51d41b18a3205fc29a82f711ca0bfc5c9414b80b2052a0cdc24b15e9035e12792aa816314f40d3938118e6235406b8760806b0f8c01a80290162003a0bec17d03350686020813f021a147c5f2419b863e066694c824f251d053e12b814e81bb18f406e41958596076a08ac60b022906461d48920830701c41d141758c9a07220b8d3f7040505be326827e82d7009449a416787ce059a08ec3e72759043e08e810e82d31a043e3402183e200820a8c4690385053600c88ba811b14d4046413d8aea4e5207fd1d5203603fc8c5413b82760ba408a86b08277184414382c9042d04562dc828509f503be87990e314de3f4a04ec5851411017617982de80ab008492e402f921649fa010c02f00ba0e2c012801d0042015202ec02f00ba04c41c5402f813a013c01792c92156007408c92b2815b14bc0568658813b017401792d0812715d4665405d80ba02741c5405d80ba009408a405d81de04ec017804f00ba0e7c1aa90ab25664f1c049405d80ba4aca077c13b005e000c02782ad027a0e7c47782e501060ab495f90ab256603bc354919d184240b209ec7b30e26221c09e414b87c60a7209ed2b314ae4afc96c83e318be34ba09dc02f009e4b2202ec02500b9045601781bc81e319144f340bd804a00848d2408d8c8a14e41cb4037886a04ea017c0370ec600bc0788a4d006d00be046802f006e066c815408d805e00dc0cd8146808b16f428e402f806e23bc17f808d008a00dc001802f029602f48548003006e00bc022808d029631ac05ec0bd256223bc172919b01df4e444118114817b0d5c182809323c614a49c889130f4620bc2449413043e04b414981b70471024e23487b301262e8a046c03711de0bfc0228037000602f485490a320ce42940468c2b215902f605e92b108d200bc0b492bc817b02f447782e5265e4ab413d808d256902f6234884108d200bc0b49196808b00dc526804f006e02f409e88ef06aa0d5c001804f02964b1c02782e523320c14957804523ce1ee4373841b0476186c077414b86aa23bc04181cf063a0ddc14040bd91de0bfc4779199017a04f612490c2817b0b9495d808d258e011695792cb0a0611cc1684037808a0094010801d006e04c402ac0a920d1011605e8055008a013c1cf804f255e096c09e80a9232904f600087cd07ce04f4851932d256904f60a492b6817b015405e8045049e096c328813d25be28ec445413d87ce096c0a480cf823242ba05ec055009e0e7c05e80010f9a02a485392cb1646466205ec6370f6621ac05e800d019e163428884f50e0608b202ac055006e0e1c8154055806e4ac4027839f006e) (ReplayFast.packedGroup 6 0x4a49fb826b0c7a00343ba81270e4a086c16380db023d04a601c8647018e068c086412588ce09d2016c02d05fe4f1c091c19d0eb20d4a08cc085031e0a7c01c816d032a08d2087c10f0fc10456342826b0c7a1dd437f84bc821f022c325816d054a14a4045864b0d0a0a9c4cb826b120e0b643718489021e224a085c8b70562335a07fc48f11b903f636992c8802f009400b903481eb4b4418286d3205503b6239815680cf019c51840e9811649d2063c6470651019e3258085095e0a9c2208039018e019c11a40e78d6e022c1a3800924b1036e19c827101b60b640b440e5920e09aa070c3c507aa0c4402e408b868e022c93780e122320394941809f01520582072c04f07961ea492984ff212a147c07c8c27251503869379095003e029407040b390ea221c43580b281c30464941408b868e039488580e10f52064404540e5814a038692d9257073a422a066c647070102c627d887909f902be27e809109f5028e03780938e3e198a048c51f06f5022e28f884480cb11a48484031862e021467682c70062074402e40318062133c50c815300ca02bc29f40138026022a03fc4950f2500be0179273009e4922017c07f005e0244940407f809e079c027924d04c2491c03f804a812349a42108a0f00950236210804a81171094476404b800223b4431872e8077048c0b7400f81220032004c00f0a7a13f40ef837f001100de6218bc48013003c29e813f0162002494980358042496a004c0090076003c29e84fd027e05fc2c184f90a22088c183841309ba10bc2ae83670c5e138c5f084ff0aea02c402b80350042495c99f8ccb08da424a01ad28f19964262007c04b001200ec322880f011a024c01a80090076012c322880f011a185c08a80e1001e00dc0459043250a18e428a81790e55022e0079265001e012c04580372572052c01a800900761914407808d0c2e045417483e308b218e450485150d461cac2ba82e50f664e54997824d0d5212241399049183619b435840358096038400792cf0096002401d8645101e003c0458035029602341ec8489027a2822045c04b001200ec322880f028a0232025c00f0116012c03dc07b2571012e471808b0362003c0a580e725364ae402592cf001e4e44411882f02e606ea025d2850232425a007c0090076003c0258645101e0234049c1330a2a0b6a025c00f0012012c1bf84fd001200ec3b1804305fa4f0450e8363000a0b841cc847d06920c6c06683d50555012e620881327ee02fc32680f4801f002407e800f036200dc03c802122f2402c92f826d238500de01b80fd001100de004803b006e012c922403780120294004803b006e474c025c64d027e024c0864037806e009400780a30362012a051c1190252312484c409386c60394135404b801200ec94992c920524664326813f021a109c12583050a3e0c9201bc00f001200ec94791e3204a193409f810d0a3e0c1453781b12329003e00780370126012c01081912116046492d404b8096002201bc00f006e024c00f80b10042496c12792608127003c03cc02124ad00de007803701620084849908f049e02a41d0403780424232007c009006e0024007807900970214341804a80f3003c0519293001e028c00483e300f20624074928f23121d8c340807d033e18f43ba800d038213fc16f82e50fd901e600780a3000a03a4947801f036201e4006810b09fe024a074c00f0146426203cc00900760eac1748a5108fe10bc03c40a3801200ec326813f021a048c4838857014614e418986170275003e00780e701164a4a007c00900760f8c22280e701d20624007928f213211a494c824d01da1f4c8c493730ec601f2074c44501ce002401d8005010601f40d8809b01fe03a420d928f213211a41f788670f9e4a640769373231103fe04d844500fa12041458693251e42642349299049a1f4c07693731976463c375919281db09ec92240e7801200ec326813f021a241c05183130c2e045417985150505022600f8088813b049441d400f8022003a045c09d0115012e004803b0956120c02540e1801200ec07386450956130460d8539064d028600f81188097117c02584790b160282058c009010a12ac2ca8b74813b027400482690b2e03b405182e727ae13ea045c0b1011502460d58090816f024427e40a3801200ec05140b18c5e002401d80850956012c22f858b074e1384050c0e10a6a104c21983208117002404284ab0b96130431585390116160428a80a108b9028e40785390a6a00241a082e68143170c59f408988d24d3c656407ba59e40cc96e81812161002603d85950d1201c400483e30c824e8c0bb80050f520f2c048806f0e3e211c1be821080f70224896807b0112077c8f380a1001201ec31d8645023a022405892ce814301ec004813301124a4a03dc07b01124b3a03dc0a100f6002404480a323ce02c69668043002205f2051c0b10011028650e800880f7002404486410ec6010c17e93c1016248741bf801105c2067418284fd0eae147c1ac8b7d23b1002603d804f00f60024050807107961ea40c5818309fe1034923892512010286038818b00ff069c923400980f601c410c83cb0f5200840c586890b2a060c002800909fe147c29a85390a7a103420380a112020a1423284e10152200c03c8ba301fd01ee044925b011201ec097815480f7))) (q (q (ReplayFast.packedGroup 6 0x1d1408c81492261024600b80ce810f045c896406f8236002c9fb80710b2a1ffc089809080db0024895401780161d8c005806f0c9605b4036800907ce01c41cf80170686479c043851f09f213f427f8575012647b4227887f10c612fc8f140938292478c8f58025133d021e325816d118621c4441816723da06348f1401780e2005c28f853109fa4b3c2ba84910a0e4e5200bc1b90062005c023c49114aa1a3c2ba8305044a13ea00bc071002e4abc3d98b7d008e03bc18280fd205101be005876300dd01fe0b6862f01462472037c00b142601fc036808700de024c01292cd23de1244329838f25b5024e95b806f80de0094049891d0a3e04a2049c25b23cd01be8f1816d123a18bc95782dd012613d40374087801601fc036859507961a243d484ff00de147c049809120e6478c06680f923d5003e08d87a9001e024203fc00b010e01fc03692b9004a4b8c12d92ce810f01fc08d806d0016002405880870b2e13f427d8c0d25c6147c27f845d092a119495c80250c1102c603f806d001602c401292e3244e12543db8047101a0a4c81980df25b902c695c807f80da02c401280b5004a002c08d807e816b14c409440b180da14c40c88845256d0246004859507961a243d480b1181a1584305860f030901b6005806d001200c4048806304de2baa048c07100124aea038c6850062192c0b680090b2a0f2c3d480b1181a1584305860f0f0a1a840c2406d80e2002c0048091088a0acc3b18a1300fa01b400480b5258602f418b891d198a197c29b80d48147028c27d40d5a7ee0c5c10480bf0ca6124c00480a902ba09746608293059203ec960866b139902f600491e4816b4fdc3ff8025001206e4961849318121eac98f87390e7604b2048c0710016024400492bb001216541e586890f5201bc04991e48123002495d811b004a01fe004859507961a243d480b109fe249418c407180c6002a036c0092589018e00492ac801701b4897800b00da4b5a005c00b00fe192c038806d00c60804012816d23fa1244325816d27ee09ac1e783d503363fdc21180910f860694900400b80e214c4100802516b2018c036807f00e214c410080b5260a09ac30c800b157d02d6012874480ff01fc038806d00c6080401292c7092247a40b6864725a210841ae81090f8501fe036807100c604bc100802510dd01c6031806d04024b1c01292bd0c9a010462480b480db1c4c89b8201004a01b4074871300c64b3a036c71300c6080401292c507c6193402092cf17e6119c69792e080c70804031806d017a455403891430c96009407291510842035403f40e58c961a1c3e040d590de0b0205ec06325ae0804012806300da02f4325818f02da487c3d991e910ea14c432c86e501ea2df205ec071257901b60368063225d01fe0b690f680db01fc03680630402009496a91e902da191c4fe92d080ff018c0368689257a04ec8f4406d80c6080403692d7004a04d429880e5247a2df447683050842108c82286d3262901b603192d700c608040128689031e4af496a87b3243e19340e48359119a08cc1828acf024a2df4375851f0e721b041f0405d862e0354176805c80c701fc10080bd0c9600940b6806d23e21ecc43a88b100c501b63d9871310ea1e7c03640bd80e2058a03fc0bd04020d6c012812700fe4b8c8f7852702da23b4323842125b501fe012807f02da191c38989fd25b901fe03f91f0824f08142948025108902f61ad8201017a1c4c8f88127258904ee14c8358817b063c012800110c61c4c96292270c9a07241828b7d0a3e0f042768db0802f192c00b80bd026300cc05c407f90de01fa030c06100f504be10a853111864c22094cb59108a4b3205cd3f701720434187819a824f0c5c0ba4125831e4afc91092d10c9a07240b692dd060a2fbc8f5411fa58a1c4c95e411984de44ca087d131226a049489940ef90d6108439788ec81d312449ca84f116b10396298884481c709cc27b40918922108c0774085879602443d4407b87ca192c286406d984e4b72031cc2723d5015e323803a803b00740fb824c80770f9c22c403981ce49ea018c64b023900b60168c4900624b4c0188057005a00ec96a92b10c9a0cc49638467004a00e40d490a9039a208c46281fd116e0b9496880c702e1015e92e8031805a1934072802d0c9a0cc408a871300f500b6016810f023e00b6036802d054e192c0b6806724ba4af496991e925ae4b1c29892b10262119c39a815b2056037c968402d80da03a496a92bd25a600b4963848f21524b5c46e888110fe4c9c9af81b300ae47a2016c06d01d200e4344818f010a04a4958826b053e00c40ca80e3005900c65188011010a1a2403692bd00ae00c44118063205500b60428a31031e1a2401c826b053e04640ca8629005a330a08ac0c704d5043e08a899680db058c0368997022a043c036864b02da265c13580c704b21c4c97092dd23e24ae441c903280db047c03640e380724fdc661898101c6068a036c10f025e1c4c97192cf091e01b4283891323e101b65138057073e208c442806c80af09ac14f8317024e23941638056825f043c34481290e264b8c97092dd0dd600e4344812925ba063c04293f704d60a7c097854523e206544c0852901c6017c819824b192104be5188011062e049c472882323462a5485841278cc61cc4660411f8d02) (ReplayFast.packedGroup 6 0x204c01e82990cc628bc4598317198201240698050801f019400b8071001e0024099804306fe238c00884fd0a3e21bc048407180ca005c035c6850c961122007c065002e003c320807a801f00248958065002e1904032868900fa003c1e584ff0f52147c07a82c3002e01c482a90fd227601ac45990e280d7005c035801305ca03547e9407180ca1a2403e83cb09fe1ea428f859500e2417405b892322ad01c621080f9015e02ec00c807081eb43cc87c80f92099019606783e700ca186488e80f5224216541e580b720a213fc491912481eb033c88e83e700ca18648938009223e099c86f802304b501960679123223a03d400880650032008c3208fcf21be021c18188d681eb0024067808d223d035612a8c1880cf019c00b40c581aa4a42028c1390282331c19d805080fb02941238016801707c400580a50059015603e80550189006e00d80f516b1020e4108b5f01061bda07ec0bd145e198c1b6825081e30524077929681cb00b4922405581ca012c02a80ab00420392076c04b22f103a631786291829039602a864b01a1015632592950096015206ac04b00424962068c7132535025613d8094809f012c02740b387ca02ca067c04b0042000a059c63901a1021e131830080a30cfc105404b810e012c028809d85fa027445780050085027617e8775120a0034505863f02f60d441a6804508a607fc167874d016628b2047d0a908d24b1a028c0510d120274119808e813b084c0438051013a1a241f293a305fa193c60f8849019e074c0b187b310d61c4c81992e10eba42c2067c051013a0bf4109804b0d120f949d1864f183e4b4c95e92b1205603b4854409d80a2033c047c2fd0c821a2402193c105c2001409140518096021c04782bf05fa033c60f80d500a2023c0728233010e012c15f80cf05fa307c06a88491416074c19784ff013a1ecc6158887244642b4200866e81cb021c025808f057e033c17e8c1f01aa01440b1884903a6051c3d9814d05f64b7a06ac849258e4b4c96a902b256205343d980f12579033e32180a2811f238c047804300224f04182814711ea1c4c12292dc811f238c02592c705fa023a051c6410d0a0cb4021409da2e22cdc8cf408f80960b7c8158305011d0256235810a811f4ac40478469013a4b42047cfc121964334233809c810718740ac404b810e012c047835519ce166463981371112020c0b54093894a033a047c2f5069501ae049801a8097238c00483e70096420490d92192002108c02193c101620c1490e84690146027491280d52441012e04388490012012c8529197255a409c0c98a6b0f4e1eac43587cf0fd6010c32082fd01ca02c4170806b257613ec23484ff012a065c1f6404b810e21241f380e901aa03f4047804a81d3212407481010846042408691a10086028c0589198821b006c07a88ec821342bc02180b104b6429a080d031008602c412d902881fb21248519195204a4acc07dc01b002603d63f5851f01c903a68519195256e006c3f5825b01ca4abc28f80a5108a44a2072c19309f213f427f8575020223249cb40d58c7608aa068c6871905033e15183ad019102f618a835105c502461fe83ff044210845448fd3012240d205cc02904ca238403440b5923e428c011906681671a041968775001a01142298061040e24142b5851d0c2e16d418486c9022502c60028218808b0eac02240a388d211ba049c7eb26c5023e210808e80ef083441f841900ed01fe0158303028601fa048c49109264b9a047c4232059021e320807281031084237407f8a32201a036c01f00d901c640e801680df09540a74065802e0342030c68117c1014e0048c0c801707c4005402d805a005a001c06100ca444c1f38009221e022c30c91150006445c1a7800d221a020486e84ff08420fc4399886a80070184032911307ce0024887808b0c32445400b9109009e000c029910d0102119c4f8405380c2019488983e70012443c0458619222a005c884804f000606b40bf910d0aea147c23380530cb101b660080ee80cb07ac030c061002e02ac02a924c80c3002492c801700c2013c922406181160f9c92b925b092202a430c809b071e497a023d25f0292498201dc687007500e60458038802f005c005806d22260024887808b00e2444488681670152445c040824e802f01bc00b800b001200e4004804700e249ca023c0090c96499c02388d30262023a023c009049e059c93c401780da002c00b926b0116192c0b68763240e011c0389268808f47140dc92710a62022c023811c802f002c045864b00da018400b808b0c9605b4032807123910196045864b023a210c0b3835d239d018600580650116192c03f8087003e008c469803300c202e48bf40878116192c08e80710f6603bc4e9407f8ec6022c3258445092203140dc807f11a600cc0868305057202e40a5407f89221ecc3db880d10ea01fc14981b301be4a3203fc875016606cc80b4065801601b4944853100ca482c0e588ed16fa108c210830520261b4c9434065801601b49448531026a49fc0328a7680df002c92e806d801602aa00bc16d2395002e005876300de005c036864b02da43c2036c00b002e01bc5098087225a44a403690f1123a01fc27a800c80db01b48788653021d021e2ca807f21e101be005806f002e024403683e7010e44a489b912d0a62)) (q (ReplayFast.packedGroup 6 0x12041b1826b01d61d8c9fb83d5232e06bc90d87ff0c3e064c5ae872d16c100569e083050255002e00c808b0016007c894804b251e0034038801d0ec603ac8518015255e486400d9194803f4adc00692b52146029495780a901fe02d49a940198032002c01781f1002e4adc00692b5014a4abc04a90a280334acc005c00b003242aa005c019001642bc0199099003e007485340378162010a019c04b015a022a00fc4670101002e00c800d0016012c00f90a10842003402c90d900e641b447193c100e23f14182812b20f9007e00c800d21a1002e0068019003e4344045800b00b60034850401f8116003400c803721a2007c0194037801a431a019c00d21ad007e2108025007d00660078019003e00343b1923f08420214050921c801f00cc27f8151003200dc01c8033003e11cc27f83f310ca4c9c00c800f0ec64872007c0b3001e0b0c912400f89fa147c40b80a5001d00e600f8473006613fc1f98867110600e42228cad01fe15d427e851f0002056c96d4039803200e496482c3244100e600c85dd0a3e13f401bc599006d00ce00c803309f615d40448038806700cc3b48421084611cc27d80450d3609cc13d8121008e40b492f804b0fc64a5a023c75507ce18d402b86430116012c0349018808b13ec2ba8019118a2214656803909f500ce0198885003213ec2ba8cad0073339c01bc595243900ce41180330d6e00dc1728395045e022a01bc2cd0e5500ce21084230836006427d85992002488491280b90166015200ec0a50162010c00b4019806600640069299003e0dbc0364019803e003401b801925b21084042804480330dbc2398037003e006401c824f259203cc8f34019806e00cc0af866305ca011c00c86ed003a286a023ca2f069a02f4409804901fa02fc509829f198100de03e8037008b003405092ca806f007c23980368073093c967403780fa093c0ab9029006b037c069807a8067012c05080210063013c92d401981160174922400d801a18fc340877505fa006400093c105c202dc63d835103fe035200cc5950f520594018400d801a002401c8003014a0002006c00d003200be010928e801b00640108025001a0d8c28881030c1e00c4017929280630034288877507ce34bc2ca809901d202da017c4450002003427f877507ce34bc004864f016e1c0c1c84019a7ee005c06682bb0c52192c13583cf005e0064114825d01b500be052805f05a61abc1748a50803301149fb801704d60a7c660802f0576192c05280090192014c41985e1096e136c0888060802b190400a807f10910056320803104aa00a401983b10fc6021c3a88083197220840528d7300ee017c06e4013814a4a4a000c00101520384009804b0c8201c49e088e3057e0bf4949831505c203d400a801901ee067408385bf06e61d4c06c80bf0ec60bf49e08641033a012c004837f0eea13f401b851f08fa024c0078a77252100661e4853b00e90056025807111c600548c5909b2036018c1f386190ec64a7c07d92148027000402e8013251e01e4009c00100ba04140098035002602a404d83e7003203b4399824d01de011a00cc021002702a4000805d013603841f39293248a462430c8763252e187c1cf842100264a6412687d3265a4262009c63d017a00343ba84ff00a100063b180010096013400980192525004e026800100260066037899680270064000804b07ce01ac03286190025019600c800100ca012c07b888d011a035a035c0010032019402583e700d618648ee406b809647548ef8467014e10843fd8867110603e4226406580960f9c0a48065014e47548ee842106fe02ba032c04b00ca004e94f92a10a62238c025901b0026426a032c04b0142427c446808c80330004025800900ca01ac00c88e320390066004929d07ce006412792a502924a8c0d280c280d701ac000406580021904025809e809b0004320804b013e00043208031009a0004320804b00120194039918c80cb0024025929d00ca4a9400684ff02a24272026c0010c82012c026809f80624a4a026c0010c8200c4000804b001e01344718015013d00060808001002e000c1f380a901361ecc010928f01e201b2080c001002e0412036c199252500061f38619000100be1e481d8800302a41cf800901360a440178167132e0a2c240823b020201b40008673235642f497d819308e62c02000c10900021ecc9af80ef064607e2084c00924e60234940406d8136093c00492c125b201b48564101813600049af9257256a206c851402f8152026c082802f02121ecc080928e8213026c3d187b31052042492b92b325722dfc8f1410981de0284855410580120312017c009252600bc957805b2591040605080ef213d02b612184210cba127443680ad117903e62ba80ae81eb1444394856509f1027615f809c80fb1a2403e40618c7a0182043c029010d03ae9e388e5020a02a401640b984ca18ec321861b0cf21c0405c40e3809602ee010808a808b293431e86810ec623bc1ab818f06aa02ec3ba8761074a035407582d500c2011400640d58d661ab426f879681a70a7c13540d181a24a52060c0c1002d02ee1aa8a90813b0bf412b8c33055e0f4a04bd3c100de0c4c16b40918c7e01cc04e407b8762005a038c31727810196011824e80a31c9417280e3012d003e004800f225501269fb8c4104a2) (q (ReplayFast.packedGroup 4 0x1428192e1244e2cdc96740098006004c94b9189165a4062001c001001e4974025929500260024006864d0082000c0118097000a4b4c963873313cd0026000800f24ba012c94a800900e247a2004c0010026002c968842107ea003c92e804b252a4b5c160886d11c603ac00288631062002434c400b8002003c92e804b252a4b5c0098257006a002c065902b23d2466c211801480270004100400f800207c4016802100020342006c001023d002e01e831711e5001617e82e1008600149e08641012e02740ce87590d120d4a004c001011d000e000919b01d64a52000c013019e002c00080030016190c01d4003802e4a3c0018025001202340048017001a4aac007909e8013002400b92908007004c001804b002e006401b92928027004c025801b003a002492c908b001e495a00ec013001a012c930801b8042004e00b80130033002c2228000802f002c00b80670001005e005864b0145002e005801705c60b7c00d86470031006e00e80e30035005e00f802f003a005c00d402f8176007200fc0170096007400dc00d25324a3c0079098802f002c00d8017018e05c4189830f0016006c00b80c705f10076082800b0036045400b401b8266002a00cc0c105de061a005c00b001203140058009214a0074004800b258a003496092ad08e6) (ReplayFast.packedGroup 2 0xc00780ab00860024000804b00061c4c0088005253500060008651001e048400380e70456498a004c003001e00ac05540018002004c00780090056009c072925f2116402c0c080308013000c0078009009602aa004c001001e0394014800900220016000800300261c4c8d180911416)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33272 : (runProg 6 (evenMask 217) (s33272,get4 s33272 0) p33272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h70 h73 h85 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33272 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3437,(R (R Z6781 u21 21) u85 85),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z921,Z4919,Z7378,Z921⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z5872,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z193,Z3663,(R (R (R Z6934 u21 21) u70 70) u85 85),Z193⟩,⟨Z1121,Z5002,Z7540,Z1121⟩,⟨(R (R Z1973 u70 70) u98 98),Z5393,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6108,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R Z484 u9 9),Z3881,Z7074,(R Z484 u9 9)⟩,⟨(R u122 Z1348 122),Z5093,Z7783,(R u122 Z1348 122)⟩,⟨Z2138,Z5559,Z2138,Z2138⟩,⟨Z2873,(R Z6344 u123 123),Z2873,Z2873⟩⟩,⟨⟨Z659,Z4779,Z7208,Z659⟩,⟨Z1572,Z5185,Z1572,Z1572⟩,⟨Z2326,Z5733,Z2326,Z2326⟩,⟨(R Z3235 u61 61),Z6575,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z6813,(R u1 Z43 1)⟩,⟨Z967,Z4935,(R (R Z7428 u21 21) u85 85),Z967⟩,⟨Z1821,Z5311,Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z5970,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3715,(R Z6966 u70 70),Z310⟩,⟨Z1181,Z5031,(R (R Z7595 u98 98) u123 123),Z1181⟩,⟨Z2009,Z5422,Z2009,Z2009⟩,⟨Z2771,(R Z6162 u123 123),Z2771,Z2771⟩⟩,⟨⟨Z522,Z4172,Z7099,Z522⟩,⟨(R u32 Z1418 32),Z5122,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2193,Z5583,Z2193,Z2193⟩,⟨(R u122 Z2992 122),(R (R Z6402 u21 21) u85 85),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z692,Z4818,(R (R Z7234 u21 21) u85 85),Z692⟩,⟨(R u96 Z1603 96),Z5204,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z5772,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z6636,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z6858,(R u65 Z130 65)⟩,⟨Z992,Z4952,(R Z7477 u123 123),Z992⟩,⟨Z1869,Z5344,Z1869,Z1869⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6030 u70 70),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z346,Z3810,(R Z7004 u70 70),Z346⟩,⟨(R u32 Z1216 32),Z5055,(R (R Z7655 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨Z2029,Z5482,Z2029,Z2029⟩,⟨(R (R Z2808 u51 51) u53 53),Z6216,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z564 u73 73),Z4716,(R (R Z7135 u98 98) u123 123),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5145,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z5668,Z2237,Z2237⟩,⟨Z3052,(R (R Z6458 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4861,Z7307,Z739⟩,⟨(R u32 Z1642 32),Z5236,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z5812,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,(R Z6724 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z175,Z3620,(R (R Z6899 u70 70) u123 123),Z175⟩,⟨Z1025,Z4978,(R (R Z7507 u21 21) u85 85),Z1025⟩,⟨Z1922,Z5366,Z1922,Z1922⟩,⟨Z2659,(R Z6066 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z379,Z3859,(R (R Z7041 u21 21) u85 85),Z379⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5071,(R (R (R Z7680 u21 21) u85 85) u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z5523,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2835,(R Z6288 u123 123),Z2835,Z2835⟩⟩,⟨⟨Z621,Z4757,Z7174,Z621⟩,⟨(R u32 Z1530 32),Z5164,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z5695,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R (R Z6478 u21 21) u85 85),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4892,(R Z7330 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z5841,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z6750,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z6787,(R u65 Z24 65)⟩,⟨(R Z930 u81 81),Z4923,Z7402,(R Z930 u81 81)⟩,⟨Z1800,Z5291,Z1800,Z1800⟩,⟨(R u48 Z2471 48),Z5895,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3671,(R Z6946 u70 70),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1143 u85 85),Z5012,(R Z7550 u123 123),(R Z1143 u85 85)⟩,⟨Z1977,Z5397,Z1977,Z1977⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6118,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z501,Z3885,Z7082,Z501⟩,⟨Z1379,Z5104,Z7799,Z1379⟩,⟨Z2158,Z5563,Z2158,Z2158⟩,⟨Z2887,(R (R Z6354 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R Z666 u73 73),Z4791,(R (R Z7215 u21 21) u85 85),(R Z666 u73 73)⟩,⟨(R u32 Z1576 32),Z5191,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2331 125),Z5745,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u125 Z3253 125),Z6584,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z6821 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z971,Z4940,(R Z7444 u98 98),Z971⟩,⟨Z1843,Z5327,Z1843,Z1843⟩,⟨(R u113 Z2506 113),(R (R Z5982 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z325 u3 3),Z3756,(R (R (R Z6975 u21 21) u70 70) u85 85),(R Z325 u3 3)⟩,⟨(R Z1195 u85 85),Z5035,Z7613,(R Z1195 u85 85)⟩,⟨Z2015,Z5448,Z2015,Z2015⟩,⟨Z2780,Z6176,Z2780,Z2780⟩⟩,⟨⟨(R Z535 u9 9),Z4300,(R (R (R Z7108 u21 21) u85 85) u98 98),(R Z535 u9 9)⟩,⟨(R u32 Z1426 32),Z5131,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z5603,Z2204,Z2204⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6422,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z697,Z4824,(R (R Z7255 u98 98) u123 123),Z697⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z5784,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,Z6660,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z153,Z3566,(R Z6876 u123 123),Z153⟩,⟨Z1004,Z4966,Z7492,Z1004⟩,⟨(R (R Z1893 u5 5) u33 33),Z5349,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2613 113),(R Z6038 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z350,Z3823,(R (R Z7014 u70 70) u123 123),Z350⟩,⟨(R u96 Z1229 96),Z5059,(R (R Z7661 u21 21) u85 85),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5488,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2818,(R (R Z6246 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨Z569,Z4734,Z7145,Z569⟩,⟨(R (R Z1489 u25 25) u61 61),Z5149,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R Z2241 u123 123),Z5676,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3078 u58 58),(R (R Z6464 u21 21) u85 85),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z745,Z4866,Z7312,Z745⟩,⟨(R u96 Z1646 96),Z5250,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3357,(R (R Z6729 u70 70) u123 123),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3639,(R (R Z6907 u70 70) u98 98),Z180⟩,⟨Z1036,Z4985,(R Z7523 u98 98),Z1036⟩,⟨Z1931,Z5374,Z1931,Z1931⟩,⟨Z2664,(R Z6073 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z403 u70 70),Z3863,Z7048,(R Z403 u70 70)⟩,⟨(R Z1328 u25 25),Z5076,(R Z7741 u98 98),(R Z1328 u25 25)⟩,⟨Z2083,Z5537,Z2083,Z2083⟩,⟨Z2840,(R (R Z6301 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4762,Z7179,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5168,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z5703,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R (R (R Z6488 u21 21) u85 85) u123 123),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4904,(R (R Z7336 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1723,Z5269,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z5849,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3415,Z6757,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z6798,Z35⟩,⟨(R Z934 u81 81),Z4927,(R Z7409 u123 123),(R Z934 u81 81)⟩,⟨Z1812,Z5301,Z1812,Z1812⟩,⟨(R u112 Z2475 112),(R Z5954 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z267,Z3680,(R Z6952 u70 70),Z267⟩,⟨(R Z1147 u70 70),Z5016,(R (R Z7569 u21 21) u85 85),(R Z1147 u70 70)⟩,⟨Z1990,Z5404,Z1990,Z1990⟩,⟨Z2750,(R Z6130 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z506 u73 73),Z4056,Z7087,(R Z506 u73 73)⟩,⟨(R u89 Z1389 89),Z5108,Z7808,(R u89 Z1389 89)⟩,⟨(R u122 Z2165 122),Z5568,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2892,Z6372,Z2892,Z2892⟩⟩,⟨⟨Z671,Z4797,Z7222,Z671⟩,⟨(R u32 Z1580 32),Z5196,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u125 Z2335 125),Z5758,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6606,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R (R Z6825 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R Z983 u81 81),Z4944,(R Z7449 u98 98),(R Z983 u81 81)⟩,⟨Z1852,Z5333,Z1852,Z1852⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3761,(R (R (R (R Z6980 u21 21) u70 70) u85 85) u123 123),Z330⟩,⟨Z1199,Z5042,(R (R (R Z7645 u21 21) u85 85) u98 98),Z1199⟩,⟨Z2020,Z5464,Z2020,Z2020⟩,⟨Z2784,(R (R Z6185 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z545,Z4500,(R (R Z7112 u21 21) u85 85),Z545⟩,⟨(R u96 Z1440 96),Z5136,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z5621,Z2209,Z2209⟩,⟨(R u57 Z3003 57),Z6432,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z720,Z4843,Z7272,Z720⟩,⟨(R u32 Z1629 32),Z5221,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z5792,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,(R Z6696 u123 123),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3610,(R Z6888 u70 70),Z160⟩,⟨Z1016,Z4970,Z7496,Z1016⟩,⟨Z1899,Z5356,Z1899,Z1899⟩,⟨Z2628,(R Z6048 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3827,(R Z7022 u70 70),Z354⟩,⟨(R u96 Z1238 96),Z5063,(R (R Z7667 u21 21) u85 85),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5501,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,Z6262,Z2827,Z2827⟩⟩,⟨⟨Z593,Z4743,Z7152,Z593⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5153,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2248 48),Z5683,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3133 125),(R (R Z6468 u21 21) u85 85),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z767,Z4877,(R Z7318 u123 123),Z767⟩,⟨(R u96 Z1650 96),Z5255,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z5826,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R (R Z6736 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z185,Z3645,(R Z6917 u70 70),Z185⟩,⟨Z1041,Z4994,(R (R Z7529 u98 98) u123 123),Z1041⟩,⟨Z1941,Z5378,Z1941,Z1941⟩,⟨Z2673,(R Z6078 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z470,Z3873,(R (R Z7056 u21 21) u85 85),Z470⟩,⟨(R u89 Z1336 89),Z5081,(R (R Z7757 u98 98) u123 123),(R u89 Z1336 89)⟩,⟨(R u57 Z2095 57),Z5545,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2847,Z6322,Z2847,Z2847⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4767,(R (R Z7190 u21 21) u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5174,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z5710,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u61 61),(R Z6546 u98 98),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z883,Z4910,(R (R (R Z7341 u21 21) u85 85) u123 123),Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z5273,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z5859,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,Z6765,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z6806 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4931,(R (R (R Z7424 u21 21) u85 85) u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨Z1817,Z5305,Z1817,Z1817⟩,⟨(R u112 Z2479 112),Z5962,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3708,(R (R (R Z6959 u21 21) u70 70) u85 85),(R Z272 u5 5)⟩,⟨Z1166,Z5020,(R (R Z7573 u21 21) u85 85),Z1166⟩,⟨Z2001,Z5413,Z2001,Z2001⟩,⟨(R (R Z2757 u50 50) u53 53),Z6146,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z510 u73 73),Z4104,Z7091,(R Z510 u73 73)⟩,⟨Z1403,Z5113,(R Z7835 u123 123),Z1403⟩,⟨(R u122 Z2172 122),Z5575,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z2988 122),Z6388,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z679,Z4805,(R (R Z7230 u21 21) u85 85),Z679⟩,⟨(R u96 Z1599 96),Z5200,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 Z2340 125),Z5766,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6616,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R Z6842 u98 98),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z4948,Z7468,(R Z988 u81 81)⟩,⟨(R Z1865 u98 98),Z5338,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6008,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z341,Z3793,(R (R Z6996 u70 70) u98 98),Z341⟩,⟨(R u32 Z1206 32),Z5046,(R (R (R (R Z7650 u21 21) u85 85) u98 98) u123 123),(R u32 Z1206 32)⟩,⟨Z2025,Z5476,Z2025,Z2025⟩,⟨Z2795,Z6198,Z2795,Z2795⟩⟩,⟨⟨(R Z559 u73 73),Z4568,(R Z7130 u98 98),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5140,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z5658,Z2226,Z2226⟩,⟨(R u57 Z3011 57),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z735,Z4849,Z7293,Z735⟩,⟨(R u32 Z1636 32),Z5228,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z5805,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,(R Z6718 u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3616,(R Z6893 u70 70),(R Z165 u3 3)⟩,⟨Z1021,Z4974,(R (R Z7503 u21 21) u85 85),Z1021⟩,⟨Z1912,Z5360,Z1912,Z1912⟩,⟨Z2648,(R (R (R Z6054 u21 21) u70 70) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z360,Z3831,(R (R Z7029 u70 70) u123 123),Z360⟩,⟨(R u96 Z1245 96),Z5067,(R (R Z7673 u21 21) u85 85),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5506,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨Z614,Z4749,Z7159,Z614⟩,⟨(R u32 Z1520 32),Z5160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z5689,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3141 125),(R (R Z6473 u21 21) u85 85),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z773,Z4883,Z7324,Z773⟩,⟨(R u96 Z1654 96),Z5260,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z5834,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,Z6741,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z189,Z3656,(R Z6925 u70 70),Z189⟩,⟨Z1113,Z4998,Z7534,Z1113⟩,⟨Z1953,Z5386,Z1953,Z1953⟩,⟨Z2677,(R (R Z6096 u70 70) u123 123),Z2677,Z2677⟩⟩,⟨⟨Z478,Z3877,Z7062,Z478⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5086,Z7770,(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5549,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2866,Z6332,Z2866,Z2866⟩⟩,⟨⟨Z652,Z4774,(R (R Z7203 u21 21) u85 85),Z652⟩,⟨(R u96 Z1558 96),Z5181,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,Z5714,Z2310,Z2310⟩,⟨Z3211,(R (R Z6564 u98 98) u123 123),Z3211,Z3211⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4914,Z7363,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5280,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2460 48),Z5865,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3432,Z6773,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z6783 u98 98),(R u65 Z19 65)⟩,⟨Z922,Z4920,(R Z7386 u123 123),Z922⟩,⟨Z1797,Z5288,Z1797,Z1797⟩,⟨(R u48 Z2467 48),(R Z5879 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3665,(R (R Z6936 u70 70) u98 98),(R u65 Z231 65)⟩,⟨Z1134,Z5004,Z7542,Z1134⟩,⟨(R Z1974 u70 70),Z5394,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2713 113),Z6110,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z3882,Z7077,Z497⟩,⟨(R u122 Z1353 122),Z5096,(R Z7792 u123 123),(R u122 Z1353 122)⟩,⟨Z2145,Z5560,Z2145,Z2145⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨Z660,Z4785,Z7209,Z660⟩,⟨(R u32 Z1573 32),Z5186,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2327 125),Z5742,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3236,Z6576,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z6814,(R u1 Z44 1)⟩,⟨Z968,Z4936,(R (R Z7429 u21 21) u85 85),Z968⟩,⟨Z1822,Z5312,Z1822,Z1822⟩,⟨(R u112 Z2484 112),Z5974,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3716,(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),Z320⟩,⟨Z1184,Z5032,Z7599,Z1184⟩,⟨Z2010,Z5426,Z2010,Z2010⟩,⟨Z2776,(R Z6164 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z531,Z4212,Z7101,Z531⟩,⟨(R u32 Z1419 32),Z5127,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,Z5585,Z2197,Z2197⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z6404 u21 21) u85 85),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z693,Z4819,(R (R (R Z7236 u21 21) u85 85) u123 123),Z693⟩,⟨(R u96 Z1604 96),Z5205,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z5775,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R Z6646 u123 123),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R Z6861 u123 123),Z139⟩,⟨Z993,Z4956,(R Z7481 u123 123),Z993⟩,⟨(R Z1870 u98 98),Z5345,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2602 113),(R Z6032 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z3813,(R Z7009 u70 70),Z347⟩,⟨(R u32 Z1218 32),Z5056,(R (R Z7656 u21 21) u85 85),(R u32 Z1218 32)⟩,⟨Z2030,Z5484,Z2030,Z2030⟩,⟨(R (R Z2810 u51 51) u53 53),Z6234,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z565,Z4720,Z7138,Z565⟩,⟨(R u96 Z1458 96),Z5146,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u123 123),Z5669,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3061,(R (R Z6460 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨Z740,Z4862,(R (R Z7308 u21 21) u85 85),Z740⟩,⟨(R u96 Z1643 96),Z5237,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z5813,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R Z6725 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z176,Z3632,(R Z6903 u70 70),Z176⟩,⟨Z1029,Z4979,(R (R Z7508 u21 21) u85 85),Z1029⟩,⟨Z1923,Z5367,Z1923,Z1923⟩,⟨Z2660,(R Z6067 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z385,Z3860,(R Z7043 u98 98),Z385⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5072,(R (R (R Z7683 u21 21) u85 85) u123 123),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z5526,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2836,Z6294,Z2836,Z2836⟩⟩,⟨⟨Z622,Z4758,Z7175,Z622⟩,⟨(R u32 Z1531 32),Z5165,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z5696,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R (R Z6480 u21 21) u85 85),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4899,(R (R (R Z7333 u21 21) u85 85) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5265,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2430 112),Z5842,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z6751,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R (R Z6794 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R Z931 u81 81),Z4924,Z7404,(R Z931 u81 81)⟩,⟨Z1801,Z5292,Z1801,Z1801⟩,⟨(R u112 Z2472 112),(R (R Z5907 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z261,Z3672,(R (R (R Z6947 u21 21) u70 70) u85 85),Z261⟩,⟨(R (R Z1144 u70 70) u85 85),Z5013,Z7553,(R (R Z1144 u70 70) u85 85)⟩,⟨Z1981,Z5399,Z1981,Z1981⟩,⟨Z2734,(R (R Z6121 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z502,Z3886,(R (R Z7083 u21 21) u85 85),Z502⟩,⟨Z1380,Z5105,Z7803,Z1380⟩,⟨(R Z2159 u58 58),Z5564,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2888,(R (R Z6356 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨(R Z667 u73 73),Z4792,(R Z7217 u98 98),(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),Z5192,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z5746,Z2332,Z2332⟩,⟨(R Z3262 u123 123),Z6588,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R (R Z6822 u21 21) u85 85),(R u65 Z69 65)⟩,⟨Z972,Z4941,(R Z7446 u98 98),Z972⟩,⟨Z1844,Z5328,Z1844,Z1844⟩,⟨(R u113 Z2507 113),(R Z5990 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3758,(R (R (R Z6976 u21 21) u70 70) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1196 u85 85),Z5036,Z7618,(R Z1196 u85 85)⟩,⟨Z2016,Z5453,Z2016,Z2016⟩,⟨Z2781,Z6180,Z2781,Z2781⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4400,(R (R Z7109 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5132,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z5610,Z2205,Z2205⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6425,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z703,Z4828,Z7257,Z703⟩,⟨(R u96 Z1608 96),Z5212,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z5785,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,(R Z6668 u123 123),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z154,Z3568,(R Z6884 u70 70),Z154⟩,⟨Z1005,Z4967,Z7493,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5351,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R Z6040 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z351,Z3824,(R Z7016 u70 70),Z351⟩,⟨(R u96 Z1232 96),Z5060,(R (R Z7662 u21 21) u85 85),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5493,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2819,(R (R Z6248 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨Z588,Z4735,Z7146,Z588⟩,⟨(R u89 Z1498 89),Z5150,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2242,Z5678,Z2242,Z2242⟩,⟨(R u122 Z3092 122),(R (R Z6465 u21 21) u85 85),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z746,Z4868,Z7313,Z746⟩,⟨(R u96 Z1647 96),Z5252,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z5819,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z181,Z3641,(R Z6909 u70 70),Z181⟩,⟨Z1037,Z4991,(R Z7524 u98 98),Z1037⟩,⟨Z1934,Z5375,Z1934,Z1934⟩,⟨Z2670,(R Z6074 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z404,Z3864,Z7049,Z404⟩,⟨(R (R Z1330 u25 25) u58 58),Z5077,(R Z7748 u98 98),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2084,Z5542,Z2084,Z2084⟩,⟨Z2841,(R (R Z6302 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4763,Z7181,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5171,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z5704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6534 u98 98),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4905,(R (R Z7337 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5270,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z5852,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,Z6758,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,Z6799,(R u1 Z36 1)⟩,⟨Z936,Z4928,(R (R Z7411 u21 21) u85 85),Z936⟩,⟨Z1813,Z5302,Z1813,Z1813⟩,⟨(R u112 Z2476 112),(R Z5956 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3703,(R Z6954 u70 70),(R Z268 u5 5)⟩,⟨Z1148,Z5017,(R (R Z7570 u21 21) u85 85),Z1148⟩,⟨Z1993,Z5405,Z1993,Z1993⟩,⟨Z2754,Z6134,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u73 73),Z4060,Z7088,(R Z507 u73 73)⟩,⟨(R u89 Z1397 89),Z5109,(R Z7813 u123 123),(R u89 Z1397 89)⟩,⟨Z2166,Z5570,Z2166,Z2166⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6378,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z676,Z4799,Z7223,Z676⟩,⟨(R u32 Z1581 32),Z5197,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u125 Z2337 125),Z5759,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6608,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R (R (R Z6827 u21 21) u85 85) u123 123),(R u65 Z117 65)⟩,⟨(R Z984 u81 81),Z4945,(R (R Z7451 u98 98) u123 123),(R Z984 u81 81)⟩,⟨Z1853,Z5334,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z6002,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3762,(R (R Z6993 u70 70) u98 98),Z331⟩,⟨(R Z1200 u85 85),Z5043,(R (R (R Z7646 u21 21) u85 85) u98 98),(R Z1200 u85 85)⟩,⟨Z2021,Z5473,Z2021,Z2021⟩,⟨Z2785,(R (R Z6186 u21 21) u85 85),Z2785,Z2785⟩⟩,⟨⟨Z548,Z4512,(R (R Z7113 u21 21) u85 85),Z548⟩,⟨(R u96 Z1444 96),Z5137,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z5648,Z2214,Z2214⟩,⟨Z3005,Z6436,Z3005,Z3005⟩⟩,⟨⟨(R Z721 u70 70),Z4846,Z7273,(R Z721 u70 70)⟩,⟨(R u32 Z1630 32),Z5224,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z5794,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,(R Z6713 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R (R (R Z6889 u21 21) u70 70) u85 85),Z161⟩,⟨Z1017,Z4971,Z7497,Z1017⟩,⟨Z1901,Z5357,Z1901,Z1901⟩,⟨Z2645,(R Z6050 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z356,Z3828,(R Z7023 u70 70),Z356⟩,⟨(R u96 Z1241 96),Z5064,(R (R Z7668 u21 21) u85 85),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5502,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2828,Z6266,Z2828,Z2828⟩⟩,⟨⟨Z600,Z4744,Z7153,Z600⟩,⟨(R u125 Z1508 125),Z5154,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2249 48),Z5684,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 Z3135 125),(R (R Z6469 u21 21) u85 85),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z770,Z4878,(R (R Z7320 u21 21) u85 85),Z770⟩,⟨(R u96 Z1651 96),Z5256,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z5827,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3380,(R Z6738 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z186,Z3649,(R (R (R Z6920 u21 21) u70 70) u85 85),Z186⟩,⟨Z1095,Z4995,Z7531,Z1095⟩,⟨Z1943,Z5379,Z1943,Z1943⟩,⟨Z2674,(R Z6080 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z471,Z3874,(R Z7058 u98 98),Z471⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5082,(R (R Z7761 u98 98) u123 123),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5546,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2862,Z6324,Z2862,Z2862⟩⟩,⟨⟨Z646,Z4768,(R Z7192 u98 98),Z646⟩,⟨(R u96 Z1549 96),Z5177,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z5711,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u58 58),(R Z6548 u98 98),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z894,Z4911,(R Z7353 u98 98),Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z5274,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z5861,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3425,Z6766,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3467,(R Z6808 u98 98),(R u1 Z40 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4932,(R (R Z7425 u21 21) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z5964,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z300,Z3710,(R (R Z6961 u70 70) u98 98),Z300⟩,⟨Z1167,Z5021,(R (R (R Z7576 u21 21) u85 85) u123 123),Z1167⟩,⟨Z2002,Z5414,Z2002,Z2002⟩,⟨(R (R Z2759 u50 50) u53 53),Z6147,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z512,Z4124,(R Z7093 u123 123),Z512⟩,⟨(R Z1411 u123 123),Z5114,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u122 Z2178 122),Z5576,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z2989 122),(R Z6394 u123 123),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z680,Z4812,(R (R Z7231 u21 21) u85 85),Z680⟩,⟨(R u96 Z1600 96),Z5201,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2341 125),Z5768,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6624 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R Z6843 u98 98),(R u65 Z127 65)⟩,⟨Z989,Z4949,Z7469,Z989⟩,⟨(R Z1866 u98 98),Z5339,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z342,Z3794,(R (R (R Z6999 u70 70) u98 98) u123 123),Z342⟩,⟨(R u32 Z1209 32),Z5049,(R (R Z7652 u21 21) u85 85),(R u32 Z1209 32)⟩,⟨Z2026,Z5477,Z2026,Z2026⟩,⟨Z2796,Z6202,Z2796,Z2796⟩⟩,⟨⟨(R Z560 u73 73),Z4572,(R Z7131 u98 98),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5141,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z5665,Z2228,Z2228⟩,⟨(R u57 Z3012 57),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z736,Z4854,(R (R Z7295 u21 21) u85 85),Z736⟩,⟨(R u32 Z1638 32),Z5230,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),Z5807,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,(R (R (R Z6719 u21 21) u70 70) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z172,Z3617,(R Z6894 u70 70),Z172⟩,⟨Z1022,Z4975,(R (R Z7504 u21 21) u85 85),Z1022⟩,⟨Z1918,Z5361,Z1918,Z1918⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6056 u21 21) u70 70) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z375,Z3832,Z7037,Z375⟩,⟨(R u96 Z1247 96),Z5068,(R (R Z7674 u21 21) u85 85),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5507,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2832,Z6276,Z2832,Z2832⟩⟩,⟨⟨Z616,Z4751,(R Z7161 u123 123),Z616⟩,⟨(R u32 Z1521 32),Z5161,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z5691,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3147 125),(R (R Z6474 u21 21) u85 85),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z774,Z4885,Z7325,Z774⟩,⟨(R u96 Z1655 96),Z5261,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z5836,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z6742,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z190,Z3658,(R Z6926 u70 70),Z190⟩,⟨Z1114,Z4999,Z7535,Z1114⟩,⟨Z1958,Z5388,Z1958,Z1958⟩,⟨Z2679,Z6102,Z2679,Z2679⟩⟩,⟨⟨(R Z480 u9 9),Z3878,(R (R Z7070 u21 21) u85 85),(R Z480 u9 9)⟩,⟨(R u89 Z1341 89),Z5087,Z7771,(R u89 Z1341 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5551,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2867,Z6334,Z2867,Z2867⟩⟩,⟨⟨Z653,Z4775,(R Z7205 u98 98),Z653⟩,⟨(R u96 Z1559 96),Z5182,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z5720,Z2313,Z2313⟩,⟨Z3228,Z6572,Z3228,Z3228⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4915,Z7364,(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5281,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z5869,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,(R Z6777 u123 123),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3441,Z6784,(R u65 Z20 65)⟩,⟨Z923,Z4921,(R (R Z7399 u21 21) u85 85),Z923⟩,⟨Z1798,Z5289,Z1798,Z1798⟩,⟨(R u48 Z2468 48),Z5883,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R Z6941 u70 70),(R u65 Z233 65)⟩,⟨Z1139,Z5006,(R Z7544 u123 123),Z1139⟩,⟨(R (R Z1975 u70 70) u98 98),Z5395,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6112,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z498,Z3883,Z7078,Z498⟩,⟨Z1360,Z5097,Z7797,Z1360⟩,⟨Z2151,Z5561,Z2151,Z2151⟩,⟨Z2879,Z6352,Z2879,Z2879⟩⟩,⟨⟨Z664,Z4789,Z7211,Z664⟩,⟨(R u32 Z1574 32),Z5188,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z5743,Z2328,Z2328⟩,⟨(R u125 Z3251 125),Z6578,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R (R Z6819 u21 21) u85 85) u98 98),(R u1 Z45 1)⟩,⟨Z969,Z4938,(R (R Z7430 u21 21) u85 85),Z969⟩,⟨Z1828,Z5318,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z5977,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3733,(R (R (R Z6973 u21 21) u70 70) u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨Z1192,Z5033,Z7600,Z1192⟩,⟨Z2013,Z5430,Z2013,Z2013⟩,⟨Z2777,Z6170,Z2777,Z2777⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4236,Z7102,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5128,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z5586,Z2202,Z2202⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6412 u98 98),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z694,Z4820,(R Z7249 u98 98),Z694⟩,⟨(R u96 Z1605 96),Z5206,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z5776,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R Z6648 u123 123),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3542,Z6865,Z141⟩,⟨Z999,Z4957,(R (R Z7489 u21 21) u85 85),Z999⟩,⟨Z1871,Z5346,Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R Z6034 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,Z3816,(R Z7010 u70 70),Z348⟩,⟨(R u32 Z1219 32),Z5057,(R (R (R Z7658 u21 21) u85 85) u123 123),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5486,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6238,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z567,Z4732,Z7139,Z567⟩,⟨Z1466,Z5147,Z1466,Z1466⟩,⟨(R Z2239 u123 123),Z5670,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3075 u58 58),(R (R Z6461 u21 21) u85 85),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z741,Z4864,(R Z7310 u98 98),Z741⟩,⟨(R u96 Z1644 96),Z5242,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z5814,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,(R Z6726 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z178,Z3633,(R Z6904 u70 70),Z178⟩,⟨Z1031,Z4981,(R (R (R Z7510 u21 21) u85 85) u123 123),Z1031⟩,⟨Z1924,Z5368,Z1924,Z1924⟩,⟨Z2662,(R Z6070 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z389,Z3861,Z7045,Z389⟩,⟨Z1307,Z5074,(R Z7734 u98 98),Z1307⟩,⟨(R u112 Z2074 112),Z5528,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2837,Z6298,Z2837,Z2837⟩⟩,⟨⟨Z628,Z4760,(R (R Z7176 u21 21) u85 85),Z628⟩,⟨(R u32 Z1532 32),Z5166,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z5697,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4900,(R (R Z7334 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2431 112),Z5843,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,(R (R Z6752 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R Z6796 u98 98),(R u65 Z30 65)⟩,⟨(R Z932 u81 81),Z4925,Z7406,(R Z932 u81 81)⟩,⟨Z1808,Z5293,Z1808,Z1808⟩,⟨(R u112 Z2473 112),Z5922,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z262,Z3675,(R (R Z6949 u70 70) u98 98),Z262⟩,⟨(R (R Z1145 u70 70) u85 85),Z5014,(R Z7555 u123 123),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1988,Z5401,Z1988,Z1988⟩,⟨Z2748,(R (R Z6122 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z504,Z3976,(R Z7085 u98 98),Z504⟩,⟨(R Z1381 u25 25),Z5106,Z7804,(R Z1381 u25 25)⟩,⟨(R Z2161 u58 58),Z5565,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2890,(R Z6363 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R Z669 u73 73),Z4793,Z7218,(R Z669 u73 73)⟩,⟨(R u32 Z1578 32),Z5194,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2333 125),Z5749,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3264,(R Z6594 u123 123),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3503,(R (R Z6823 u21 21) u85 85),(R (R Z87 u70 70) u98 98)⟩,⟨Z979,Z4942,(R Z7447 u98 98),Z979⟩,⟨Z1850,Z5330,Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z5992 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3759,(R (R (R Z6977 u21 21) u70 70) u85 85),Z328⟩,⟨(R Z1197 u85 85),Z5038,(R (R (R Z7643 u21 21) u85 85) u98 98),(R Z1197 u85 85)⟩,⟨Z2017,Z5455,Z2017,Z2017⟩,⟨Z2782,Z6182,Z2782,Z2782⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4408,(R (R Z7110 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5133,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2207,Z5611,Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z6426,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z704,Z4839,Z7258,Z704⟩,⟨(R u32 Z1627 32),Z5213,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z5787,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,Z6676,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3572,(R Z6885 u70 70),Z158⟩,⟨Z1014,Z4968,Z7494,Z1014⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5353,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),(R Z6042 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z352,Z3825,(R Z7017 u70 70),Z352⟩,⟨(R u96 Z1235 96),Z5061,(R (R Z7663 u21 21) u85 85),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5497,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,Z6258,Z2821,Z2821⟩⟩,⟨⟨Z590,Z4737,Z7147,Z590⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5151,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2243 48),Z5679,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3093 122),(R (R Z6466 u21 21) u85 85),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z749,Z4874,Z7314,Z749⟩,⟨(R u96 Z1648 96),Z5253,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z5824,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z182,Z3642,(R Z6912 u70 70),Z182⟩,⟨Z1039,Z4992,(R Z7525 u98 98),Z1039⟩,⟨Z1936,Z5376,Z1936,Z1936⟩,⟨Z2671,(R Z6075 u70 70),Z2671,Z2671⟩⟩,⟨⟨(R Z405 u70 70),Z3866,Z7054,(R Z405 u70 70)⟩,⟨(R Z1333 u58 58),Z5078,(R Z7749 u98 98),(R Z1333 u58 58)⟩,⟨(R u57 Z2086 57),Z5543,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2843,(R (R Z6304 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R Z642 u5 5),Z4764,Z7182,(R Z642 u5 5)⟩,⟨(R u96 Z1546 96),Z5172,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z5706,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z6536 u98 98),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4907,(R (R Z7338 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u33 33),Z5271,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2435 112),Z5857,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,Z6760,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,Z6800,(R u1 Z37 1)⟩,⟨Z941,Z4929,(R Z7413 u98 98),Z941⟩,⟨Z1814,Z5303,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z5958,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3706,(R Z6955 u70 70),(R Z269 u5 5)⟩,⟨Z1154,Z5018,(R (R Z7571 u21 21) u85 85),Z1154⟩,⟨Z1996,Z5406,Z1996,Z1996⟩,⟨(R (R Z2755 u50 50) u53 53),Z6142,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z4068,Z7089,(R Z508 u73 73)⟩,⟨(R u89 Z1398 89),Z5110,Z7819,(R u89 Z1398 89)⟩,⟨(R u122 Z2168 122),Z5573,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2984 122),Z6380,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z677,Z4803,(R (R (R Z7228 u21 21) u85 85) u98 98),Z677⟩,⟨(R u32 Z1582 32),Z5198,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 Z2338 125),Z5764,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6610,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R Z6840 u98 98),(R u65 Z118 65)⟩,⟨(R Z985 u81 81),Z4946,Z7454,(R Z985 u81 81)⟩,⟨Z1854,Z5336,Z1854,Z1854⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6005,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z333,Z3763,(R (R Z6994 u70 70) u98 98),Z333⟩,⟨Z1201,Z5044,(R (R (R Z7647 u21 21) u85 85) u98 98),Z1201⟩,⟨Z2022,Z5474,Z2022,Z2022⟩,⟨Z2786,(R (R Z6188 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨Z555,Z4536,(R (R Z7114 u21 21) u85 85),Z555⟩,⟨(R u96 Z1445 96),Z5138,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z5649,Z2217,Z2217⟩,⟨Z3006,(R Z6442 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z723 u70 70),Z4847,(R Z7281 u123 123),(R Z723 u70 70)⟩,⟨(R u32 Z1632 32),Z5225,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z5798,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,(R Z6714 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3614,(R (R Z6891 u70 70) u98 98),(R Z163 u3 3)⟩,⟨Z1018,Z4972,(R Z7499 u123 123),Z1018⟩,⟨Z1906,Z5358,Z1906,Z1906⟩,⟨Z2646,(R Z6052 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z357,Z3829,(R (R Z7025 u70 70) u123 123),Z357⟩,⟨(R u96 Z1242 96),Z5065,(R (R Z7669 u21 21) u85 85),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5503,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2829,Z6268,Z2829,Z2829⟩⟩,⟨⟨Z612,Z4745,(R Z7156 u123 123),Z612⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5155,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u48 Z2253 48),Z5685,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3139 125),(R (R Z6470 u21 21) u85 85),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z771,Z4880,(R Z7322 u98 98),Z771⟩,⟨(R u96 Z1652 96),Z5258,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z5832,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3382,Z6739,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z187,Z3651,(R (R Z6922 u70 70) u98 98),Z187⟩,⟨Z1107,Z4996,Z7532,Z1107⟩,⟨Z1946,Z5380,Z1946,Z1946⟩,⟨Z2675,(R Z6084 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z472,Z3875,Z7060,Z472⟩,⟨(R u89 Z1338 89),Z5083,(R (R Z7764 u98 98) u123 123),(R u89 Z1338 89)⟩,⟨Z2110,Z5547,Z2110,Z2110⟩,⟨Z2864,Z6326,Z2864,Z2864⟩⟩,⟨⟨Z647,Z4769,Z7197,Z647⟩,⟨(R u96 Z1556 96),Z5178,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z5712,Z2295,Z2295⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z6552 u98 98),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨(R Z904 u17 17),Z4912,(R Z7355 u98 98),(R Z904 u17 17)⟩,⟨Z1765,Z5275,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z5862,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,Z6770,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3488,Z6809,(R u1 Z41 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4933,(R (R Z7426 u21 21) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5308,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z5966,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z308,Z3712,(R Z6962 u70 70),Z308⟩,⟨Z1173,Z5029,(R Z7588 u98 98),Z1173⟩,⟨Z2004,Z5416,Z2004,Z2004⟩,⟨Z2764,Z6148,Z2764,Z2764⟩⟩,⟨⟨Z518,Z4128,(R Z7097 u98 98),Z518⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨(R Z2184 u98 98),Z5581,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u122 Z2990 122),(R Z6396 u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z688,Z4816,(R (R Z7232 u21 21) u85 85),Z688⟩,⟨(R u96 Z1601 96),Z5202,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,Z5770,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6630,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3530,Z6849,(R u65 Z128 65)⟩,⟨Z990,Z4950,Z7470,Z990⟩,⟨(R Z1867 u98 98),Z5340,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6022 u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z344,Z3799,(R Z7001 u70 70),Z344⟩,⟨(R u32 Z1210 32),Z5052,(R (R Z7653 u21 21) u85 85),(R u32 Z1210 32)⟩,⟨Z2027,Z5478,Z2027,Z2027⟩,⟨Z2797,Z6210,Z2797,Z2797⟩⟩,⟨⟨(R Z561 u73 73),Z4624,(R Z7132 u98 98),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5143,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z5666,Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z737,Z4859,(R Z7297 u98 98),Z737⟩,⟨(R u32 Z1639 32),Z5233,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),Z5809,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R (R Z6721 u70 70) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z173,Z3618,(R Z6895 u70 70),Z173⟩,⟨Z1023,Z4976,(R (R Z7505 u21 21) u85 85),Z1023⟩,⟨Z1919,Z5362,Z1919,Z1919⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6062 u70 70) u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3854,Z7039,Z377⟩,⟨(R u89 Z1281 89),Z5069,(R (R (R Z7676 u21 21) u85 85) u123 123),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z5508,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2833,Z6280,Z2833,Z2833⟩⟩,⟨⟨Z617,Z4752,Z7163,Z617⟩,⟨(R u32 Z1522 32),Z5162,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z5692,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 Z3151 125),(R (R Z6476 u21 21) u85 85),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z775,Z4887,Z7326,Z775⟩,⟨(R u96 Z1656 96),Z5262,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z5837,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z6743,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z191,Z3660,(R Z6927 u70 70),Z191⟩,⟨Z1115,Z5000,(R Z7537 u123 123),Z1115⟩,⟨(R Z1971 u98 98),Z5390,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2680,Z6104,Z2680,Z2680⟩⟩,⟨⟨(R Z481 u9 9),Z3879,(R Z7072 u98 98),(R Z481 u9 9)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5088,(R Z7774 u123 123),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5555,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2869,Z6336,Z2869,Z2869⟩⟩,⟨⟨Z654,Z4777,Z7206,Z654⟩,⟨(R u96 Z1560 96),Z5183,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2318 u61 61),Z5721,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3229,Z6573,Z3229,Z3229⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4916,Z7370,(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5283,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z5870,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3434,Z6779,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3443,Z6786,(R u65 Z23 65)⟩,⟨Z926,Z4922,(R Z7401 u98 98),Z926⟩,⟨Z1799,Z5290,Z1799,Z1799⟩,⟨(R u48 Z2469 48),Z5887,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3670,(R (R Z6944 u70 70) u123 123),(R u65 Z238 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5007,Z7546,(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5396,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u113 Z2719 113),Z6116,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z3884,(R Z7080 u123 123),Z500⟩,⟨Z1377,Z5101,Z7798,Z1377⟩,⟨Z2154,Z5562,Z2154,Z2154⟩,⟨Z2882,(R (R Z6353 u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨(R Z665 u73 73),Z4790,(R Z7213 u123 123),(R Z665 u73 73)⟩,⟨(R u32 Z1575 32),Z5189,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2329 125),Z5744,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u125 Z3252 125),Z6580,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R (R Z6820 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z970,Z4939,(R (R (R Z7432 u21 21) u85 85) u123 123),Z970⟩,⟨Z1834,Z5323,Z1834,Z1834⟩,⟨(R u112 Z2487 112),(R (R Z5981 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3738,(R (R (R Z6974 u21 21) u70 70) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨Z1193,Z5034,Z7601,Z1193⟩,⟨Z2014,Z5433,Z2014,Z2014⟩,⟨Z2779,Z6174,Z2779,Z2779⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4292,Z7103,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5130,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z5597,Z2203,Z2203⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6418,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z695,Z4821,(R Z7250 u98 98),Z695⟩,⟨(R u96 Z1606 96),Z5208,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z5777,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z6656,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,Z3564,Z6870,Z152⟩,⟨Z1003,Z4960,(R Z7491 u98 98),Z1003⟩,⟨(R (R Z1892 u33 33) u53 53),Z5347,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2605 113),(R Z6036 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z349,Z3821,(R Z7011 u70 70),Z349⟩,⟨(R u32 Z1221 32),Z5058,(R (R Z7660 u21 21) u85 85),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5487,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,(R (R Z6245 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z568,Z4733,(R Z7143 u123 123),Z568⟩,⟨(R (R (R Z1488 u21 21) u25 25) u61 61),Z5148,(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z1488 u21 21) u25 25) u61 61)⟩,⟨(R Z2240 u123 123),Z5671,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3077,(R (R Z6462 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z742,Z4865,Z7311,Z742⟩,⟨(R u96 Z1645 96),Z5248,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z5816,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3353,(R Z6727 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z179,Z3635,(R (R (R Z6905 u21 21) u70 70) u85 85),Z179⟩,⟨Z1034,Z4983,(R Z7522 u98 98),Z1034⟩,⟨Z1930,Z5373,Z1930,Z1930⟩,⟨Z2663,(R Z6072 u70 70),Z2663,Z2663⟩⟩,⟨⟨Z398,Z3862,Z7047,Z398⟩,⟨Z1321,Z5075,(R Z7737 u98 98),Z1321⟩,⟨(R u112 Z2076 112),Z5529,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2838,Z6300,Z2838,Z2838⟩⟩,⟨⟨Z634,Z4761,(R Z7178 u98 98),Z634⟩,⟨(R u32 Z1533 32),Z5167,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z5702,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4903,(R (R Z7335 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2432 112),Z5848,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3413,(R Z6754 u98 98),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3452,Z6797,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z933 u81 81),Z4926,Z7407,(R Z933 u81 81)⟩,⟨Z1809,Z5294,Z1809,Z1809⟩,⟨(R u112 Z2474 112),Z5934,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z263,Z3677,(R Z6951 u70 70),Z263⟩,⟨(R (R Z1146 u70 70) u85 85),Z5015,(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1989,Z5402,Z1989,Z1989⟩,⟨Z2749,(R (R Z6124 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z505,Z4044,Z7086,Z505⟩,⟨(R u89 Z1388 89),Z5107,(R Z7806 u123 123),(R u89 Z1388 89)⟩,⟨(R Z2162 u58 58),Z5566,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2891,(R Z6364 u98 98),Z2891,Z2891⟩⟩,⟨⟨(R Z670 u73 73),Z4795,Z7221,(R Z670 u73 73)⟩,⟨(R u32 Z1579 32),Z5195,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z5757,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6604,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z6824 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z980,Z4943,(R Z7448 u98 98),Z980⟩,⟨Z1851,Z5332,Z1851,Z1851⟩,⟨(R u113 Z2511 113),Z5994,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3760,(R (R (R Z6978 u21 21) u70 70) u85 85),Z329⟩,⟨(R Z1198 u85 85),Z5041,(R (R (R Z7644 u21 21) u85 85) u98 98),(R Z1198 u85 85)⟩,⟨Z2019,Z5459,Z2019,Z2019⟩,⟨Z2783,Z6184,Z2783,Z2783⟩⟩,⟨⟨Z544,Z4492,(R (R Z7111 u21 21) u85 85),Z544⟩,⟨(R u32 Z1432 32),Z5134,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z5612,Z2208,Z2208⟩,⟨(R u57 Z3002 57),Z6428,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z719 u70 70),Z4842,Z7265,(R Z719 u70 70)⟩,⟨(R u32 Z1628 32),Z5217,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z5788,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,(R Z6684 u123 123),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R Z6887 u70 70),Z159⟩,⟨Z1015,Z4969,Z7495,Z1015⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5355,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2626 u123 123),(R Z6046 u70 70),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z353,Z3826,(R Z7018 u70 70),Z353⟩,⟨(R u96 Z1236 96),Z5062,(R (R (R Z7665 u21 21) u85 85) u123 123),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5499,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2822,Z6260,Z2822,Z2822⟩⟩,⟨⟨Z591,Z4741,(R Z7150 u123 123),Z591⟩,⟨(R u125 Z1502 125),Z5152,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2247 48),Z5681,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3103 u123 123),(R (R Z6467 u21 21) u85 85),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z761,Z4876,Z7315,Z761⟩,⟨(R u96 Z1649 96),Z5254,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z5825,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z184,Z3644,(R (R Z6915 u70 70) u123 123),Z184⟩,⟨Z1040,Z4993,(R Z7527 u98 98),Z1040⟩,⟨Z1937,Z5377,Z1937,Z1937⟩,⟨Z2672,(R Z6076 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z459,Z3868,Z7055,Z459⟩,⟨(R u89 Z1335 89),Z5080,(R Z7750 u98 98),(R u89 Z1335 89)⟩,⟨(R u57 Z2089 57),Z5544,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2846,Z6314,Z2846,Z2846⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4766,(R Z7186 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5173,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z5707,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6540 u98 98),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4909,(R (R Z7339 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5272,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z5858,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3422,(R Z6762 u123 123),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3462,(R Z6804 u123 123),(R u1 Z38 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z4930,(R Z7421 u123 123),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z5304,Z1815,Z1815⟩,⟨(R u112 Z2478 112),Z5960,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3707,(R (R Z6957 u70 70) u123 123),(R Z270 u5 5)⟩,⟨Z1165,Z5019,(R (R Z7572 u21 21) u85 85),Z1165⟩,⟨Z1999,Z5407,Z1999,Z1999⟩,⟨(R (R Z2756 u50 50) u53 53),Z6145,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z509 u73 73),Z4084,Z7090,(R Z509 u73 73)⟩,⟨(R u89 Z1400 89),Z5111,(R Z7825 u123 123),(R u89 Z1400 89)⟩,⟨Z2169,Z5574,Z2169,Z2169⟩,⟨(R u122 Z2985 122),Z6384,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z678,Z4804,(R (R Z7229 u21 21) u85 85),Z678⟩,⟨Z1598,Z5199,Z1598,Z1598⟩,⟨Z2339,Z5765,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6612,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3514,(R Z6841 u98 98),(R u65 Z125 65)⟩,⟨(R Z986 u81 81),Z4947,Z7455,(R Z986 u81 81)⟩,⟨Z1863,Z5337,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z336,Z3764,(R (R Z6995 u70 70) u98 98),Z336⟩,⟨(R u32 Z1203 32),Z5045,(R (R (R Z7648 u21 21) u85 85) u98 98),(R u32 Z1203 32)⟩,⟨Z2024,Z5475,Z2024,Z2024⟩,⟨Z2787,(R Z6196 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z557,Z4564,(R (R (R Z7116 u21 21) u85 85) u123 123),Z557⟩,⟨(R u96 Z1446 96),Z5139,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z5652,Z2219,Z2219⟩,⟨Z3009,(R Z6444 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z724,Z4848,(R Z7285 u123 123),Z724⟩,⟨(R u32 Z1635 32),Z5227,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2376 112),Z5800,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,(R Z6717 u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3615,(R Z6892 u70 70),(R Z164 u3 3)⟩,⟨Z1019,Z4973,(R (R (R Z7502 u21 21) u85 85) u98 98),Z1019⟩,⟨Z1907,Z5359,Z1907,Z1907⟩,⟨Z2647,(R (R (R Z6053 u21 21) u70 70) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z359,Z3830,(R Z7027 u70 70),Z359⟩,⟨(R u96 Z1244 96),Z5066,(R (R (R Z7671 u21 21) u85 85) u123 123),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5505,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2830,Z6270,Z2830,Z2830⟩⟩,⟨⟨Z613,Z4747,Z7158,Z613⟩,⟨Z1519,Z5156,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z5687,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3140 125),(R (R Z6472 u21 21) u85 85),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z772,Z4881,Z7323,Z772⟩,⟨(R u96 Z1653 96),Z5259,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z5833,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,Z6740,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z188,Z3652,(R Z6924 u70 70),Z188⟩,⟨Z1112,Z4997,Z7533,Z1112⟩,⟨Z1950,Z5381,Z1950,Z1950⟩,⟨Z2676,(R (R Z6094 u70 70) u123 123),Z2676,Z2676⟩⟩,⟨⟨Z475,Z3876,Z7061,Z475⟩,⟨(R u89 Z1339 89),Z5085,Z7769,(R u89 Z1339 89)⟩,⟨(R Z2130 u121 121),Z5548,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2865,Z6328,Z2865,Z2865⟩⟩,⟨⟨Z648,Z4773,Z7202,Z648⟩,⟨(R u96 Z1557 96),Z5179,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2304,Z5713,Z2304,Z2304⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z6556 u98 98),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4913,(R (R Z7360 u98 98) u123 123),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z5277,Z1770,Z1770⟩,⟨(R u48 Z2458 48),Z5864,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,Z6772,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3489,Z6812,(R u1 Z42 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4934,(R (R Z7427 u21 21) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5309,Z1820,Z1820⟩,⟨(R u112 Z2482 112),Z5968,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3713,(R Z6965 u70 70),Z309⟩,⟨Z1180,Z5030,(R Z7591 u98 98),Z1180⟩,⟨Z2006,Z5417,Z2006,Z2006⟩,⟨Z2770,Z6156,Z2770,Z2770⟩⟩,⟨⟨Z519,Z4148,Z7098,Z519⟩,⟨(R u32 Z1414 32),Z5117,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z5582,Z2189,Z2189⟩,⟨(R u122 Z2991 122),(R (R Z6401 u21 21) u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z689,Z4817,(R (R Z7233 u21 21) u85 85),Z689⟩,⟨(R u96 Z1602 96),Z5203,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z5771,Z2348,Z2348⟩,⟨Z3317,Z6632,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z6856,(R u65 Z129 65)⟩,⟨Z991,Z4951,Z7474,Z991⟩,⟨(R Z1868 u98 98),Z5342,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2555 113),(R Z6024 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z345,Z3800,(R Z7002 u70 70),Z345⟩,⟨(R u32 Z1215 32),Z5053,(R (R Z7654 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨Z2028,Z5480,Z2028,Z2028⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨(R Z562 u73 73),Z4632,(R Z7133 u98 98),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5144,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u123 123),Z5667,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3018,(R (R Z6457 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z738,Z4860,Z7301,Z738⟩,⟨(R u32 Z1640 32),Z5234,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),Z5811,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R Z6722 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z174,Z3619,(R Z6896 u70 70),Z174⟩,⟨Z1024,Z4977,(R (R Z7506 u21 21) u85 85),Z1024⟩,⟨Z1920,Z5363,Z1920,Z1920⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6064 u70 70) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3858,Z7040,Z378⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5070,(R (R Z7678 u21 21) u85 85),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z5511,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2834,(R Z6286 u123 123),Z2834,Z2834⟩⟩,⟨⟨Z618,Z4754,(R Z7168 u123 123),Z618⟩,⟨(R u32 Z1523 32),Z5163,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z5694,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R (R Z6477 u21 21) u85 85),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z777,Z4888,Z7327,Z777⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z5839,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z6748,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z192,Z3661,(R Z6932 u70 70),Z192⟩,⟨(R Z1116 u21 21),Z5001,Z7539,(R Z1116 u21 21)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5391,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u113 Z2708 113),Z6106,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u9 9),Z3880,Z7073,(R Z483 u9 9)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5092,Z7777,(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨Z2870,(R Z6342 u123 123),Z2870,Z2870⟩⟩,⟨⟨Z658,Z4778,Z7207,Z658⟩,⟨(R u96 Z1561 96),Z5184,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2319 u61 61),Z5723,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3234 u61 61),Z6574,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z920,Z4917,Z7371,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5285,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5871,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,Z6780,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33272 ok33272)
