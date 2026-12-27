import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s35566 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3506479) (lf 9076491721079005593622) (lf 2113546)) (node (lf 3959808045) (lf 7379535385880762466334) (lf 3959808045) (lf 3959808045)) (node (lf 7969930299079227113608) (lf 1157533965952270358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 6124958620587021942796) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 13557252122) (lf 9961448981879765196810)) (node (lf 64324987412501) (lf 7379535393577343860780) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 141304022745126) (lf 16174948557) (lf 16174948557)) (node (lf 16309182643) (lf 108861046964236) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054144109948558278664) (lf 7895981161854204739600) (lf 1126007670122774566) (lf 84628054144109948558278664)) (node (lf 4094124083) (lf 9371864833728054919240) (lf 4094124083) (lf 4094124083)) (node (lf 135804116066455) (lf 1099005863232700520) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 90169483231246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627843072142) (lf 9297870667660967264284) (lf 9003056050843736145988) (lf 8191210140627843072142)) (node (lf 1564849) (lf 111061480079372) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9076473698983914684424) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 882795691481792532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 909834886935248918) (lf 40134926082057)) (node (lf 103365905588388) (lf 8043735266125826129950) (lf 103365905588388) (lf 103365905588388)) (node (lf 12249052440094493409292) (lf 882794047985975322) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803303) (lf 945832893064839180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9346855575561) (lf 3277175) (lf 909824992269975588) (lf 9346855575561)) (node (lf 31339772796967) (lf 9150404811357684154414) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538430163) (lf 137450900168754) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028021) (lf 9003056020057410568204) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673615371) (lf 9372026932528314974224) (lf 135251071254566) (lf 32437673615371)) (node (lf 4094124077) (lf 9298276023513268551766) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 2048129) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 97866064740366) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 6863008536317934354460) (lf 115462009143366) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 882783596853862414) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 909818393321062408) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 111062620192788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106507) (lf 3539273) (lf 8560235088593331830806) (lf 106507)) (node (lf 3288702993) (lf 7896026211044618059816) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 747687708901818404) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150634525732254580904) (lf 7305604284502109274124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 8560181053094384680996) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 7822320306140008218676) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470319301) (lf 1157552660871446598) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 1044913185855012878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944730714125) (lf 6715371531134182948888) (lf 9002902918560800620594) (lf 15944730714125)) (node (lf 12684992669) (lf 725164211529007112) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287955625000986) (lf 7748263089678137262088) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14093889002893308837950) (lf 13557153806) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 11745435815) (lf 9371864809538799108124) (lf 137453047988306) (lf 11745435815)) (node (lf 179226167279687) (lf 137449759162382) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 9002893888271801679880) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 1044943972181000212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552868493) (lf 3359063) (lf 9076545766473557393434) (lf 112711552868493)) (node (lf 32439284441139) (lf 6641611587432091074604) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 1157533967026012198) (lf 1712209) (lf 1712209)) (node (lf 1657395039200673840) (lf 8560090967907697573900) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 1252047979033067543) (lf 6641530507245635469328) (lf 127554355527716) (lf 1252047979033067543)) (node (lf 3825639449) (lf 9150548930943806783542) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 2105546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957968363702) (lf 6125012664882062114830) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 34636696870927) (lf 7822347312344609701912) (lf 909835989533900868) (lf 34636696870927)) (node (lf 17114325179) (lf 1098966828892192776) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 1125977981295116296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 1126034056791621646) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824421) (lf 7527046288075924013086) (lf 135254024044626) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 127554154201108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 9076743914961557405704) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 1099005860212703252) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1630345) (lf 3309875) (lf 909817294748942358) (lf 1630345)) (node (lf 483373) (lf 7896044219945569435678) (lf 483373) (lf 483373)) (node (lf 8560262142083443753096) (lf 10805755926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892519) (lf 909805199449767948) (lf 1892519) (lf 1892519))) (node (node (lf 10671497359) (lf 3408241) (lf 9076843004048964386842) (lf 10671497359)) (node (lf 101716973740197) (lf 8043681230626878980140) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 111062620192801) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 945866981818122252) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 828750302635278472) (lf 7379481334988652527632) (lf 1126008769634418726) (lf 828750302635278472)) (node (lf 3959840795) (lf 9372062992111659581512) (lf 3959840795) (lf 3959840795)) (node (lf 9076770979996205891734) (lf 1108013060339974248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140467) (lf 6567788565847425204238) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270361) (lf 6862945485923151052828) (lf 135253084520516) (lf 270361)) (node (lf 1548465) (lf 17248124940) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 84671522357256) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 1044925280483049492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188989886728962057) (lf 3195205) (lf 9002893895968383074326) (lf 1188989886728962057)) (node (lf 846773498580074636) (lf 9298140884738121613342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 111061480194074) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 137448348876812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3408249) (lf 9002812838871671652388) (lf 44531361882121)) (node (lf 34638307680295) (lf 9150485876150976970798) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 13154656324) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 135249326424076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10404224882845128286218) (lf 6862891440528599253016) (lf 1126035157913878566) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 88520216551438) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 137455328985121) (lf 16711885015) (lf 16711885015)) (node (lf 1711438235534327868) (lf 8560172033800502018062) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 98967590600869) (lf 7379535384781250838556) (lf 127556637229126) (lf 98967590600869)) (node (lf 117111747322053) (lf 891801246435426318) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 7305712368694143107080) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 1107983372787269652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3539277) (lf 9076843001849941131286) (lf 1155085)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 1044925284308811812) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 9076491715581447454732) (lf 17114734799) (lf 17114734799))) (node (node (lf 46732801187861) (lf 3408255) (lf 1126008769500200996) (lf 46732801187861)) (node (lf 135801968418983) (lf 9372026952319524274228) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098997070630109380) (lf 1098987171535028294) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1684415537855774774) (lf 137448483094542) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069837) (lf 7527046284777389129752) (lf 13557448754) (lf 51129237069837)) (node (lf 4228341807) (lf 882794046778015752) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1125976881783472136) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783935) (lf 8560235084195285319694) (lf 17114783935) (lf 17114783935))) (node (node (lf 1035927981531660455) (lf 9298140883638609985564) (lf 137454524383336) (lf 1035927981531660455)) (node (lf 14430052551) (lf 84671052595220) (lf 14430052551) (lf 14430052551)) (node (lf 1827037) (lf 7748524298456525225992) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 137452241600532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112161730035853) (lf 3391835) (lf 9002812833374113513498) (lf 112161730035853)) (node (lf 102816619602099) (lf 6862999537914772619308) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 1157540564095877158) (lf 5436465169) (lf 5436465169)) (node (lf 16175145137) (lf 1125997772773146636) (lf 16175145137) (lf 16175145137))) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 16778559524) (lf 118208171548823)) (node (lf 8120639513) (lf 9372062982216054931510) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1044950573076250706) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 7748326143371455447054) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52228882882575) (lf 6346391615862070296604) (lf 1126008771647684676) (lf 52228882882575)) (node (lf 12819226783) (lf 1157503178955145228) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 882780298318872584) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 945838390622994452) (lf 3252619) (lf 3252619))) (node (node (lf 97318121808009) (lf 6862972508620426952734) (lf 1126035160866668626) (lf 97318121808009)) (node (lf 128106595147973) (lf 134151224066068) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 9076842994153359736840) (lf 1990885) (lf 1990885)) (node (lf 3408169) (lf 16509747220) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1368215) (lf 3522871) (lf 9076536757075279380502) (lf 1368215)) (node (lf 483339) (lf 9297996769550045495326) (lf 483339) (lf 483339)) (node (lf 13826097355) (lf 1157560354231730198) (lf 13826097355) (lf 13826097355)) (node (lf 1908841) (lf 9002650696090946486284) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3506545) (lf 16778477594) (lf 113810124972175)) (node (lf 134702859460773) (lf 8043708252224643252268) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823237144659) (lf 1157540564901183538) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 1107996568403755020) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454280) (lf 7896026197850478526480) (lf 1107996570148585510) (lf 972878685320454280)) (node (lf 138001528610995) (lf 9372026965513663807564) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 137454523785320) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857179) (lf 91268994875406) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319065) (lf 8043555121041219354652) (lf 1126035159927144516) (lf 1319065)) (node (lf 1515681) (lf 88520215658510) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 6567779555349635563528) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 882796790993436692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490266249) (lf 3162439) (lf 108861718052886) (lf 13490266249)) (node (lf 11879702695) (lf 7379481348182792060968) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769924) (lf 1044923634571608090) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108474212521) (lf 909809597496344588) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 7748515306650433257508) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 9371909855430677545006) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 1157560357318737988) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513076) (lf 675618010907705358) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 102815008792731) (lf 6198817661073102192664) (lf 8560172053591711318066) (lf 102815008792731)) (node (lf 8389107741) (lf 725156514947497992) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 141304023400566) (lf 14564368537) (lf 14564368537)) (node (lf 139104664395965) (lf 1126007668512161806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 134153707094086) (lf 1368103)) (node (lf 116561924391109) (lf 945844441963970574) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 97865662087176) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 945863679390810132) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3195219) (lf 9076897045045469675542) (lf 42333143965709)) (node (lf 16174686383) (lf 8043681228427855724584) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 1107975676944629796) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114652847) (lf 7748371178268217606156) (lf 17114652847) (lf 17114652847))) (node (node (lf 1243039680132513813) (lf 3539327) (lf 1098989370759610404) (lf 1243039680132513813)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254355) (lf 1157560357452955718) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672215) (lf 7231799294908138962958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736230924) (lf 7822230218754297856024) (lf 8560235103986494619698) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 111061480046600) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 6567680476157833232392) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 1126015365093670926) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 6715371534432717832222) (lf 1108019662308687988) (lf 22542605918217)) (node (lf 44535120453701) (lf 141298384551956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 1044946173352017928) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 135253487173652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 43431850270731) (lf 3375457) (lf 9002893898167406329882) (lf 43431850270731)) (node (lf 1089973376620331187) (lf 7822230229749414133804) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965257) (lf 1157552658723962918) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 8560172032700990390284) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429708439) (lf 7600770206279531741200) (lf 909824992404193318) (lf 14429708439)) (node (lf 16711622839) (lf 8043708259921224646714) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 1098993768604794962) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 9076491716680959082510) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 7379409283991684235292) (lf 1107996572161851460) (lf 86441664369572614550765582)) (node (lf 516145) (lf 725164211797442572) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 1044909887320129544) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 1107967979624251412) (lf 3318163) (lf 3318163))) (node (node (lf 128104447385737) (lf 6862999530218191224862) (lf 9076897090125446414440) (lf 128104447385737)) (node (lf 128106595147913) (lf 16778534932) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 16778330120) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 137455463219220) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1122313) (lf 3375425) (lf 91269531746326) (lf 1122313)) (node (lf 3020201997) (lf 8043681222930297585694) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 747686059164614682) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 801717702841499660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892968591) (lf 3309941) (lf 7231871364596804927524) (lf 13892968591)) (node (lf 1098979476296319140) (lf 9372026947921477763116) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 133605361361107) (lf 17248436274) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 9002956940865608237068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 7896107262643771342864) (lf 127554489745446) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 9150548947436481200212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 16510099574) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513274) (lf 7231925395697705566222) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1315079681447624741) (lf 6862999529118679597084) (lf 1098989373041311814) (lf 1315079681447624741)) (node (lf 2105505) (lf 738678859104550926) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 7748371176069194350600) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 11140382740) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 13557219350) (lf 110512261243017)) (node (lf 3288719401) (lf 7379508369780556333096) (lf 3288719401) (lf 3288719401)) (node (lf 44535523106831) (lf 1107974029354909722) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835670185) (lf 9002686724887965515788) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 3391869) (lf 9076680879959936892964) (lf 114908697043081)) (node (lf 101717107957927) (lf 7822239241346715402292) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 111063963017286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 882783596853755918) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952629915) (lf 7822131139562495524888) (lf 1126007670928080946) (lf 981886983952629915)) (node (lf 16980091067) (lf 88519813005320) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 6567671468958578475016) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609204125884) (lf 108861181181966) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 161631296618535) (lf 9371783744745506291740) (lf 1126034060549718086) (lf 161631296618535)) (node (lf 1630279) (lf 17248141326) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 909834885995724808) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 1107993268392067092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887797112474236461066) (lf 3342675) (lf 90170288537626) (lf 9887797112474236461066)) (node (lf 11879653521) (lf 8855401018067335692328) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 801732003941990438) (lf 14966972615) (lf 14966972615)) (node (lf 131956832059566) (lf 7231925394598193938444) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 47832447000599) (lf 7526956208386795044880) (lf 115459727441956) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9371864823832450269238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 127556906131560) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323415) (lf 8559964868217642598414) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302559) (lf 7822257240352062128152) (lf 9076843017243103920178) (lf 1302559)) (node (lf 8523341855) (lf 1044923633363648520) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 7748272096877392019464) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 134149948997646) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241161) (lf 8043537107742221467678) (lf 9003056058540317540434) (lf 57727112241161)) (node (lf 57729259986953) (lf 108862456250388) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 137452510576648) (lf 1810593) (lf 1810593)) (node (lf 3260709) (lf 1098993765584617492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 25840603750411) (lf 3490145) (lf 108861986488346) (lf 25840603750411)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1157559255793827878) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 1126007668377944076) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 8560172046994641551398) (lf 1253401)) (node (lf 12416524441) (lf 9298140900131284402234) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 137453047652434) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 7305649321597894688782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7010483411371519295630) (lf 7895918118056491204636) (lf 9002956971651933814852) (lf 7010483411371519295630)) (node (lf 1056817) (lf 801729253753634828) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 7231799291609604079624) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 1044919782924828692) (lf 3449251) (lf 3449251))) (node (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 16779214964) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 1157516373765963798) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 639588114242846732) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 7305604289999667413014) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1171593) (lf 3162419) (lf 6567779563046216957974) (lf 1171593)) (node (lf 3154485259) (lf 7527109338470707314718) (lf 3154485259) (lf 3154485259)) (node (lf 8560226109437932765320) (lf 1157540563022135318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 6567680478356856487948) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067841052682) (lf 3309929) (lf 115459056353306) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 8043618180232095678508) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 882803394304573490) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056519836713138) (lf 9002902897670079692812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210772) (lf 8043555114444149587984) (lf 909835987520634918) (lf 84628054252200188107210772)) (node (lf 33539064487963) (lf 8855401035659521736776) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 1157559260223012968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 9002749776382260445198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 9076843027138708570180) (lf 1318945)) (node (lf 1564833) (lf 945844441829752844) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 7231817306008113594376) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 891802890870751252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469110281) (lf 3522881) (lf 7748515298953851863062) (lf 1188972293469110281)) (node (lf 96768634421388) (lf 8043744273325080887326) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082885) (lf 891801247240732698) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 1044912086343385100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 3309943) (lf 7748434241857140441124) (lf 26939175854093)) (node (lf 31339772698647) (lf 8043618181331607306286) (lf 31339772698647) (lf 31339772698647)) (node (lf 133055538446547) (lf 141304022843442) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641205973) (lf 9076842996352382992396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 50029859659787) (lf 5829873772398985314328) (lf 16778575910) (lf 50029859659787)) (node (lf 4094124061) (lf 9372026973210245202010) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 2105594) (lf 8120901657) (lf 8120901657)) (node (lf 68727329235005) (lf 9002812826777043746830) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 125905692598437) (lf 7896026204447548293148) (lf 9002956972751445442630) (lf 125905692598437)) (node (lf 178125984563269) (lf 882794047180668942) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523603999) (lf 7748380183268449107976) (lf 8523603999) (lf 8523603999)) (node (lf 3293461) (lf 945853783786012692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812062219) (lf 3391821) (lf 115458787917846) (lf 1812062219)) (node (lf 7583703085) (lf 8855256902879259574312) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 801730904430362660) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579047833768) (lf 7748326142271943819276) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004497941) (lf 3539325) (lf 108862657576996) (lf 29139004497941)) (node (lf 105015642841239) (lf 9371864822732938641460) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 13288128545) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 9529622542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537051025429) (lf 7379454317788934766616) (lf 1126008770439725106) (lf 33537051025429)) (node (lf 16980091053) (lf 738678858701897736) (lf 16980091053) (lf 16980091053)) (node (lf 1558297154291458074) (lf 8559919828922833928200) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 17114816759) (lf 1098989369283215374) (lf 17114816759) (lf 17114816759))) (node (node (lf 127005875314855) (lf 8043735265026314502172) (lf 15570911336) (lf 127005875314855)) (node (lf 179226167328839) (lf 141304022548494) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 9076680864566774104072) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 13288128532) (lf 3473693) (lf 3473693)))) (node (node (node (lf 94568470151309) (lf 3424599) (lf 7305712378589747757082) (lf 94568470151309)) (node (lf 168228903354419) (lf 7600842279266732589100) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 111061815795750) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200477232) (lf 97865930522636) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1252047979033116695) (lf 6862891436130552741904) (lf 9076843009546522525732) (lf 1252047979033116695)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 103366625961301253300994070) (lf 134153975898228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372063017957968232630) (lf 6567734522651896659982) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 52228882915343) (lf 7896134288639582126104) (lf 8560181070686570725444) (lf 52228882915343)) (node (lf 12819292335) (lf 1107974028146950152) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 675614712372822024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 738672804676943892) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335525) (lf 7600833264370896437278) (lf 16778936402) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 141302814277652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 1126015364691017736) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 1108013059601661972) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1237135) (lf 3326259) (lf 7748371183765775745046) (lf 1237135)) (node (lf 368651) (lf 8043618172535514284062) (lf 368651) (lf 368651)) (node (lf 120410416455883) (lf 17248206870) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781959) (lf 7748272099076415275020) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3441009) (lf 1126027460527063066) (lf 11745239183)) (node (lf 103915996995749) (lf 8855337969871575646252) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 111062621102130) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1044946173620453388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490711134344) (lf 7895990169053459496976) (lf 1044946175365283878) (lf 972865490711134344)) (node (lf 11584834534455804051482) (lf 9371900864724097204300) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061472918) (lf 1157560359734657128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140443) (lf 7231871352502177021966) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270353) (lf 7379454319987958022172) (lf 16778821700) (lf 270353)) (node (lf 1548449) (lf 1098966829160628236) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 9002704737087451774984) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 11006148628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342585993) (lf 3260741) (lf 9076680872263355498518) (lf 11342585993)) (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 111061010227226) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388457) (lf 6051207673089068548108) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82208726765350394861289480) (lf 3424633) (lf 9076599815166644076580) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 9371864819434403758126) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 17248583748) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 16778362892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10404368998033204142090) (lf 7526974227183351070744) (lf 7305793456577180106802) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 10805583892) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 137455329353844) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498824769596) (lf 107761669537806) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125355869667493) (lf 7600896313666168111132) (lf 9003056051943247773766) (lf 125355869667493)) (node (lf 125907840344261) (lf 1157533965415399438) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 909824990390927368) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 137450899259412) (lf 3326231) (lf 3326231)))) (node (node (node (lf 15944059559947) (lf 3359055) (lf 134150485868566) (lf 15944059559947)) (node (lf 11879702701) (lf 9371783751342576058408) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 11007172644) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 1125984578633416716) (lf 17114734767) (lf 17114734767))) (node (node (lf 1243022086335823893) (lf 3441023) (lf 945866983428735012) (lf 1243022086335823893)) (node (lf 135801968418967) (lf 8043618185729653817398) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854716100) (lf 1107994367903711265) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672243) (lf 5682272792713718054926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85835946946058649289785356) (lf 7822194189957278826520) (lf 1098989371699134514) (lf 85835946946058649289785356)) (node (lf 4228341791) (lf 891801246032773128) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 639585915219591176) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 115458251046926) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 9371927859933582409756) (lf 16376217716) (lf 1384489)) (node (lf 14430101703) (lf 141297579147284) (lf 14430101703) (lf 14430101703)) (node (lf 1827033) (lf 108860778528776) (lf 1827033) (lf 1827033)) (node (lf 3408159) (lf 127556905664532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 918828892453732493) (lf 3490139) (lf 7305793443383040573466) (lf 918828892453732493)) (node (lf 133602945179827) (lf 7379508371979579588652) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 1044926379994693665) (lf 5436448841) (lf 5436448841)) (node (lf 16174948529) (lf 7305793435686459179020) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282175639) (lf 6862900443329807499280) (lf 9076897052742051069988) (lf 12282175639)) (node (lf 12416639157) (lf 9372080996614564446262) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1157552661676752978) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 8559982882616152113166) (lf 2039929) (lf 2039929))) (node (node (lf 86441664234464075638292494) (lf 6420178592157042720796) (lf 1044946177378549828) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 88520081440780) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 891787497707831304) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 1044917583901540372) (lf 3260675) (lf 3260675))) (node (node (lf 128104984289445) (lf 7379481342685233922078) (lf 134155988795496) (lf 128104984289445)) (node (lf 110514274869385) (lf 141303619682324) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 1126027459319103496) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 2048020) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1630359) (lf 3391803) (lf 1125990076862726166) (lf 1630359)) (node (lf 1342104577880981514) (lf 9371783745845017919518) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14631403723) (lf 137449759227926) (lf 14631403723) (lf 14631403723)) (node (lf 66528037642313) (lf 9076437672385918910476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 3539313) (lf 9076897047244492931098) (lf 113811198713999)) (node (lf 846777897163571364) (lf 9150539918246993887276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 185823505580115) (lf 1044932980890206258) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 137452510609420) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1269787) (lf 9371765723749927010320) (lf 137452510822438) (lf 1269787)) (node (lf 138001260109979) (lf 9372062994310682837068) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401673) (lf 141304023285864) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 9002758783581515202574) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1319057) (lf 6862972507520915324956) (lf 945866985710436422) (lf 1319057)) (node (lf 2105529) (lf 141296773791758) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 7231862342004387381256) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 111061814788116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 9076689879462610255894) (lf 92919001391241)) (node (lf 11879702671) (lf 8855220874082240544808) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 10805788698) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803273) (lf 7748308127873434304524) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 8560172045895129923620) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 9150666020136072118318) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 137452108128324) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 738668406630416398) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120407194837147) (lf 6420178589958019465240) (lf 107764085456946) (lf 120407194837147)) (node (lf 12685107381) (lf 1157502079175065608) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 5239505895649074839560) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975708) (lf 909835985910022158) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 135253218738246) (lf 30239724216359)) (node (lf 125358017413317) (lf 1044923633766301710) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587343) (lf 9076599799773481287688) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1044942872669356052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3227987) (lf 7231862351899992031258) (lf 42334217707533)) (node (lf 11879686313) (lf 9150485872852442087464) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 1157560355171254308) (lf 14966972619) (lf 14966972619)) (node (lf 17114456239) (lf 90169349013516) (lf 17114456239) (lf 17114456239))) (node (node (lf 1237015) (lf 5756068777307456864272) (lf 1107996570014367780) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855337975369133785142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 137452242346054) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672183) (lf 7305586271203111387150) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 8043591147639215128600) (lf 115460666966066) (lf 121506572230797)) (node (lf 8523341879) (lf 111059802267656) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 7231763262812585050120) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 127552879132686) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 6862945487022662680606) (lf 137455329689716) (lf 57727112241189)) (node (lf 48933166964805) (lf 97867339808788) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 13557104648) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 16778870804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 25840603766799) (lf 3408225) (lf 9076680874462378754074) (lf 25840603766799)) (node (lf 133053122248883) (lf 7896017206044386557996) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436416017) (lf 11141390374) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 7895918111459421437968) (lf 97867675353126) (lf 118209782210711)) (node (lf 12416622761) (lf 8043735281518988918842) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1157559258746617938) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 1125984578767634446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421577519247) (lf 7526983236581629083676) (lf 137452511068228) (lf 87421577519247)) (node (lf 499761) (lf 1157509776025010188) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9126969352) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 137449019981844) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289417) (lf 7822230222052832739358) (lf 1126034062831419496) (lf 128104984289417)) (node (lf 128107132035269) (lf 725164212468531222) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 9076897037348888281096) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 6051225692985136201750) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 22541666230281) (lf 3408193) (lf 909824991330451478) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 8043699237328807100446) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132458639373) (lf 801725399423000602) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621361844068098120) (lf 882782497342128140) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198828687) (lf 3342709) (lf 909818395200110628) (lf 113811198828687)) (node (lf 1098981675319574692) (lf 9298276000423524368428) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 133605361377491) (lf 1098976176418750514) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 9076743917160580661260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 32437539397643) (lf 7896125277042280857616) (lf 9003056034351061729318) (lf 32437539397643)) (node (lf 1126004373065261210) (lf 9372026969911710318676) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 17248993398) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 7305712371992677990414) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 160531650773029) (lf 7379508363183486566428) (lf 1107996572296069190) (lf 160531650773029)) (node (lf 9445588753034933305504) (lf 747686058359308302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 90169080578056) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 1098969576328445972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3424585) (lf 1098989369820086294) (lf 900812294652559497)) (node (lf 3288719377) (lf 7822230227550390878248) (lf 3288719377) (lf 3288719377)) (node (lf 52232104501263) (lf 1157560354500165658) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063176) (lf 1125982379610128396) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114910844559497) (lf 3416479) (lf 1126007669988556836) (lf 114910844559497)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 945864784204152902) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 891790796242714638) (lf 2023543) (lf 2023543))) (node (node (lf 119859250954395) (lf 7895918115857467949080) (lf 909835988325941298) (lf 119859250954395)) (node (lf 12685058221) (lf 74775447896072) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 9002902898769591320590) (lf 2089087) (lf 2089087))) (node (node (lf 161631833489447) (lf 7896107269240841109532) (lf 1126035160061362246) (lf 161631833489447)) (node (lf 47834058006599) (lf 1098966829294845966) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 7748515291257270468616) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 137452107366420) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797121270329483274) (lf 3391829) (lf 9002749782979330211866) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 9150548923247225389096) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 1157522971909570598) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654084542638) (lf 7305712370893166362636) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 47832447049751) (lf 7895891089861657165840) (lf 9002956954059747770404) (lf 47832447049751)) (node (lf 3825655861) (lf 9371873831031705026614) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 1654817) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 82472901722126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044242358287) (lf 8043618169236979400728) (lf 134152364916786) (lf 17044242358287)) (node (lf 12819325111) (lf 1157552656710696968) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 78074452492296) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 135249460641806) (lf 2105593) (lf 2105593))) (node (node (lf 57727112224777) (lf 6420241643651337650206) (lf 9076843034835289964626) (lf 57727112224777)) (node (lf 48933166948361) (lf 13557309460) (lf 48933166948361) (lf 48933166948361)) (node (lf 1777873) (lf 8560235080896750436360) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 1108000964973576212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43432789794827) (lf 3514795) (lf 9002902905366661087258) (lf 43432789794827)) (node (lf 31339638579237) (lf 9297969755648862617644) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 1107976778603741222) (lf 16174948559) (lf 16174948559)) (node (lf 16577880243) (lf 909835985775804428) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 6641602564839673528336) (lf 107763280150566) (lf 13745439023113)) (node (lf 16711622825) (lf 9371927876426256826426) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 141304023105618) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 909817294212071438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191075032088930599054) (lf 8043492070646436053020) (lf 9076743947946906239044) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 882794047046451212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 909809597227909128) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 10334978068) (lf 3482023) (lf 3482023))) (node (node (lf 8560118005452542083208) (lf 7896026205547059920926) (lf 16779231350) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 1157522970835828758) (lf 128106595131529) (lf 128106595131529)) (node (lf 1099005867796758692) (lf 5534662810227242549260) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457325) (lf 8559982887014198624278) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1237129) (lf 3195187) (lf 7231862349700968775702) (lf 1237129)) (node (lf 385069) (lf 7600896314765679738910) (lf 385069) (lf 385069)) (node (lf 8560262138234951729288) (lf 1044923634303172630) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023655) (lf 7231763265011608305676) (lf 2023655) (lf 2023655))) (node (node (lf 9961593105863934074890) (lf 3342697) (lf 9076743924857162055706) (lf 9961593105863934074890)) (node (lf 93091568025198314593337380) (lf 8855274919476792344620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 891810593559330866) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 9076689873965052117004) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 8855211853688846254096) (lf 108862791794726) (lf 84628054252200188107210760)) (node (lf 4228341811) (lf 9150548940839411433544) (lf 4228341811) (lf 4228341811)) (node (lf 8191327264458147414166) (lf 1108013059601661985) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 9076536752677232869390) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 6641584557038233780252) (lf 1126027463345635396) (lf 270367)) (node (lf 2105535) (lf 1157540562351046668) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 7305604282303086018568) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 111061680554004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989885655154697) (lf 3547567) (lf 8560172038198548529174) (lf 1188989885655154697)) (node (lf 103365905588364) (lf 8855419026968287068190) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 891797397272313882) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 9395404812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3342711) (lf 8560090981101837107236) (lf 44531361898509)) (node (lf 65424767508519) (lf 7600959373956556062766) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 891820489163980868) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 1126027459587538956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50031738740763) (lf 6346382606463792283672) (lf 9076897053841562697766) (lf 50031738740763)) (node (lf 8389107771) (lf 9372063014101892137072) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1108019659557224564) (lf 14564384981) (lf 14564384981)) (node (lf 1711438235534524476) (lf 7305793436785970806798) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 125906229469349) (lf 8043600157037493141532) (lf 9076743949046417866822) (lf 125906229469349)) (node (lf 178126521434181) (lf 882783600947789838) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 91268592222216) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 11945787412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122891) (lf 3457357) (lf 9002956946363166375958) (lf 122891)) (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 891802896977936420) (lf 14027448523) (lf 14027448523)) (node (lf 9150666052578913616040) (lf 8559982881516640485388) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190542357) (lf 3359103) (lf 9002902910864219226148) (lf 46731190542357)) (node (lf 135802505322675) (lf 9150539922645040398388) (lf 135802505322675) (lf 135802505322675)) (node (lf 990910679573217476) (lf 13288874054) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923154006) (lf 1098956382188765198) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 51129237069845) (lf 7895963151853741735960) (lf 945866984368259122) (lf 51129237069845)) (node (lf 16980091037) (lf 747686057956655112) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 76974940848136) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114816735) (lf 1107996568537972750) (lf 17114816735) (lf 17114816735))) (node (node (lf 15503532199) (lf 8855419025868775440412) (lf 1099005865984163944) (lf 15503532199)) (node (lf 118211393167559) (lf 141297310679060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1126007668109508616) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 1098987168514752532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112160656195725) (lf 3473751) (lf 8560090975604278968346) (lf 112160656195725)) (node (lf 168229171789875) (lf 7895990184446622285868) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 141300801519654) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 9002812825677532119052) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10671562903) (lf 7895909104260166680592) (lf 134151425392676) (lf 10671562903)) (node (lf 3825541145) (lf 9150666024534118629430) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 16778870945) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 7231817309306648477710) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 108864805060676) (lf 52231030431771)) (node (lf 12819292319) (lf 137449759113224) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 738665108095533064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 882787994900283412) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 7895981169550786134046) (lf 9076897078030818508882) (lf 92919941079177)) (node (lf 114912455614661) (lf 1318932) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 127552476479496) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 137454523580436) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1368207) (lf 3391797) (lf 8560027923010472411158) (lf 1368207)) (node (lf 483375) (lf 8855274911780210950174) (lf 483375) (lf 483375)) (node (lf 119860593524939) (lf 1098966829831716886) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577781927) (lf 8559928838321111941132) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3457393) (lf 134150754304026) (lf 13892722831)) (node (lf 134702322573477) (lf 9150485875051465343020) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033618231379) (lf 111062620839986) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 13557137420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454294) (lf 7822230214356251344912) (lf 13557350438) (lf 972878685320454294)) (node (lf 138001394393267) (lf 9371909871923351961676) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 137454523580449) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067229403) (lf 7305658328797149446158) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319071) (lf 8043537106642709839900) (lf 9076897070334237114436) (lf 1319071)) (node (lf 2105533) (lf 1107974028415385612) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 9076491713382424199176) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 1098968476816801812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490069641) (lf 3293509) (lf 1126007669049032726) (lf 13490069641)) (node (lf 3154436111) (lf 9372026940224896368670) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 945844442769276954) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 7231799293808627335180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 7305793448880598712356) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 8855401021365870575662) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1098986072023400516) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 1126034056657403916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426366930954) (lf 7895909108658213191704) (lf 909834888814297138) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 2105377) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 137455329091700) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 9002893891570336563214) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125356406538405) (lf 7822257242551085383708) (lf 9076843028238220197958) (lf 125356406538405)) (node (lf 125908377247941) (lf 111061480095758) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 7748434226463977652232) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 891820483057057812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217674763) (lf 3457359) (lf 135249997512726) (lf 42334217674763)) (node (lf 11879702697) (lf 7822320299542938452008) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 17248321572) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174932143) (lf 6567779557548658819084) (lf 16174932143) (lf 16174932143))) (node (node (lf 1243039678521868309) (lf 3473791) (lf 1044946175231066148) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 8855274924974350483510) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1107994370789785670) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 6051207674188580175886) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280084) (lf 7895990173451506008088) (lf 1107996570953891890) (lf 85837127663781805736280084)) (node (lf 8523341883) (lf 1157533965012746248) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 5682236760618164142088) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 9002956941965119864846) (lf 2105473) (lf 2105473))) (node (node (lf 26940786663461) (lf 9372026939125384740892) (lf 16510435446) (lf 26940786663461)) (node (lf 1035945575865450695) (lf 90170758299668) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827025) (lf 9002902895471056437256) (lf 1827025) (lf 1827025)) (node (lf 3440927) (lf 1654804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1171471) (lf 3539291) (lf 8560172040397571784730) (lf 1171471)) (node (lf 133603213615283) (lf 7527082324569524437036) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 1044926383820439590) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 909834886264160268) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118209782161559) (lf 7379409277394614468624) (lf 1126035157779660836) (lf 118209782161559)) (node (lf 12416639145) (lf 8043681238323460374586) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 14094180434) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 84671925010446) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550798358) (lf 6641539521041959993372) (lf 13557596228) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 725162012774154252) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 111059801374728) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 10066509844) (lf 3285391) (lf 3285391))) (node (node (lf 101716168319113) (lf 7895990176750040891422) (lf 135255500439656) (lf 101716168319113)) (node (lf 128107132035271) (lf 135250735710228) (lf 128107132035271) (lf 128107132035271)) (node (lf 16242229476) (lf 134149546344456) (lf 16242229476) (lf 16242229476)) (node (lf 3457321) (lf 1108019656671526932) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1630375) (lf 3522875) (lf 7231871356900223533078) (lf 1630375)) (node (lf 1417261) (lf 7600959365160463040542) (lf 1417261) (lf 1417261)) (node (lf 14631420107) (lf 141304022614038) (lf 14631420107) (lf 14631420107)) (node (lf 66528037642281) (lf 1125977981563551756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745353871) (lf 3178869) (lf 1126034057596928026) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 9298113870836938735660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823505596499) (lf 1157552659529269298) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028083) (lf 8560235083095773691916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 17044376608779) (lf 8043618164838932889616) (lf 115459861659686) (lf 17044376608779)) (node (lf 855787295844221082) (lf 9372081008709192351820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901719) (lf 16375881844) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 9076545759876487626766) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1044946177512767558) (lf 1351717)) (node (lf 1450145) (lf 1157507577135939598) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 7305649318299359805448) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 945847186716147732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 1126008768560676886) (lf 110511187435657)) (node (lf 12819226791) (lf 9150368779262130241576) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 17248239642) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905372803241) (lf 8559964867118130970636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 3187075) (lf 107763145932836) (lf 97316511015053)) (node (lf 65424633159703) (lf 9372026949020989390894) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 111063962533921) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9150688575524852891828) (lf 747675606019375118) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 102265185861787) (lf 6641539518842936737816) (lf 9002893911361545863218) (lf 102265185861787)) (node (lf 12685107373) (lf 725157614459142152) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 630578715964833800) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975676) (lf 7748524301755060109326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1324087980348211239) (lf 9150422815860589019164) (lf 16778838086) (lf 1324087980348211239)) (node (lf 125358554284229) (lf 1157552657113350158) (lf 125358554284229) (lf 125358554284229)) (node (lf 14966972575) (lf 1125997772504711176) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 13153894420) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217805837) (lf 3277139) (lf 7305649328194964455450) (lf 42334217805837)) (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 137449960644644) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084739278) (lf 7231871351402665394188) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 30238650343447) (lf 6346364587667236257808) (lf 137452510806052) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9150485880549023481910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 141304023007302) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775308983) (lf 909809597630562318) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224602) (lf 7379517368183718068248) (lf 9002956961756329164850) (lf 990895282853224602)) (node (lf 4228243487) (lf 945844441561317384) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 7305550239107557474312) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 9003056021156922195982) (lf 1056881) (lf 1056881))) (node (node (lf 26940786663433) (lf 7379454321087469649950) (lf 137455463907446) (lf 26940786663433)) (node (lf 57729259987013) (lf 141299189956628) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 1098989368880562184) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 1044950569250865172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 43432789811215) (lf 3440993) (lf 1126007669317468186) (lf 43432789811215)) (node (lf 133053390684339) (lf 8043591158634331406380) (lf 133053390684339) (lf 133053390684339)) (node (lf 7583965201) (lf 17248337958) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 9002893890470824935436) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 8043492064049366286352) (lf 7305793449980110340134) (lf 14429905047)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068499) (lf 1108000967859552338) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 6567779558648170446862) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122606218076311) (lf 7600770212876601507868) (lf 8560235113882099269700) (lf 122606218076311)) (node (lf 466993) (lf 747686058225090572) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 1107960283042840584) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 882790193923571732) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 1126035162343063656) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 738678859641421846) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 1126034056388968456) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 6125012669280108625942) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 40133852274697) (lf 3440961) (lf 7748434234160559046678) (lf 40133852274697)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493409292) (lf 801729254693158938) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 891789696731086860) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354318991) (lf 3211639) (lf 91270471270436) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 7379517380278345973806) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119861130461395) (lf 1107983375673507890) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028069) (lf 1126015364959453196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 50029725442059) (lf 9371864802941729341456) (lf 9076843010646034153510) (lf 50029725442059)) (node (lf 1548349) (lf 9150666042126304673878) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 2048033) (lf 5973385241) (lf 5973385241)) (node (lf 1135045111048782010) (lf 7748434229762512535566) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 160532187643941) (lf 7822230220953321111580) (lf 137452511084614) (lf 160532187643941)) (node (lf 1613893) (lf 1157516373229092878) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1125990075923202056) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 1107976775717404692) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3457353) (lf 1107996569074843670) (lf 1006739467)) (node (lf 7583703087) (lf 6863008542915004121128) (lf 7583703087) (lf 7583703087)) (node (lf 1504253957957607494) (lf 137449759260698) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 9150666052579048063144) (lf 6567734521552385032204) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 909835987386417188) (lf 7674638256168252850316)) (node (lf 135802102669491) (lf 7822257255745224917044) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 1157540566243360838) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 111060204027918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250970779) (lf 8043492068447412797464) (lf 8560181060790966075442) (lf 119859250970779)) (node (lf 12685058205) (lf 141296371138568) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 7305541231908302716936) (lf 51133398278171) (lf 51133398278171)) (node (lf 1720445434923499582) (lf 9076689875064563744782) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 161631833538599) (lf 8043681221830785957916) (lf 14094516306) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 1107974028549603342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 8560172030501967134728) (lf 778321) (lf 778321)) (node (lf 3375389) (lf 111063962533908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9887797121271134789642) (lf 3424597) (lf 9076536759274302636058) (lf 9887797121271134789642)) (node (lf 16174686353) (lf 9372026945722454507560) (lf 16174686353) (lf 16174686353)) (node (lf 14966972559) (lf 882796797234806822) (lf 14966972559) (lf 14966972559)) (node (lf 139653413453998) (lf 909824990659362828) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1252030385236410391) (lf 8043465042451602014224) (lf 9076743930354720194596) (lf 1252030385236410391)) (node (lf 3825655833) (lf 9371900852629469298742) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1654945) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805189939383) (lf 9076473702282449567758) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 34636696870935) (lf 7896107267041817853976) (lf 135251876560946) (lf 34636696870935)) (node (lf 12819325103) (lf 10805641224) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 9002650693891923230728) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 16778379278) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678582280) (lf 6641602572536254922782) (lf 1126027464285159506) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 115459526115348) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 115457848393736) (lf 2105561) (lf 2105561)) (node (lf 3326245) (lf 137453047005204) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863536651) (lf 3539297) (lf 9076689881661633511450) (lf 43433863536651)) (node (lf 29140480991253) (lf 9371756731943835041836) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 1157560355305472038) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 7748524300655548481548) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759301653) (lf 6862963493724590800912) (lf 9002893904764476096550) (lf 31337759301653)) (node (lf 16711622809) (lf 9372026955618059157562) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164759) (lf 15570575464) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 7748371179367729233934) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104918) (lf 8855148809891132719132) (lf 1126015368717549636) (lf 8191210140627843104918)) (node (lf 1564861) (lf 882782501436162060) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 8559964864919107715080) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 1107970178647539732) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123400) (lf 8043600158137004769310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 882794047717539862) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 5682236762817187397644) (lf 1908967) (lf 1908967)) (node (lf 3506477) (lf 84672461881366) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1368201) (lf 3277107) (lf 7305649325995941199894) (lf 1368201)) (node (lf 3959791627) (lf 7822257243650597011486) (lf 3959791627) (lf 3959791627)) (node (lf 8560262142083443769480) (lf 1157552657650221078) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892551) (lf 7305550241306580729868) (lf 1892551) (lf 1892551))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 127553684439066) (lf 9961593105864873598986)) (node (lf 93091568025198314593222676) (lf 7896107278036934131756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 1157533967831318578) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 1126008767889588236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 9150359758868735950864) (lf 9076689888258703278118) (lf 84628054252200188107194376)) (node (lf 4228341787) (lf 9372026963314640552008) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061571222) (lf 1108013062487457896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 1125990076325855246) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270365) (lf 6715371533333206204444) (lf 134153572876356) (lf 270365)) (node (lf 1548473) (lf 9395511308) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 8559982879317617229832) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 945846087204503572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989886728896521) (lf 3178821) (lf 107762206408726) (lf 1188989886728896521)) (node (lf 103365704188044) (lf 9150566932148176764958) (lf 103365704188044) (lf 103365704188044)) (node (lf 121509793849541) (lf 1157533966220705818) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803301) (lf 1107962482066096140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175837705) (lf 3375481) (lf 97867541135396) (lf 26939175837705)) (node (lf 65424767508503) (lf 8855337970971087274030) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 1044942876494856260) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641074869) (lf 134149814779916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738707979) (lf 6641530511643681980440) (lf 1126034058402234406) (lf 50031738707979)) (node (lf 4094074925) (lf 9372081028500401651824) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 1157560360539963508) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498824769596) (lf 7748515294555805351950) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 1126015368851767366) (lf 125906229502117)) (node (lf 178126521466949) (lf 1157532865903755278) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 7231925392399170682888) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 1098976173398310932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 221195) (lf 3490125) (lf 127553416003606) (lf 221195)) (node (lf 7583703081) (lf 9371765736944066543656) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 111061681578020) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734823) (lf 84671790792716) (lf 17114734823) (lf 17114734823))) (node (node (lf 46732801155093) (lf 3383707) (lf 9076689887159191650340) (lf 46732801155093)) (node (lf 100617327796375) (lf 9371900851529957670964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716114) (lf 17248600134) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 1107963581577723918) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025421) (lf 6641602569237720039448) (lf 1044946176170590258) (lf 33537051025421)) (node (lf 4228341815) (lf 801729253485199368) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 9076428662987640897544) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114816703) (lf 137452510625806) (lf 17114816703) (lf 17114816703))) (node (node (lf 12282355879) (lf 9150566931048665137180) (lf 1108013065238921320) (lf 12282355879)) (node (lf 13893181639) (lf 88521021014036) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 909835985507368968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522845) (lf 1107994367903711252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112161729937549) (lf 3359067) (lf 97866870046746) (lf 112161729937549)) (node (lf 168229171806259) (lf 6715425585324827770924) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 945847192018108454) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161131920359472) (lf 9076599801972504543244) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 100615985504407) (lf 8043483056850111528976) (lf 135250937036836) (lf 100615985504407)) (node (lf 8120639529) (lf 9372026953419035902006) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215052822) (lf 17249026250) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957162926262) (lf 7305604285601620901902) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 34636696838159) (lf 6198817663272125448220) (lf 9002902928456405270596) (lf 34636696838159)) (node (lf 17114325175) (lf 725157614727577612) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 747672307484491784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 111060740915220) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402149) (lf 8043555122140730982430) (lf 1126034061355024466) (lf 128104447402149)) (node (lf 119310502125765) (lf 2105364) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 16375513108) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1630351) (lf 3424565) (lf 90170020102166) (lf 1630351)) (node (lf 385035) (lf 9150422816960100646942) (lf 385035) (lf 385035)) (node (lf 119860593524939) (lf 1107974029086474262) (lf 119860593524939) (lf 119860593524939)) (node (lf 15503777959) (lf 78074720927756) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3482023) (lf 135250265948186) (lf 96217938927759)) (node (lf 134702591025317) (lf 9371864818334892130348) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 945853789087875122) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768852) (lf 1098989369148997644) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7969822190145161576584) (lf 7379517363785671557136) (lf 1098989370893828134) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 9371927886321861476428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 137454524047464) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 909818393723715598) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319069) (lf 6641602571436743295004) (lf 1126034060415500356) (lf 1319069)) (node (lf 1515697) (lf 137449759145996) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 1125984578364981256) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1107975676205760532) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490135177) (lf 3342661) (lf 909835986446893078) (lf 13490135177)) (node (lf 11142112670088899641358) (lf 6641602578033813061672) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793800333) (lf 1157540563290570778) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 7305586270103599759372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 909834887874773028) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9150548926545760272430) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1107993271278157892) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 1126035156169048076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10404369013426501148682) (lf 8043483061248158040088) (lf 7748515314347014651954) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 16778535041) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 137455463571574) (lf 16711885013) (lf 16711885013)) (node (lf 139105067049149) (lf 9076680867865308987406) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125356406571173) (lf 7896044218846057807900) (lf 1126027463479853126) (lf 125356406571173)) (node (lf 1026937276964864197) (lf 141300801323022) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587351) (lf 8560090965708674318344) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 111063828299796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3162451) (lf 16778444822) (lf 24740957921293)) (node (lf 11879702673) (lf 7896107275837910876200) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 1098968479837356068) (lf 13893198023) (lf 13893198023)) (node (lf 17114652879) (lf 909817294077853708) (lf 17114652879) (lf 17114652879))) (node (node (lf 1243039680132481045) (lf 3506559) (lf 13557334052) (lf 1243039680132481045)) (node (lf 135802505322647) (lf 9150422830154240180278) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 1107994368642302022) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775538359) (lf 6124994650483552600078) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736280076) (lf 6862999526919656341528) (lf 137452510920754) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 111059801481224) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 6051171642093026263048) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 9076743918260092289038) (lf 1056895) (lf 1056895))) (node (node (lf 31338833174565) (lf 6641584558137745408030) (lf 2048202) (lf 31338833174565)) (node (lf 1646665) (lf 91270269943828) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 9076689871766028861448) (lf 2105567) (lf 2105567)) (node (lf 3473695) (lf 134153975529492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 25839664226315) (lf 3318163) (lf 107762474844186) (lf 25839664226315)) (node (lf 102266796671155) (lf 7600869300864496861228) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448785) (lf 1044926381672955942) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 7748515293456293724172) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 7526983229984559317008) (lf 7231925408891845099558) (lf 12282224791)) (node (lf 12416639129) (lf 8043699252721969889338) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 17248698450) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 9002704740385986658318) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614550798350) (lf 6862900449926877265948) (lf 1098989372907094084) (lf 86441664369572614550798350)) (node (lf 516153) (lf 1157507577001721868) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 945830694041583624) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 1098960780235292692) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160357) (lf 8043564129339985739806) (lf 16779116648) (lf 128105521160357)) (node (lf 128107668906183) (lf 141303753916436) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 135249057988616) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 137455328985108) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 891803995751956616) (lf 3350935) (lf 909818394260586518) (lf 891803995751956616)) (node (lf 4094009381) (lf 7896107270340352737310) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 738678859909857306) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 693631310173995020) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892837519) (lf 3277173) (lf 1126035157108572186) (lf 13892837519)) (node (lf 1098981675520925874) (lf 8855419034664868462636) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410953392339) (lf 11946696754) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320629) (lf 115458116829196) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 32437673631771) (lf 7600959357463881646096) (lf 9002956955159259398182) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 9372026966613175435342) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401625) (lf 17248977012) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 1125991175837499406) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 29140078370853) (lf 8043564128240474112028) (lf 13557612614) (lf 29140078370853)) (node (lf 2105521) (lf 725164211931660302) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 909817293809418248) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1044926379994693652) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 1044946174291542038) (lf 110512261177481)) (node (lf 855780697969049742) (lf 6715425583125804515368) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 1098966830100152346) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 82472767504396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3219847) (lf 9002893903664964468772) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9372062977818008420398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 111063963279430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 801718802353127438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119857371906203) (lf 6862900447727854010392) (lf 9076680887656518287410) (lf 119857371906203)) (node (lf 12685107357) (lf 1157503178686709768) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 5682227753418909384712) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 8560181040999756775438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1324087980348211239) (lf 9297996768450533867548) (lf 9076897071433748742214) (lf 1324087980348211239)) (node (lf 125358554316997) (lf 10805690382) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 1098986069003108372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887652997286160605194) (lf 3293523) (lf 7748371185964799000602) (lf 9887652997286160605194)) (node (lf 16174686381) (lf 9371864816135868874792) (lf 16174686381) (lf 16174686381)) (node (lf 13893197967) (lf 141304022728740) (lf 13893197967) (lf 13893197967)) (node (lf 139654084739246) (lf 91268860657676) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 47830836387863) (lf 6420151563962208682000) (lf 8560235096289913225252) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470487) (lf 115462278226002) (lf 52232641470487) (lf 52232641470487)) (node (lf 135805995245751) (lf 7748308128972945932302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282853224588) (lf 9371765728147973521432) (lf 127555295051826) (lf 990895282853224588)) (node (lf 8523341871) (lf 1157540562082611208) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 909805199181332488) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 9076842997451894620174) (lf 2105599) (lf 2105599))) (node (node (lf 57727649128487) (lf 7895963155152276619294) (lf 127557442535506) (lf 57727649128487)) (node (lf 40136939708425) (lf 107762944606228) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 1107996568135319560) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 14093533204) (lf 3195173) (lf 3195173)))) (node (node (node (lf 43433863553039) (lf 3473761) (lf 8560181047596826542106) (lf 43433863553039)) (node (lf 133053390700723) (lf 8855247897879028072492) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448525) (lf 1098969579348983846) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 9076680866765797359628) (lf 16846348531) (lf 16846348531))) (node (node (lf 963870386419859607) (lf 6420223621556246741008) (lf 7748515307749944885286) (lf 963870386419859607)) (node (lf 16711622837) (lf 9150566947541339553850) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 1157560358258262098) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 7231862345302922264590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122606218043535) (lf 7822131141761518780444) (lf 115461874925636) (lf 122606218043535)) (node (lf 1056825) (lf 1157516373094875148) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 137448080441352) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 891797393312530452) (lf 3416479) (lf 3416479))) (node (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 135256305746036) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 747686058896179222) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1126035155900612616) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 7231817313704694988822) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 40134926016521) (lf 3473729) (lf 97866601611286) (lf 40134926016521)) (node (lf 103915460010125) (lf 8043708244528061857822) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495245659191222284) (lf 801725404724740122) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1621361843598065704) (lf 111060069810188) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1187857) (lf 3252619) (lf 7231925407792333471780) (lf 1187857)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 1157560356110778418) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104933028053) (lf 127552744914956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 7896134284241535614992) (lf 134151559610406) (lf 50031738724379)) (node (lf 4094124085) (lf 9372026971011221946454) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 2048161) (lf 8120901705) (lf 8120901705)) (node (lf 1144052310303523002) (lf 8560090969007209201678) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 160532187676709) (lf 8043591149838238384156) (lf 8560235114981610897478) (lf 160532187676709)) (node (lf 46734412161093) (lf 801729253887852558) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 7231871349203642138632) (lf 8523604047) (lf 8523604047)) (node (lf 3178773) (lf 882803388063301652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812045835) (lf 3490121) (lf 137452510691350) (lf 1812045835)) (node (lf 3288703017) (lf 7379517376979811090472) (lf 3288703017) (lf 3288703017)) (node (lf 1504253957957607438) (lf 141304022646810) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 8855486620552901755048) (lf 7231817308207136849932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 7748524313849688014884) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 8043618184630142189620) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 1044943976006484038) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 945833992576466958) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 6641584554839210524696) (lf 108863597101106) (lf 1286173)) (node (lf 16980091061) (lf 725162012505718792) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 909804099669688328) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720445434923302974) (lf 1126008768023805966) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 100617059377319) (lf 8043699236229295472668) (lf 1108000970611015762) (lf 100617059377319)) (node (lf 179225630408775) (lf 1157560353694859278) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056863) (lf 107761266884616) (lf 1056863) (lf 1056863)) (node (lf 3391773) (lf 945864778902454292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 91269800181786) (lf 95118293082253)) (node (lf 1466419) (lf 9372062974519473537064) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 891803996489564198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 7748434228663000907788) (lf 1974385) (lf 1974385))) (node (node (lf 1252047977422454807) (lf 5829873768000938803216) (lf 1126015366570065956) (lf 1252047977422454807)) (node (lf 8120639543) (lf 8855401025763917086774) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 1654913) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968363734) (lf 6051225688587089690638) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 52228882915351) (lf 9371864807339775852568) (lf 16778674226) (lf 52228882915351)) (node (lf 12819325087) (lf 17248092168) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 9076437670186895654920) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 9076897040647423164430) (lf 3162371) (lf 3162371))) (node (node (lf 89464347826477860678565896) (lf 6862963501421172195358) (lf 134154512400466) (lf 89464347826477860678565896)) (node (lf 99135164195684672269221896) (lf 141301337702420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 9002956938666584981512) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 15570108436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43433863667727) (lf 3178857) (lf 1126008768829112346) (lf 43433863667727)) (node (lf 64324987412517) (lf 9371765739143089799212) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 137450094862374) (lf 14027432137) (lf 14027432137)) (node (lf 16846315699) (lf 8560181039900245147660) (lf 16846315699) (lf 16846315699))) (node (node (lf 48932092846101) (lf 7379472327789397770256) (lf 9076680881059448520742) (lf 48932092846101)) (node (lf 1531963) (lf 9372062984415078187066) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 17248878696) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641107641) (lf 8560027918612425900046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843104910) (lf 9150296715071022415900) (lf 127556503011396) (lf 8191210140627843104910)) (node (lf 1564857) (lf 891801246301208588) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 82472499068936) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 747687700647411732) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034107016) (lf 9371765731446508404766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 891801246972297238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 9002704744784033169430) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p35566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de445592e325c22b74343851b0de94b863ab875b15d22d7c9718cff07e20fec6558cc7079e1294970851525d30f04973c3a525cb486441852e385ce0ba4523803912ad4b865af8cff07f61d5c3ae8ae725be1984445877911561d6c574874d0bba175c37a8685099519863ab875d15ce1d3433052df848e0924523803712254b76195872aa5b722a496cc8bb11714b5e41787dd033d4b563ed882d90de20b2969cabb03420a723dac77f0f692fbe5f786ed17c54b465c4821918994b3e2ee839907264b36086800502214b2e2eb8399071a055a629c67d18a54b2633f831304ed4b1e2fb921d8cea487242ac4950ed7000442a88870ed54b163028654a5870c4c09a4783916a1e0a629c7590eae1c5c2ae87628fcf1f9c62983c0a5830e5c1c28011001608da95fc283033d4af63ab85b30bc94aee2b8859117a14ae612981a103e94ade1bd86f325262072955c47f25552f465e88150a56b1d5c32b52b3831e0552958c74f0ad64abe2e39257118a21c2552caa50ac54ab61258224a5570ea4200483390660f02954c52d098d1b9e23c85a725421b9c2f2840b0a5a0eda336c75d090a19b2953c1c103e94a9633b82d6a5471d7433652a18afa15fc1db529f8816117a94ec81b06f51b9e23c86e70bc92a9624e849f0cfa159a50ac40b086527ae50a807700ea27aa50aca1500e62a92942d28506f51b9e1f3845e8dc71b8c2f586e6a53719ec13a52998cee1b7a94bc51517a14a563bf887ca5271de44554bd18b8e1efc45d887282972f440a5529191761fe2947c1c1046d4a3645d885a90f31df443c85c6a517172c22f5289878e005a3fec577043610843fe884790f6211a943c37b24ae4a1640c88c5918e23123d3c8b70f4d4a0e0fe8015080d214e09788530f73227c3dc52818be20ed2160c311058249fe33f8276a4fb18e43834c5798aa315c1cd527b8322043c2ee839aa4f3054414387c1101f22b440752778cee17b293ac7c504361df43fe52738c0617b2084c19102112f463e2837b0efa20825e7cbcf17a20e6a498c18d032224c2938c7470cad496692c87a6a4df0eac2f6526d8cfe17b2087c191021d05e60c6835f02f149ae30285eca4d3227c3c852638e86181437447418e9e167c3a052578e9e1d0292ac7510af60dec0a8881b249722ec3df523f8eaa19941bd888d111e207a91bc8bb111148d62e38867118e21c2679c3e9079930ee2fb85ec977f19ec2f64861918e2182425c8c710952eae30286e4963b1f8c3d4c8870f511d8e0d8875d0eae0e5c1c287630caa195c11b845719c120de5d583be8fe721bc41b47638ec630d23bac7e7092a1dd442c47e18faa1f7a3b8c00303f91d8e6708cf30bfa181c30285e70ee21d643ab867f0e321c5c29d81b10eba17742e78397070a15642819235177e1d8c26c9261092a10dc428865b0eca08dc3f08833037a06e41e082b50ece1da60058c068ecf1d743ad8b1c8ec714ec5df82ff1a16011c00087630ece1d943b487e10fe6084c0dc821518752efe3ae87570456196c21b845724c208b45df52358eb21d5c3b8867f0e2e15646774cf38c0e331a658c7750fcd32463f383c318a71dd441c477183621d743ad87590eae175c2e787710cee181438b8719246e195436f86e10a760bfc2b18437099a0a7c2278c5304ce48f44028cbd190f1d9441983c298a7324492f8c868ee31d643ab838d070a1dc42f4923e8f6f1edc3c7c8b70f1d1dc61c2875d0eb21d5c1c68771249530ee0e581d30356314a613d23503791dc61c287590eae0e343b8925497bf06e45d5c83710de1f923b8c43724ae06c41c2839305aa1d743ad92630ab2115c227840b17561dc461d8bbf0086481c3b28833077e0f3c5ef8d0b0bfa18ea5efc3cf07aa0ecc65847718eba1d643ab82ad184e1d94402826704c60bfc38c85eb0ce2195c11581bd0fca1dc441b83c309b233cc1408bde984f1d743ad87e1106606ec1e183bf039613641e78ae50c8a33aa5d5ccd1184e2eac933c043100f0c24913876d900e1db4932c76b0001498e1c287590eae175c2e7838d24c6158a572c75d0eb6185c30c8ae4963b185c30c8b1ca4af1d643ab838d070a495c64892638cfa48fa92bcc9f24ca495c24585d70b9e14ec9318562a4cb1d743ac8757071a0e14925d24b0ca9498e21b844f190e498626c925f8786497624a925b9066496645b8850a4af1d643ab838d070a495618a871aa4a70e9c928c8270ec21d7e3af80008fbb1dd43ee524f88520eda926d219109d48460009211033d1e7e45a879ea49717ac91f5249807e05040965247855a491626c923ca48700140fe485790de215a920c88710a948fe18a8718a47b1254133923b90ae21bc404523983a606ea91bc75b0eae0e4c1c286df0dc213f416952358fc21d944028266a467179c3ae875b0bc2177430084010c8948c60a080d0a45f4804402522d8eca1f840dd522b85563042914c4c10d5d489e1568266a44b200c3eac8b50fa9488e13f82648f1722d43c55221910e201a90fc89f0ecd2ade3618ab6a43b1d6c3ac828d0d61486e3b38000a43322d44135217837a482690487e08edf1dc43b78000a42b0674909c00124231f5445a875ea41f050402e520d8786482e41992098eca481e3b18000a40b22dc4195203913e1fca900c8b70fc147fe30686e0a3fb11c412386170cc9) (ReplayFast.packedGroup 6 0x33fa099c75b0eae2c4c3ae8b1100be295c30a813319fd090e33f829682671d6c09981a70eba017c0b5c5fd0c7904ce3ad875716261d74588805f14ae18543ac8b15158606b434485f70be6340a02fc7e9009206543ab875b16261d6458a875d16221d3402f8b010a3e11c43098133151e06840d18ac307661a2419582e30dea22a43bb880d050a05ac6818a470c7505ae3ad87590bba175c35885770ce61312099c243065e086c33392370ff1017e3f48049032a1d5c3ac8b150eba2c4402f8019006e24740c5824908ea02cc3ca87770ff204cc56181a1151e0cbc10d41338eae017c01c895f006e24743ad8b130eb22c54344813280bf1fa43ab875b16261d6458a85e10bba0e641cb839300be1a2456181a116be04445f3895f01f6019c605800b017d017e3f48049032a1d6c3ab8b130eb22c542ee83990726206c48e805f138201a42bd833103422b0c171816b01861dc20b5c18724f1017e2f08397073202fc03687e9009206543ab8759162a1d74588874d0bba175c1c9838d00be2a3c121832f165a2d7c10d87f70ff61e043bd87c9117e04445f381550e56257c07d81130b72302c0b581731439206e3f4809f10360684033481b8eae17741cc839315861dc4099c75b0eae2c4c1718759162a0cac3ae8b110492062c0ca874d0bae0e641c685231036030c4e0815515761ddc40688b9050a04cc1bd881d0ef222ac53f413384be1d5c3ac8b150e9a2aac50e8133161e15bc3934aab8eae0e4c1c2835506a22aac0da81c125820b4a55dc75b0eae2c4c171874d115229fe37a861112ad206e3ad87571626148c1718759162a0cac3ae8b1108ea09240c587e9009206543a685cf07320e14143880d0eee1e543d6881b015e040c1bd806d01a6059c0c08a1c8fd30e5c1c682250fd1255e2f085dd072e0e4c01892828fd31d5c3ad8b130eba2c443f486131602185452b89ff123a175c1cc838d151e2e24027895693ff17841cc8397006e03023f4c7570bae0e641c687e913fe255e0ab89c08fd3255c67f87570eb62c4c3ac8b150eba17842ee85d707320e5c1c98a570c861fa43438b0b09960fec0608111123a257c00d8b5e8fd333fc3ae875b0eae2c4c52b82e70c8606543f4495799fe1d5c0ca875b16261d742eb8399071a1a140ab89c113fe295c32182e70fd31d5c3ac8b15071a175c1cc815713820cc42bd85dd072629fc48e87e90032255a3f4c75d0eae2c441238759162a1d340ef87e90eee22e43954a7f8eba1d5c58882470eb62c4c3a685e107320e5c0608019006a077c4af87ed0a461dec45786f493ff1d5c4ff8ac319fe17841cc8397034207c454780c10c8a24724ffccff0be61d6c3ab8b130eb22c543ae8393070a09e43448d17258e1ac464c85eb0cde18f468d81e713fe31d2523c25f07260e1430185ff18f2349c4ffc2d5055a06d24abc01b0ee1244e3ad875716261d6458a8393071a1a14344829d158520f63df88bb0f59209e3bd888c8ee304444af476587260e34342829c8d730e5c1c682208c8b04fc10a804f00d62e22321c6450bce190a359c88f107915de35c85e90d650dce1cb83930ee106d63ae875b0eae1d342ee85d715ce2ba40da8ad708e2147c30983730aee1d9453f82430cce222c3bc883b1226209c1f1491393fe01243ab92cf12ae06d456b85e107320e5c00c801d0182244a4ffc7570eba2b9c0da8ad708e21d6c57486130eb22bac3b28a7f0e9a090c33388890eee1fe42bb8d170d122aec1978393071a086c4d3c19505391d963ab85770eba2b9c3ad8ae9036a2b5c309875915d60e4c1c687650d122aec67f829d0eba1d6c0d381a10c89209e1ce84ca8fe31dfc3f847658aee345a330c1f1035515de3ab875d15ce1d6c57481b515ae184c28f84710e9a17741cc83930d0a15dc53f82430cce222c3bc88ab0cc21bd22bbc5770bde1d6c3ac875d036a18ec2f586b10c8a0e5c1c6876183420882330c2e9259a255a1b9c7590eae2bac3ad8ae915ba1a1c0da857706e6345a2bbc7570eba2b9c0da8ad70eb62ba43098cfe86e71d743ad87590bde1abc2f5863a836b178433080190bba1d8420386110eca0e743ab875d15ce06d456c846d0eb22bac2bb875b15d21d341c9838d104e01242108843108a1ddc3bd8889117e199c1b98243048e1cac53f8a470d0a1a2496948278eae06d456c8661003217841cc83970182269c48947658cc200642ee85e108021d863ab86610032173c1cc839707260e341c2800f00260f240c0927b18162b8c4ff80d712ad06d633080190eba1d6c2f085dd0bae06d43b083a9081248cc31e85ef09951d863ac875715d61d6c5748add0d0e1d7457381b5148e185420b8cff1a2e17bc3b041b58cc200642f085dd072e0e4c0da8611250506d69708d17082e33fc31881b50ec30f3c3ab875b0eb217742e786b90d5e09e433786730cea346c6778c9904c6200c3b08827074632ac1f48cc70a06136457141b58396105c3308019079e177425283a9255632ac1d0882710521d843b287df0f0a19841e78757001e00541e38027177231d456d807703694b863ab875b15d21d6457585dd0bae1a143438add25bf0ea426546618cc22d7a4d3c757171201444d346618eae1d74573875b15d2198430a8031148d269e96589a68cc31d5c3ad8ae90eba2b9c3ac8aeb0e9a2d7c96f86611116)) (q (ReplayFast.packedGroup 6 0x257a0aac37b020a2074098c8ad0f5d026640e837a812b17c431d408b8eba1d5c1cb838500da0252018c7570eba00c404c808b0157023432d40998eae1d6c3ae8b250bc20e641cb8385017e001c016802b0ff2190c5da8c71012b08dc1168ab480631d5c3ae89210062173c0018385073200140c08a2d000e00249678965072e08dc55a8073012a2e543028ada812b1d740188007072e0e140018237256900c6098875d072e0e4c018809503fa07040e292b4812b1d743ad8757072e0e4c2fe863b0be64a9c32b4031826200c43ab875d12421d6c59292cf12ca0ba429181890eb22c9c3a685d707320e4c1c689570c220f1c036800b001a026458b846907922ad404a8a2d0b4202ac1b8824115324ae4564868901861bd44e688a702aa1e040898a1c81571d5c3ad875d164a4b3c4b282e90a460624024874d07260e140578797065e1de41a880aa87931d5c3ad875d164a4b3c4b282e90a460624024874d07260e1411d80af0f2e0cbc3bc834f015722ac0da86f30d760b6204cc3c7001a01b409889570c221d5c3ae92cf12ca24840b380310eb62c941748523031201243ac8b270e9a177404b8099145a2ad41aa823b065e02bc05585bd08de03ec02f817125561f2458d87810d0e229c37a432f8eae1d6c3ae8b2505d2148c0c48759164e1d341c987970f321de43bd88ab103e1bd41bd8689065e2b2495c8a98878f1d7409889570c4a0e5c1c2928f2569059e3ae87570eb6173c1cc839707260e14009800f002a06040fe81f5145a18042f983c90c762c7c1e380d7162e01d45ca41318eae1d7449092cf12ca06240248a5d0036091409887e902ce1de43cb80b3015611a40368b17078e20420b3c24500361d5c3ad875d164a0ba429181890e9a17842ee87af0fd622ac08280d30266101c30881dd0de606c435d8ada82671d743ab85cf07320e141e3800f162e2cdc0c08075145904c63ab875d1242297412292cf12ca006c018875b164a0ba4291818900921d64593874d0bc217742eb85cf07320e4c1c6838500060014004800700760604516813101661e5c3bc87af1156041456d80d701aa1aec58f81b50de61bc428282d30c221a1c34483ff16362b241d4849704d2019409e815482631d5c3ae92cf12ca1d6c2f085dd0bae173c1c9838d08de11a402f8b1708be10a41ff85fd0c7a17bc2f9829d09962b240638b1a80631d5c3ae89210eb62c94967896505d2148c0c4874d0bc217742e78133026211bc234847300be2c5c58383c70062297400d8107167a1ecc0018005000e1df422f8bc5116210a456d816707fd00c63ae8757078e00c44ab88110c4a0c1604c865682671d5c3ae92cf12ca0e5c1c2823b048a090455a8a5d153207040998b3d000608da0b3c6bb0c221bca098c7570eba24843ad8b25259e2594174852300921d6459385dd0bae0e5c1c98ae30032007400d8b0714ba255c3088ae903ea04cc54c806700c604c4342868725be2c6a098c38d0bae0e640aa87590eae1d74593832f0eb62c94967896505d2148c0c480490e9a2fac37a92c71156059c5ea8779145a2074098837b060a2bf2099c01907260e5c3ab875d0036297457481f5032a007458389570c221d6c59282e90a461d64593874d15ce4ae4564868902660a1a574c75d0eae173c1cc8385001a00440e08b9303022ad40398a2c95cf1d643ab875d164e175c1cc8393071a0cc41958325139a2b2457e8155257204c400681c1145a2e4c0398ab495c7062408380b315bb1ebc456879682cf062445588b10ef21df43cb881d0f6602bc1bd816702052b6e3ae87570bba173c1c983850a160b6456ccb1f01b206d21e4c75d0eae17841cc8397079600241e48b17017e2c1c490801d00ea2cda408c7570eba17841cb8399017e24842ee85cf08d211cc2378b17160e017c22f842908010ade45982b70efe204256bc399072617740864ac389b62c7a55dc87b0f652aae198815090371a2496e47f98eba1d5c3fc861310351fe63ae87570ff22c1a547c9c110e129fe3d788ad10e9295e3bd879881cb17742e7839907260e14072810f00060602523c77f10d928763e4816e9383231c3e4402f805e0394087495f820e20f40a8489d916e227248ed23b04c5244e6638cef09b2346a446c0c11241206e30c8a5c8ff717dc0d647f98c2a29523fbc5050dbd1fa63ae875b0c861d5c592896514ba2c1c30c802116b51e7664f922b18f904ce37a880d117622a202fc1331932017c62687570ee22b0c13e8be68ee30e4c1c682928e470fec1d94667874e05a696a819c82671e740b48011001a04ca0b4cb5f00be31343ab839707261dc2099c1330c221d743ab8b110bc20e5c1cc80bf123a09243a684750cce22343bd8877103e222c3bc88ab17722cb43ad8b130eb22c542e78393071a0e14605927b0302257c50e852305d205a40b386f50b8e1c8c1bd479d8266017c3ab875b0eb217742e78399070a002400280031226302c5dc81811a2e28742f7867502b61ac43578c35259e257c06a80d7036a2c341348505092e04f23b8c1f518ea074452b46b98efe1e72322c39700be1d5c1c6822925a22a3a099c05f0d72017c3ab875b16261d74588839707262a3c67f86130c2a2c0452b81ff006e247432289c100ce4b2a02fc7570eb62c4c3ae8b1100be295c30a8133035617cc67f42858c2a) (ReplayFast.packedGroup 6 0x101a04ac3e90129077e17381de8f3710a40324799818a15d4197478191221dfe43d879a8efb092423a80ae883b15b420e47798cde17bc3bbc5ff0bd91dc643d87c48ecb19bc2f6474d8bea17b20f2c1e5139626e4092898283cb0794509811915f51cae1d484348daf30fc1848ca28d071dfc3e9464580621d6c3ab8aff0c2a292a0f2c11f022e28aa0b3c6070ca904ce0d98c7080bf31c468582ad192900c63ae87570bae0e641c6803100be055c4e6405f80be00c42f085d703ca10cc322408b830e022a072c51b030e0ba4062808b820e20f40a6405f81ca022c3ae87570dae2c8c2ad805f01a61d743ab85dd0b9e0e641c98385000600240c08505145a2c7c06b876481cb1d743ab808b00be1b5c591855b0e561d743ab808b0226059c58d81330eba1d5c045811302ce2c6c072875b164a0e5c1c2838d0726017c069927b12ca0ba429185e1073200c406089210dae2c8c2ad855f0eb22c9c198857b030e1d342ee85cf01f6006c0a68a5d0f7e1ddc45489570c221bd437986850d121aec56486830a0e09ac56c41678eae1d6c3ae8b25072e0e141c6839300be034c93d896505d2148c2f08399006203044908759164e0cc42bd81870e9a177434380c50f6605343bb87c10f5a22a43bc81070dea217400e861109722c1c1ce840881cb1d5c3ae8397070a0e341c9805f01a649ec4b285e1073200c4060892101161b5c591855b0bba173c3958133003629744ab81670c4a14140728b1f01ae28b2099c7570eba17841cb839900620304490805f01a61774599813300a24aac322472b8eae1d741cb8385071a0e4c069927b12ca17841cc8031018224842ee85cf160e1fa400e816716ae14145618b4c8daf14ec36b40e58b9e034c1c2839903021d743ad87570bba0394007800d12ca141436f8ada8daf173c02f80d3070a0e64045813f026e060404b84148117017c06980310eba1d643ab85cf07320e4c1c2817d145a022c59181190b2e2dcc3be896501aa06d436b80c3159230fc38d871704d24a9236bc7570eb61d7459282e90a461d6459383310af6061c018874d0bc20e641cb814d0f7e1ddc3d68873020e171c00c80a91119022e02f80d30eae1d742ee839907261d9404587570eba0e142e7805f01a60e640be8a2d0eb217742eb80d701aa2c7c0da872b0ee22c6c24b85650a0e1b5c38c472b8eae1d74045872b16361dc60628bca81171d5c3ae83850b9e017c069839902fa28b40af877116361df44b280c501151df602f80d315ad1dc63ab875d070a173c02f80d3073205f4516811715fa17741c9872b0ecb04344b2472b8eae1d741c285cf00be034c1cc817d145a1d64593875b164a1d342ee85d70a460ba406b80d5163e06d424b85070d761b7436b85ed0e561a1434484c3159217e413487708e570cc42bd872725b61bc2045c7590eae1d7459383310af6061c018875b164a1d342f08399072e1a1c28d8727117222f446087770ef21df43d6887310ba1f142e384b915561064322840b162e11a42328921160e03044ff8035003229744b282e7020d017e3ab875d00be1e643bb88b90eb22c9c198857b0eb62c943a6881b0e561d94564405f81161ebc3cc877710b61d643ab875d164e15ec018875b164a17842eb8397071a017c21a839d075217e458d86870a3612e4062896500720f2611281aa80bf017c0f2c031171200c43ae8757072e0e3402a81e481171e643bb88b90eb21d5c3ae8b27066215ec3ad8b250e9a022c58d86870e5506862fc83b481171d5c3ae83c90342022c56480c30f0107961128a9883431ebc3ae87570eb62c943fc8643000a301a045c7af0eae1d740d081e503e22a641b987570eba00c42f08399072e02f4490804f16ee022c5b443c98f5e06543cc8777101a1d643ab875d164e0cc43ad8b250f922b2440886850fda07c43ad87570bba175c1c9838d178a0a5c26383c909fa0b2c37147ed8eba1d6c3fc864317c51f2634482e3050d1ebe3cc87770eae1d7440886850f921fb43ab875d0f321ddc3d987af16351f263ae87570f662c6c2f08397073200c4060892110861d64593857b0bba175c3fe87c9099520463ae87570f321ddc45c8759164e0cc42bd874d0e551ff63ab875d07320e4c2ee811112ca030c56485e1072e00c40608921160e1fa43fe81a1009e2a623f6cb070eae1d742f08397073200c406089210bba0e4c0888b3d003a25923d9c7570eba17841cb839900620304490885b0f7e1d64593857b030e1d6c59285d70d0e146c3f68aab097201441ce87b28fdb1d743ab85dd07320e4c06287ec8ffb1d5c3ae85e1072e0e6401880c1124217741c98b33003a1fb608889648f5f1d5c3ae85e1072e0e6401880c112421e643bb88430eb22c9c2bd87af0f930e741d4805f00a211bc20e47af8eae1d742f08397073200c406089210bba175c20087af00a21ece21a86448f5f004c5b747998eb21d5c3ae8b270662061c018875b164a1d342f085dd0bae0e641cb87ad11521e6456492cf12ca148c17481050206006406280c11636248400d801d14ba2c1c3d9819503422a6402787c908121ebc26547c984820e741d4805f08de1ff23d9c74d072e0e4c1c6829d03fe1ebe34286110de91e663ab875b0eba2c943d6877b0f034b3c4b2477b85c6061c29180c302050f265f78bea878f223c3f6432f8312))) (q (q (ReplayFast.packedGroup 6 0x4aaa179c2f3257103060c980c0817f064c05f40bd832602f20c0c18d030105f60c6817c8fef1d548fe411183220442085c191021504360c8810c8e731d6439c47078eb61c1a382c75b0e091c0e3ad87028e031d6c380417b831a05ea0bfc18d02fd1d2e3ab874a8e6f1d6439b47358eb21cd2399c7590e6510160c9840481db064407647eb915a1faa3dfc37b0b8e4a54411479d90320dea3c9c37b104a208a3c8c6730bd91da646387fe8ecf48143eb47638dc20b443fb46d78eb21d5c3df46458eb21d5c2af86770e2d17863468b208727482c1df41c590de1e4a099c5f30539017e4fd8075122100c602f81c51a4600c4629876318c903c6021879080bf1824078805f00da17f44c187631a2503c6078805f00da18144c187631a6103c630386bb0bc2017c03680310bba173c4c187670ec604cc36b8a430ab6142c078813c8267017c036861113061d8c2f08767070a0e5c11b81330c8a1aec1c2839305aa1d6c2ee85cf0f3a142c56786bd0ed1178602f806d1306181c3b180310d7618441cb838500be01b411b85dd0b9e178452181330a1517863088397070a017c03682370bd60e4c1c6831b04ee0b64099c5e1026608b464047f98dda1b1a3d7c55b08291d8e01885eb0baf1d643ab85590e2d0e663638835050b221c45040318c0e182401841b580ee01fc47940318c0a00c2099c75b0ec500c6018805f00da17ac3ac875713061d9c38c82850062017c0368397070a08dc2fe839305aa17742e78503036a175c09981fd145a0e141c982d500da1d743ad83990b9e1e740c08adf15c22954309803715a104ce1c2839305aa04cc3b485e10f391da63ae875b14551d9e2f587590eae0e341c28317062a157c38b428599aa284c69841b58bfa1d743ab81b50cb6334463e8d0b086e0a12018c6050bba173c281803119a2017c63e822d072e0e1403682370eb617f44b28d0b086e0a143d78a5d145a1d8e45c8a8f146a184c51842858eba1d6c5568aaf078618545ef403180be01b42ee85cf0a0617f44b28437050a2974018829f145a244c099805f198231c42eb8a1c82671d6c3b38a7e806329742fe8397070a017c0368237036a291c2eb8a3d006204ca2ebc22d18e10a1602f806d12ca10dc2ee85cf0a0617ac3ac875707260e1416c82850e2e4b2429d876318c249846344285872e0e1402f806d046e06d43fc85fd0bce0a1490e822d0bba175c263875b072e0e4c1c6838518e231a463c8a5b179d0a161cb85fd0eba1d6c1c981f70ed22b7c570828514812956488807313f5284e26c8cfa8ed3320415a8c148ecf1d6c3b48767142500c63ad80310d7e1b0c52c41338eb61d5c54c80310266295254cc6bf0d862c1253fc769160a18545274a33a40220a245cc75d0eb628ca3d7c7af1171017e302805e94b712bc3768b1894b31d9c52d47f98f5e32f426e8c008f5f136426f8c028ed31d743fc405f8c12017a1b9c4db2419017e3b48a590eae17ac3ac871900be0c4c3b18c7480bf181c2fe87570bd61d6438b853b0e320bfc1c9838d070a0b5418a855d0f5e0dcc02f8a3d00161e7653f8bf90f3a0abc62d405f992a3304685805f248a33aa52cc7570bd61d643b48717173a1d8c2af8bae917333dc26d8c108ff329643b38b0280631d6c3ab80310ff222e430b8b08951f185430b8aa894bf03ec4a14a33956628cc30c8aa6948717ac2ad84a293ff05cc09e49cd886e137c90647698c12181c30285fd19ce1d743ab8bc308ae196c20a822b13fe156c64085dd0b9e140c3d78373082a14ec3b48a4319a2273415a800b1801290e20a853b139a002c3ae875b14860ad460184d90eea06e43b38b030c2a2c12521cc1119ee136c3ba8495037221443b38833916e20ca4e6c393070a273451ec75d0eb6290c5728ad30c2a2b523b4cd0b198233ac26c8775037a0ad43b449ff947a182430285eb07260e341c2831b13fd28f622b84150c1228f42ad8c810c0e3354302853b0eba1d5c32d822b1a62328c67d82ad09b21dd40de4a3d8c120e14302839305aa0e3418b875d0eae196c11585fd0dae297c51e8a8f190128f630485fd0eba1d6c5668acf0c2a0dcc51e4a8f8c0a18240058a7f8f3a0ab415a8bfa94bf31c402f8c271929290e3ae875b148629143098a3e94bb181c2fe85e18bc21774525c005080d291e30485fd145b0e5c1c9924294572b7c520861515c122e63ad87570ff2297a0dac75b0eae22e40da86bf0d7a2a7a0dac7570eb622e40da86c11561287664881bc9427184c52d49ff84ee273600582d88f5f17842ee87ae9397179c1d949b980ea01dc4f749838bc2173c4b2860708bd245e4f589168f23056c043c0870002487c3c849658eba1d5c1cb83850cb619544afc609046d255e0c380c505ca041a490c01d0482013c57148bd8d321aa42f648b995422adc55744058912097405f44038806176c20248ab88ee4a7a446c47f0afe1792332c7550cc9216e0c880e90301210e24380bc907b08f4331481d8eb20bdc350870282af063c0ab481b86621ca2391c5f10e4503b607682ef0f89204629385ad08f21792210c39f08d61082406c5c7151e05c23fec1870646047c0a647d3948e1f4a3f6c51701ae040a3f4c18b00a215e40a847e7830e0cb402781508f930ba429185c714fe040a3e2c52b02191efe33b87188f671f9c0dd47af8006) (ReplayFast.packedGroup 6 0x209c457524583b206e2520c4df056a1eca4e8c9d11482035c4a052438556098a91bd213161548d633a85ec95f32be408b89c8810b1e3c0425233a56601aa1c2c38519c148b63ea819ca44b4a4c438521d89560e925afd22104c50e1667d83848ec714ec206475d96be0e921c2ccc700621d743ab8657243a17a41c28763122617a491280310eba1d643ab8655086e0f0c41a92411a462bac38b476380621d6c3ab85dd0b9e1d8a915c0450109489690e8cee838b07143ed521f8ab6104a90ec5d71a4547f600a82d89cd710a42084d858bf217d414e4d51914e231492b4d318cf60c5a693c16d0d06171a68dc2ad1439344e0e981b89a170a0c0ce4cd599aa09923f0c1d303361f840dc4d03996222125efc4dd0ff11b5e14f827904e519160e58bde872f2b341e1438580621d743ab8397070a08dc22b8654871b0e341c286d70c8a0c5267fc6ed0d89175e33e85d699f700c43ae8757089e195267bc417074533ae021876e99cf4b644104a99807a2a62509c03d1425335691d849299a3066c660d22d0fad32f690481ba9957209c4664ca385fe1c6a64fc3d5163d325697283be963f0efc58f8830990307fc00381f698fb0cc42bd88c10e5131e6178870498eb062c439887114ae04c40588375020d31c62be856685f30d04112403980720be40884c698a5a14941e64c6587ce0ed25d3cba3174e1792630c67d0aba1282603c7e5037130166038c0507352b2626e8ac898b713742484c538f1a486a626c2ad037530fe15a81ba9877129424f4c358aba2c82617c0bf00cd2d3669d8e6b03b20f645a681ba95af085456b4c1587120e3c14b4c1184a60892605c2af04cd04ae93287bb02552dce38f87190b022dca5c2cb8517060e6a601cc2f185a0e6a600c23524e12fee376861e97f319c4356871c97df12ac349428f855a098a12dc5f9051e096c1d98beb89024a8a5f3c4ab1f352ade33f828b156d2f8e298810c97bf09e40d64bd5855a2c660dd81cb16311f8e14287e296332c640d64bd19dca0f5c6a64bcb9e320f5c6a84bc5a46a15025e1c29f03752ee61eb8d86961f13745874bb589b20f025d7d2850e7d19b61468272851f17e4336825b04ae06aa0f7c1ef051e1fea5cec53b09252e5626683c287f70fec9404b938cfa128424f84e916592e26909819a96ef1c7c38b83390e712dce19f873896df0bc43814b6987462d7e96a819a96b70c249134b5787aa0e8a5a6c3c10d82187a52dc2b5037a1b241158a5a967b07640dd4b378be20fa41d94b3385f61c0a596c5470aa21792593c5f507652c963ea8b0a9647130424f4b218cfa128a58fd21907452c6e92883a2963309e41314b17826e063c0a985e4962b12bc2484b138ce217bc2f64b11894a124a587c2b501c52c3617487be961707440cd4b0988ee0eca583c22d160b0ad40de4b038f4e038a580d29311952bfe33f8ae8856708b40de42a585660a943df4afd909a21ca57dc5290e052bae29d849495d317c42f64ae784fe098a572c3cf094a0ed2363c6c70c3206ea570c27905fe09c256fc3d507812b6e463873e95b30f641e04ad7839606aa56ac3dd1b092b4e3768690959f0f04566d25b09212b2607d80e10f524992561c76f1012098a55bc30d04e92ad6338871f0e3a1d1c396839a95670a3c0f187fa956321cc35983e0955f098c0638490955b0a041314aab8bf206ba553c42f076d2a8613c81a8953f0d940c04a998142016a547c27904c929fe1eb83c094bb136426e900694b71cec32e4a59895612bc7c04a55a16e12b47c64a47895a0e9a521c1db033528f611e8098946b215c3ed4a2d895e0a0448ec91d0921197e115865f0cb128ae25688b49427028490d878d00b527ee13f8263130748940cf42c7858e4b223a6c6710e992596303889e92af0cd4112492189561242463c879119d22ee2fc83b691731bb42578690916f19fc1898274906720cc90348b5892222b692683a691571a34132489f8ce230ea44bc663104e21ca44ac6c9092a1cec29d871e911f061c5e8414b830e052a443c187257522061a692b090f711cc49047c983121f22437c18724a91e6628e879881cb15d4072486b8a3a255a41ec75510791fb60c487ec884315cc210481b8ea2206a412c75b24f91bd63a986f48de71d4c37946ef8ea61bba0a7c187029d05360c3814c82a3061c0a8473f8e9e1cfa39ec74f0e7902b60c580ac8de31d4c37847258ea21c92059c18b016502be0c580ae820f0624083410183120402081c189020504160c481048e4f1d4439347298ea21ca2331c7550cc5205641288148f8f20943e3483f90f621aa40bc87b107d1f4643d87d08003205c000480b902e202a3d5c8170f551e9640b87a48f13205c3c447a390de1e8a3c3c86f0f0d2136447884c908b223c4224863915a218a42ec8ad10b920ee456883a90d322ec43448139176204a433c8c710cd21fe44388968f77221c3dd47a1910e1e823c6c89f0f1921f645b88808f0b22dc3c24877916a225243ac8b510fd171e43e85c690e721dc2e3487190ea171a410c8730b8d207e43885c686f720841bd4773903e0dea000c773000122863ae80310eae19520b6c18502d905be0c2816e8163062c0584171830a05c242dc5b110b5210e2d388aa9047064c42147c583221f1240cc33525591df60c5877c8ffb15c43fe47ff8a5a)) (q (ReplayFast.packedGroup 6 0x7e2fe801f0ba230a424585ef0bb22c4c2f685650cea089a03cc4dd247901be0378045177901c607b80130a0501be657848b0bbe17441c8818d0bc60e0c0c8800f0006140c2008ccd16c6003400589ff07ae0b646078ad1142e03544ae401f83260634320801f045601bc04e804116cd007e320801f0016017e020804516cd007e61488f10c82104420b848b0bbe174429d8507003e18041e6804107d22e2c9898b7a803f14ec61488f10c82007c00685df0ba230a424585070a7601e44ff925f00822db45b3807100bd007e0c98191003e2e9c00189ff092a2144902920107820f3c01d81cb03722dd401e8b9a803f2e9c4ff838307220b6424585df0ba2140c3ba849510a24814900801f18f62e34607807d0379007e0c981910782244459f801f0042236a488c193160a2dd45a2807d003e24425d3c38307220b6424585df0ba2140c0c9818f16fe33345ff8c5f09ba0ad49a647758916177c2e88503174e33345ff8c5f09ba1dd40dc4ba787060e4416c819313fe125442892050f4e48040dc8b7517ee2d1403e83c11222007407049ff89b2136c607464191e2177c1c887030822105c6148193031e178c29d879b26a617cc5d3800f00061004006800b0bfa19040e58ca9262634946648b6118ee27fc60648f1882217fc47893578bda4d542f99352974f2e9c989804517752e9e2ef85d10bc617640228ba691e330a42ec85d1091619dc2b286770cf6089e0c6818f07160e0c965407d832606340c78191044d01e65bf803d175101be0c9818d00f201f403788f0844f286c0258226a6ab178c2ec8ae908694d36488804b134530a6614804726aa30b42af934ca6ab011c2ac855b18794d4e1c58395044233929a8cc2307ae2d02672c193031e018a4c1c98304c92fd659f81d117e930a6672804718514d3e30286790bd933960c6818f19ae49e4672534d8ab633e29a5c14d02da27043de5349826202629a3c5a306b205ba9a2c3310e4d4d0e2f786f70c814d0633a8272a67f0d241bd533d8eda099a99dd2190faa0e94063819c947f064c0c881cb003600ec59849558326064451f89550036243a99cc3dd07aa2d2a99bc67f061a1c6298ac47d26294c9e1ee86ed074a4c9c30f49ff87ae29020abc17313fe04d42c181568c7b18f431f853305ee1a5e34b87030cf60a5a113c8f301aa236a111c2230712089a99ac38f070e0bac11281a895bb092423a86648a1b0ba4291810515ba02c2284c50d0b9614220b8c07306aa05c2999c2ed049a06fc0fe53318b6e0602997c681266209dc0bc835f02fe13dc99753318d020d9496f817f265f16ac25149cb8852272a996c6e90dc213bc383421d843a087c14d532b89564ca6248924da49a0e92993c82d11054c962288410a647183493b532188ae104298fc783004d4c7626d8490a63717e40d653198b021cda58fc3d7163d4c5e2fb8764a62b093c04980bca62712ac96753118a6614bc0d0530f8e364c3638f86710e714c2e32a93098cba094495148bb8bf222ec20983b30a5a169c2be847907094b8e2d292e299cf339c39353078b1a055a982c58902ad4a3e9478ad283db07b40d653038a4a142a89ed13d07ae44c2980c58507094bfe0d5833b03594bf60f381aaa5f71b8437485290e0d4be619b80628f131e2441752f787ae0e8a97ac0fb00514bce37692bb0c3d00e629a8038a5e318e40ff52ef87aa0e92976c55916414bae2a28384a5c7149c2e743e7884e0f9c1c252e185da4b7296fc36501e616c40c052dd84a60cd414d52db89660e9296ac1e70c061902967d2cf074d4b4e42c8490a5a3011400052cfa49a124a966c4db24bd4b2e18b8134964b07440dc8b250fbd017e0c9891f031a23cc03f890b12c6035402f80d307220e0c0e382d892c7064c0c6819112c6236c03a893aa58f1a0424f52c187aa18741df92bb8fe6220a95cc0e307864ad63d58838a5631494955c5ad07094a5630287430dbd49ae33f82748d83480490283c10d8206ea691c67f04e5345e1558cbc9a070d049594cfb8daa2dba677c5290e09338629284970a0d331e2fe8b12904b13f433c849e85f70bec41242db868e0b6c94e4ca381ce043264cc5af06ce1b6c3a54b9384ba0302596c1d90c3e340c0dd4b178a6e0432311d2a30e6e188c55acb130e71132608681110e46132426584fd0cf215f425149858a6e1c1a489c93f147603144c2469b8d3617b2450c3f70c8122362ac8412902319dc935475b8baa174c2e4800d002a142c28286790eb21d5c2c1858909411d662bf858509411d5e034806504aa02fa373c42b082100c60188ab48bcb00c458b45dd80622e4a2ebc0311659173e018888c873700c4408438d80621b9a1c2c0310bc90a6e018839a85330a6c1c382988063348c45084370b9e33842eb85dd00620e3467d85030eb64a5433887590eae331c64c89131a2e0f0c92f88350a76328c1c2475b9a4633842eb8cee8bc349441d243858eb61d64910924104ca124434585e08063348c1c2803124d94a9e20b843708214a9608c89b6a53f00f43b75295870a00c42f6528f90ae22620b4c16907494a162148722a4fb072c0d6527b8b460d649574aef8f52037245ac4ab1169286e4bc80d5125926fe4df8a1b022e2bba93cc55d026d277e4b489e7023e277a938c14f24b71df452b87c2a4ab0ba429186f30cca) (q (ReplayFast.packedGroup 6 0x18962ef818d05ca0b844ec89f50d4e0bea08dc5df0722063446888c324ae1aec38186850d3e046a1e3c5df0ba20e441c186d106df1c14181cc0d0e0508a60c6818f068e0d344fe830703c902660c68243022e064c47a8323125e0e440c1818f071602644ec801b048a0b9418181e506de28943aa84750c4a0d1c4fe8307144e18541148ae30166030c3cb89f525261fac37a81df0d0a269a114c2e5048a006c0c6818f07160e54024804f0282277c08382290f6206541e381de8c4b0b94122801b06f60c843bf862486df064c0c688f5030619243258a1f013a27bc23489b906922ca499b4303925e0b940c9818d022e23d4122801b0646060c3a7834d06421e4c1bd814111a21dfc05985bd0e7d02660c68243022e064c47a892f0306063c1c585d9060602641b782dd05d20b844fe8a2713ea4d445128475060e079440e86bb0daa288c2cd9257119e21e449e88b38d421ce240ec18d022e064c47a83230bbe0e4440e870516de24f451486110d0a1c9c45f86d3904e2b72183c5df0ba20e441c186d30e0a30345b74099860e0262449c5d107220e0c3a582d510bf19fc38e42878716176439b87390e4a269204cc243022e0c0c0c9818d11ea060c0c7838b0bb2026411d824913de2894407864d0c96286450f81e5261e11cc2cf87370e7e24f4463411b8e4e28a204cc243022e063414389f5125e064c47a818306060c8c04c813106f61dfc3f387710f26217c461811b0716176444987390d0a1ab45108575115d0a1e0c18243022e0c0c1918099026224bc0618287020d22be06287e9163612e2449c243022e063449e881b1451203e2f183950c6e4a8a3f3c01d08e618c60838625828202ca181c18d0eaa1d4c5129351144d0a1e0c68243022e064c47a892f0716178c2ec8395003a286414387550ea228943118a28850f090c0c68117125e064c47a811b000220bc42c801d1432006406183230bbe060c0c785e30bb21e4c04c837b10be04c43b881030fd226fc1438a2107420ea465984090c6218942f68b130cfa130a143c7e90bc617642ba87e702a20124509843517220e7400784b517b2136c24a4243925e0e440c9818d0306063c1c585d9072a25ec473834b0486272439c868506061a8434f899f13860c7c17080c70a3a2cac190898d26a2271412480990262203c0838287003200740ca92f113790c8600d82452692041a181c5d90716063c12189c90e721a140c6897b0696064c473892f0bc60e544e382e90a4622cc95189c5049211d44498321063e0c0c4c8899f261a263400d86150dea324c457828d14ae08a402480b2a61b0e2c1ca87609127063c0c988e708ea0924174875303061e4c4498662934b0e441ca8651037e227c0fb4997a61a1cda459c5d907161cdc39c86710e3e1c962e883830ef23032121c18d031e25ec1a5819311ce24bc3908325134a271c68f871b0e4a1844121823b0492265c32589c484871c8429182e90ea2063c1c8818307161e4c45986f50d0a1a244cf82430e391c961748d1f0ea2063c0c988e70306178c1ca92a3138a092423a8793247e230c39087250dda34649afc6770e394d762278414934b1c844d2935b8e36347a4d2c7210bbe17441c88383134a1d2c38186710e3926960c6818f12f624bc0c886d30da2269407b80d50e86304a952c87110c61392507c193031a23ac1248a0c936b06340c78a0f023226d249bc18d031e4a92494c18d031e06444948119126d4d663be8141020524f608b857b145124be0c6818f032224f408b892ea6a71d4c1748523244a1bca9a8c5e3072a4d3631a92a2a66f02c43b9ca570ee54a969528a10a5c30e2c1ca8220a5630b2433d82730cf60b243a192b10c121b8493182f70a5218242f686a502661c1a962c67b04ed4ac61869337067e09c2692c2eb05b1296626c8b148b07160c9594a5594b22952687c5831a0532be3b58492990f08640cd4c298b4a1412610c1870316010402b4c0f85ea14c408847b7830e062c0c28209040a04a43db8080981b331c3a54bfd81e616c40be4bf78a2616642e34ba785ee1a9c383425584aa03025bdc04300012db60238000967f104c23b84149663216c29580e906fe0432568c87d0fad293e4159241122128fe2db874a942f10a420749ff86b606bc97087fa937711dc33e87590cfa2c8495884a0922312b424948f18bfe2ba200fc01f19b918fe30083e90be218fa3bac5e30bb210c403e4641990e214200fc641003e102c21b8c290a7601f402f804124be136c0058b6c8c83190402f800f12b9190600f840b00fb064c0c7806480df01bc01e804316e101be5b3803f172d007e3ba85df1852122c320800f0ba2064c0058505072a000c00f8391001a07f42f18407031e176403e879b11e24a8c2b28911123201bc4ff84dd17fd24663a192c49223011c6108b4118324d44488407d8bbe122c2e8850500fa257426d891907b20104598495d80822dfa48cc193031e064448c895d1376293c0258a3e91e3177c614848b0c82003c2e8800b0a0a0e54001801f072200340fe85e3080e23c46528c5d16922ff426d83d91223076452748f18c820e54001801f072200340fe8411082e30a42f185d90a764c4c21a83830abe0e2c0c6818f026a0c5c1ca8ce50442345446dc28d0ff51dd600f80471862157c6874641808a2eda03ec04116d9) (ReplayFast.packedGroup 6 0x11cc5068a0514021924326862303ca27a449b835704760cc45d7415d831a046c04c8929031e25bc08e89b50a4605942b8818302ba07942ca8879071617644cb8c7d126d05760b28099125204744da8523031a063c08d896f0ae2060c0b185c70f6a1ae443c88b105d2064c47585e3072a057450282292546192c308814513d21bd449b823b00ee1a1c3f380af140e05845004229831a046c0b28099125204744da8523031e25bc2b8818302c621e44488a0d141e198a0aec165013224a408e89b50a4606340c7811b12de15c40c181630b8e1ed435c887911220ba40c988eb0bbe0e442f183950c922834507815d0cca1f9c30a8a0113a608a400c928284531ed435c863082c7026408e89b5031a046c2c88593141228143248a0d02c6193c1148d1f02e31d0c0b84229831a0f142278a010c2633620b8c5df0ba20e2c2ec85030cfa1c740a384a082c7046c0c680990b262814324815d8c22046c0c68a0d0132063c4b78571032623ac0a28add126e222496c881a823b05940c6811b0132063c0ae8163023a16442ca8a09078e07920b2c18d0236063c1c585e30bb20e543aa874f0ea228340f28a1125461c9439c4163831a046c0c7896f013224a42ef83910a3a145c2908a07141228041e381e50292283c0b081630e0a1c1c5d386d50d3e27c44fb89370656030c170835310dd058e0a48a0f031a28340ae819311d6184431c89d3003602cc3bf88910cc905860c6819311d6063c4b785e30bb20124028872b140505262f18395029105760c6819311d6178c1ca847508e6283450081498c664a8a08ec099031a063c08d896f0ae2064c47589290306178c1ca88791042171c460924b251a1ae43da811d141a4a8c9a8863313a6280412282e50fcd047604c818d031e046c4b7811d0ae2064c47589290716176412481490d0a1ce440d8936829306340c988eb031e25bc1c585d9268a284439c869f0d42281c4f882e106521f9c457414391621bd208dc193031e026408c88e3029226cc23a8249031a050c0f2874f0236165c49485df0722060c1c585d90e7e233446788270cca18440af8737126e15bc43c8523136a0574383415f87161764987415d8d0a232496c88cf0306063c2b7872710f20cac28e89990d4e26b20a4c1430bc60e54951814526b5050e0c9818f01320464471818d028626cc3258649132602740398bb68287046c0c78099023224a42ef85d1072206341c18191028605244da8307078e268407b80d518261d0c1b741498326063c08c88e3132601cc23a82490eaa048c2cb89290306148c0a48879103e200444889c1045e19940b8861501aa32f20a4c18f0bbe064c0c6838b0bc617642b7856b0a7a26dc4d68739028a0524303864f013a2ecc5d8861309820ffc4d44143823602640c9818f0232238c23a87550b2e24a40c186510ca626ac03a8149028626d418383c7134226bc06a85171019050e29181428293063c1c585d90ade15ac4db89ad028f22f439c41438326063c471847504921d542ef81830bc621e440f85c71122212c35c8665088202c430886130772006420389a88237064c0c780990232238c0918929031a0dc41ac816102ba0d541a881e5132626843258307136626d423a850d00361dbc4c487e5050e06fc0db8c7f0e86224a04cc18d031e0264505814315ea046c1ac835503ca192c551411b831e02644d8818d1416178c1ca814315ea4a8c0a28af9066215ec0c8895b02362bdc29182e90452064c48a8183028e07942d1873f119e234443c879308d208ec578864d1545051e0c98915031a282c0c1864b0c922a8c578823b0b4211a43df41458716176439b8cc70e71050e0c8809912b6046c57b852305d208a40c789b1032624540c68a0b03060e2c2ec8395049211d40b18af90e7205240a28329065a050c0a38abf15062b8c00d8761149105260c8895b032624540c68a0b031e0d640b0815d06aa0d440f2850d15462b2c392801900364ccc524414582be11d412487bf06f605140a4877f15761df40ad810282bf09240af41638492148c17483310486057e0b2816302be0dec3bf8abb26b1090e198857b08ea092429182e90f7e171c0b0815d0d721df40a087c8823708a404c819112b6063c4d88193122a063450585df0722060c1c585d90646046c17282dd05c229245658abf26a20c1c57a81e508ea168c12187390e060bec57c86bb15da15ec290927a848706444ad818f1362063450581830d0a1a9c3508af315f215d428e8ce6845302640c68a0b031e0e2c2f185d9072a1d543a78751165e2bd40f28af92546191c55a411b81321714191811b0322256c0c789b1032624540c68a0b03060e2c2ec837b253a2aec96c82431492006c4358af304521ce457c86258af6206a121c0990b8a0c8c08d8193122a4d44121847515e917160c68a0b031e0d641a881e5060e2b2a191c18f013226c40c68a0b071617641948331157e22cc57c42438322256c0c789b1032624540c68a0b0bbe060c1bd929d15764b641218aed05f608a457985750a3a03143df815f0205090e55d877f0a421f9a114c6850d3e2be42bd87268237064c48a8245049229249a88af48133064c0c68183031e24bc1218117064623d404c85bb0b8a170428e85170a42148c5108a231432289c11483c703ca046c3128793048a09244ec880f1449))))) (q (q (q (ReplayFast.packedGroup 6 0x104c20a89bb1e7d265e2ac8f5c915f22bc4cb8f35089e104420b8009074e004c6ac88291dae07449008c3e932f265c76d80131e71265e248885110b24804000820f160923d629d8412915f3cf47a7844f082a104429d8417110322b424746c98316220445786c911e926062d2850a8d933d6444b84a509661b2426685e9133d1b262528897132e12cc5c889a10bd23afc4c08835050a1b24758849f0942169427692ea93431114212841093030f0c21b89810829267e24f8ebe932f3d7c2598ec6932714ec92f4991878610dc5758414931b0f541d292e5176925fe64a83a491033c444bf8f411eb63d2c44084cd13134bb47ae48819102228c3648edb000a356c4c2c3d725d11b262f482b50d921cec4758f5c93031564764497f9e823d6c26c888892fb0f542b7497b8ab222344dd841491031fcc4168880915f22bc78949798406066a47ac8f51e8525de13f924292eb0744916880292e328cc1d2418b83163d0247ac4b31d79230e26686c08ccf199c0e88d5a8317062c46185e91eba1d0c47a88e71e9a3bf478e855f1dd225be023830912d71db4911496783a60f540b449158bd2179c32a86270dc122be2598eb48317230c48a8f5d0e86239c29d855f115e225c0c58493109e216490c880b074e105c208844f1e763b9c184922283173c8c0c58f1a922b230c7ae87431e22239c29d855f122a12ac7918eef008e0c243b7885510121334133895f853e1b0248ac74311ce14ec4448493099a214442c86c12402000414f891491cf17a4473841292b70f5c0e88168927b10ac1c249378aca0262494c4db1111230e46185e912523d72497c4b31d7d24a63a188eb1e95248e0238ee8922b083c0de48f58e8623ae2ac888d11cf10ac5bb48e38a560f32461c8c30bd209cc1628f5d0bce1d0c79c844f12321974128823691870d5c44b88bf911222ee26d8eda9167104420a84170a764b3a457cef91e06062e2278411031610520b1c53b02c5228626d8b6d25a5225e25584ad1d89224e2558889892221444279205243222061d392a70785062e29d8417262505c60c4817082ab06240aa411d831204720a4c18b02911ede02387b68c7b17ac31e487b8c164cb2264c531099121be2ca8880903b06249a9481b88ca2fda407c5f713fd0b6e18f82da87cf0f941f3480191761042018c09900611fbe290887a8f931d4c3e4418388ee060a3f5c673164502be12480ae8fcf0bb499a4781807a481a3bfc5f111411d6e008875a883b118c20e43298a460ca20a3c5ff028d07ee34084a283f307ec1c781f88ec30bbc65147298b4a3382393c5f325f91c962f992d48d8319dc93146a78cee4a52350c60918011a6e1b28bfc8cdb14bc5d3436d86da28fa328c36d2661193617e89848c7314a467d463189122e4a311c2fd162d171634082768b7b1a0413a457b8d82187a2b7c4ab0a1b2ed426c8acc878f14ec26684a2878b19d4336437187ba0e920c1c5d50bb611e41d983b10bea131a057c475015e1e040c1436f89be0f021abc67b059609ca1a9c6750d690d4628f86130de50cc611e8664837f09341b181bf046d0cae2f38423076611e4208432985d21bca192c10709724a343d64323874e2db441741558a460ba40aa4321869a495a183d2310f3e1d7a17dc117133d0a1e30685ec848717f457442298cf213e425141e588ae10520efc3950706257a0c1c2490cc505c62918b0c82cb03549a54163882e104a0afc01d150105762b7854282930b9419041478bde1bdc31d414589b2346a08ec2e90a464ada08dc39107160a5a04cc18d031e04e461985df0722064c0c68183031e0e2c2ec81910132046c092811f1246237c08e897d0eaa092423a8145028e07940af834d0e6e1cfc4c088c9119a23142b7832525b2209c40f87270cca148c34286110e0e25fa0a3c0990236049408f8145031e063408e897d024e05740c7818d071617640a4856f0ad626040a38976829305240c78193031a237c23a82490eaa060c44b4161a5b21ca20aec18f0326063446f85df072217f430386090c0a1944327870512d602744ba897f00ee2ef45d48bb31736184c30a86c1240d05260c7818d0322248c28b852312f20f1c4bf4145831e026408d811f024a06342c989750b2a07941c585d90c9e0514192831f130225b439c86ab0d35051608d8099024a047c0c6818f0b2a07942c989750ca625ac1a4864f0322248c2c88979078e25fc174819311be04744be84750492049c0c1923f0c2625c41e2817119a6482c1de411d8132046c08f8125031a063c08e85950b2607943248974823b026408d8125023e057408e818d031e178c1ca92a3028a2604192856f0ea218440c988df0322248c2ef8391030621e443888c10fde20ec3938685029225c400e83e3073a05844bf93510e0600ec9af8b6482c31a140c6818f0bbe176434384cb12ed0526342818d031e178c1ca92a3028a2604308819311be0644491839107160524407897f12ce1a2400d824503be269c4b6415d831a06440c789230a42148c4b8814912fd047608d818d0132049408f818f0bc60e54951814513020c943a8819311be064449181830b7a11a4239897512e21924326814903ca25ac4bf834d04760ba45d7411b8132064c0c68183031e0e2c2f185d9072a24a408d896f11d6059408e89b505d205742de847508d2) (ReplayFast.packedGroup 6 0x3f9a635d20b125d1fc68e185ef2395077663581dd18de1fc42e352d5a1a217bc86652d38082011c71e52cf9ca617e473952b7a16a17d48724bbb82b62eea955c4b324a54a560218e4287330e641b7528da2ae17bc8ad528380820864908527b8bea39ca931d1770bea477a5cac4371729497e84385ef211949362f791dea4873a642f78e949c5b1d0c38f4e2b9c5617e4716523d884e2dda91dc1d3190d48be7c585f91f6948b68538f438bf244ca789c4af060d3c0e141915a9dab086495f4d1b89564c72183c03f05060c1a681c03f000133ee3cf880299cf12b42558fe6961b12b458648c1907e2302670c5f71ca533664978ae3106214ec90c8cf70825330612b92a299672afc2fc917e973b494c000841710b22e742094ca3895e4c7264ac4af246131f625592ee986700fc3b74c2f92ee48bc57a40838f1e020a609c80904c9303614089b6965f0f545974207840e0002600c27f008a1dbc90888090412488a5fec0450edd2fde6608ba697eb07f40d44bbb89be038a576c6fb15d92ebe2af8414974f09f40ce4b9385562e460e88b6f998206725b4c3d516352d9613e89b696bf0f5441c882f165f0efc9538b569547156420b8aa29657074c0ce4b29a30e2c8e2f7917e95eb074c57a4b039606201258bc53b19a92c362558fe095f31d0c32b4af78396313257ac2ab03752bce2e380df01c61ed416e810695e300044c8c83910b22642576c4f10d4d2bae2f3930a95c7136c92e892e959b17bc7ef4acb9232189c3534ac7992a4bda562c27d1ae52afe85a85f121c12ae61eb8d9a956b0f740ed8b688243214491e87a70242038a551c415086e327a540c281019d296e0238ee49493076c90a4a3f946a342a514c3d725b5289e3ee8d0a922b1d0c48a4a2587ae26f625589bc94470f5c25689bc94430f5c1df4a1f8966477a50cc4af195d283602389c68f0f28343c38d0a942312b40ed878981f60f741b887890051283e2f3874326122462506c3d903b64bd2505c4db078528269518658940f12ac2568fc49327136c4c9464189b6190498e4a05886e25fa501d25106e128067358429086e264c20949ff8ed64c724e2c4ad07aa26f61d292e5125f136c1e0469d8d3a1c62314c52509890bee2e485d30a09018e03180670b1a4aca076c2fb002a03b2110c5a718e103b617d80ed0c5208842528f410bd2127c27484f309421514333838b07220a72333c93d070a110c208422184423d02314cf410c5208860048f0104f2199c20b8411137a08841c789fe8443088449789c48ccf199c78849ff853a26f600489bc93fb105420885a50afe159245fc44d12790bee45f82fa93ef0bdc383416987ba076c0b448bf917e3d024ecc3330b8926f619e833b137a27da45fc9d9117d27de1c4833d067602fc03149f58a4a132a45fc629117d1e1e3c387da917f22fc7a049f18592072245fcf39002222fc7a549efa63a0f5c92649e983a63b0217dcf4105f627665db897b1eb90bee31482fa93a71d9c1df49a98bd2179c4d448bba476124217dcf4101da3d2c13c8f011e720bec788895b117600146ad49c987ae05a2444d2d7074d0bee7a588891e7103b617d80ec938f0f5c58d49c5844230ba17dc2fb1e8126fe5b68838937b01a4241806292db0d6c14d493d884a24f231ccd0300cd0bee31484a50c71062e0c582fb12da047c4fa42fb824a0bea0c5c999157e04644f840ed81da00540c549b786120992494c415167e4aaa076c92901da062a4cbc26301b2033a4c4c5c90b96132a4c0c5d50bb6132a4a8c7430e2d05ee2d5817a8eb71db413240ed81da1d6a177c2ef02190d06032834100cd1d6e4c48f408db7127c4df84a281db03b42928f410c7317a44cb84a081db03b4008839d0bd2142c2e485a5099612821b4c0070eb503b61ce898109ea13f42fd86111e0226cc07680070eb6042c265895106d226845db838486d32ae42f38ed5137a035431789f303920d661b4818081db26cc1ce85e925be03b436d83590996125c2c386c90e2e3d1a1acc6db13e6254456385a30d7618e436d8ac5158e0ca41ac8d50930317a400889a7130226da4d9c9b31d8a09f479149bf8afa132a4dec007002217a42f386e5137a13ac08549bd800e00441ce85e90bce1b9437084eb0eb61944265895113e62ae406a8ed48fb306745af87d89373160439949b783f6128429284cb0b92142a4dac45f0b4e16b40fd49298316005449449b384fe0a0c75b49299e9624a47a049b180223b52494c9291e7126be404882d10ae26b61d38163092524a60c589291357004476d49a98e861b8245dc8bb1e71239e3a188e6934f0b24139492f88fa019a457c2ff0b791f8e1eb83a48d9315f42c2841287e3074c1f8418b83163d021f8c2b503761f8c3fc418b8d920e742f485e71342062c25283f1089e1b9c20a85fb125e26941e685a5115e18a24d2c5e7134924be5dd84b3172122be1c284e9093d18a631488971e9918a6255892e87e33cec2598eba83171b24780818b073a3c4445784cd134e3ce41ce85e7089e10542088013079a17ec20b83ef0c520fc41d386590caa20a411585a9240206e42e78b0517e9269e4d085e7177a3cf422786e7082a0f342fd89a587de18a41c2899f8b521952457cf11115e3d6c4cf844f0026104420b83a71052480444e8edb0bce296a4cfcba9132e)) (q (ReplayFast.packedGroup 6 0x2eba04bc097027916362c68434934f0f5c57148f58556309c09148eb87ae07443d9440f88f2103a31ec5e90c79238e33e88ea917f17d4591487b8cf2269a34ec2ff027904960928557117d199e29a88e28ca3215458d8603899a0f3c1e6445ba40e480415943ef87de173a1dec22d008a485a092c8bf0a9a199a091d375041a485a03cc079024626fc975412380f2228425681231fbd01e603c8125002a4de48864125a32e01e603c8015024909460298026824b011c9af8b9c80f304949bc8079008e4e840078f1516f621649df84ad1f3901e69bc812500f1049e0e98cd0824b048c1de8125024e179c00785e9089e1d0c48c865d04a208dc1bf836306ba21ec34e89a8877b049409383238c1649da093d379220904969bc912282470c8c5818123024a22842568fd0824b048c1918125077a214c0938047160626bc6fb43bd82460c8c09380471606136c00089ff10aa20e4255853b1be60f5c1de8b1a8247011c191845b0cde17bc091445b88b60c8c093804713fe12ac4d78dd488b70c8c22d85ef024e23d46f684db07ae011c5b68855163620e429d83bd882e0ef421b840c88b70494301832324ee1de447a91f8824f001c092c125064604845819120824b0c8c22d85ef0cde011c091c8a106121dbc2528809151e4e3a090c4db05560494090812702461942092c2ab09b6499442a812526e926be1eb8c6a88b70c8c22d88f58956228222dc8a1095a4de47cd43238646005422d48538c062c4a22dcf0d10a6116c1918603162646ea429c45b236e0c24023876f101209941408fc686470c8c22d88531e1a4de43008b132251214e22d937900f10c8e88389af0956116c191912726f24442191c4ab224e12ac9bc804706120c8c20b93251e2a056c47a8852a20f26bc255845b220e449e1849392a20f4de488349af88b626ba892c4ad1fd926be78689aea21f17cc2f649afa6f2449226bc4ad1fdd116e4d7845b224e00548878611271617cc96a909b05561aec26b8f84a6ef07c40d6510f802a4e2c2f7896f008e4ddc8875127935e465c22dc45b002a4e2c2f78b6d135a12ac9bc911e8c870b4c176864288b74e2c2f9845b12de430a22dc45b271526b642c882f135926be4d7919d26f2442600a9112935f1de44d78015224e12ac8845127801e4efc42c8309224d4efe227849326a314ec20a51279016099c1558b7b1e2d44269bc9126935f0c248dc84ab135e44240068f3f0086494c0b19350935f0c2415589af04cd4ef625684ab1f9d0e5e26c839711594eee15682b2a7730f548ac53b7940a22b288dd11b131a44929dac0f901ed201e0238806872f10dc1cb53b387aa2ed49d8c835107248849d7ccb117a922ee26c88ba8e2310543888654a207216441784ab135933663ed880925f904963d4812501c5302e1ea8cd89607136c15793a10242049c0918b031815048626d812109293c3602393a080f3441c18484dd055e01e49ca853b1e1a0794881538b8bfe49da45dc8bb0922214442c920110164e2c14753ad87aa074c3d94b1985562c62516c18714594e2e13c8261271528b60c480cc9177136445d9226932f149437247a3835a06bc0f1821c89af12b41408a2d132e2ab426b880910061e8c416887701a2033c1d286910af211ac40e53ab89b212423b2c6050ec94ea622b88ac850f19bc1434079855e01e24cfc40b133e159208ac11501994e9e92c8490984f08441078c26a74b12cc56953a390162d6a9d0c4dd055e499442a87a92442038c0928c0a915b12b42088415082e14ec456539f80823852456c8ad12214e7607d80e0a737158c04c4e0980823822097c15b025d4d4690d926510aa1ee49109350840f2184273419f8fba202c0cf820704c924de1c185d907160c6449b5061855e41829cac04302b64e549325399853e03da9a5c04302b64d2c932539791362fba9cac7a901c5103e2ea85cd08fe1594207539389ba22ec6054997895a265a9c8c66f271f1bdc35a538d82a61d5a4cbc281132d4e2e93e81baa713162c21a5061a0020aac8304cf7879e33da9c3c67d0bd9485e1559216a18b43142fb85f323554e16401938390ee2b4a9c0c4ad14054dfe82385f3201d4df682585f7201d4dee1558ac2a6f3011c9bbc30926eb0aac99e40f1845a03c29b9c4b306e14dc62599230a6df03ec067536d87ba4bd29b5cf530bde3d629b4c1db174d4d9e8d4845b8bde46c2225c45b08960e129b2c22d1a254d8e2af8412a6c312b47e6535f895a3f0a9adc0411cb94d663f281ba8d571aac38c5353917e15542a58666a6a304bc06d8266a6971eec0974fc59f8a17bc7e0499794560e9c41787a51016265a45fc415117e104a9a4c363046d214e4298492887b2bf421e5345a33217bc8ca50c5a18217bc862533787b203ec0ec8028a66b12b45665331895e124a996c2f10e0d05e62f481789713074c5c44cb3a2da17e48674abf957e17cc659530d903e212c21f51eb9f6a17c47ef4b29965217d42f891ea8ca32c0c133417982f605e4328871ea2d745ac8e285f122dd45ae2f785f522d54c2686785f723954b5696a85f30bee471297ec19f04120992975c3d5125d4b6697592d8a5ef4a4c1944c6f98de411a978d1190bde447a975c5f30bee47aa96cd0e50bde438296bd1c30be6433a25bc85d096d493692691d698df17bc8254acd959a) (q (ReplayFast.packedGroup 6 0x24e408b831512b10fae140827d189e17642ef84c704be0e2c1c183eb124e14ec9ec4927831e270c249801f0ed50fae1c58391052e17642ef84c7072a12b465681a107d64c6a470c25f07160e4414b85d90bbe131c0c9818f072a06444ce84ad095e32b4664800916c224d449388e100360074489899b07d700541f549358ba2064c0c6818f0bb206440628141126a2e2c08c879b0ac6254a4cec18d031e26744f98119022e33524ccc0131975253e616825f031e0e2c1c18191062a0c244a78abd018a2662113c227126f174449b4be580262f7c66992ed196d2f7e00984fd19992d8e5b184fd16a9297e6458bdb0502338a4d3c4db09be33d2389c9a70e263292523c2ab056a32724f5c5df0bc6101c0c88c85168e324c5e983d903b2297a4d3c713194e0f645a4499f81ae48324a8c53b10a924ce0c68191240a48041e181bd099a4e6248bc0d901b624ca476c1371845210e303926c8d9f17441c585d907061b3a3bad201160d0f2e2e8838b0bb20e0c1e5473587160e5411246dd831a063c1c5838324f24b2a367c31b0ace026234bc22d0fc1179614181db12250f2e18a939a86a719dc4a8426d83b60764620426b882e2c6a03fc193031a01fa0efcd250c162efa0e0c22d0371068e20b92e103460704136826b0006077a136c39d0eea09b49ee85d9073a10541e585df098a19fc002841507220e2c2ec838306a61ce45bb89510c9e0b6493681a704e50d4e2ef83910bee0d4c66387650e090f2e04c85df031a063c1c585d9070619f493c8315271e07ec00284cb113e0a3400482730dba1cd20e0d2e103460e743ba84170bbe0e440c6818f071617641ca8383038209ac20a809904da19f493c8315271e07ec26585f711b60a341e581fd04e64e2c07a873484db02642ef85d1031a0e2c2f1838327b509ae1ce87750ab2347a0e0c1c103bf33b4135801f03bd09ae2ef85d1031a178c2f281c703bf00044178a4717c9071e0238045172d07061ce8775001e115c20a800b0a762d746628c09134e33b20d1c00d25c2001c1ce84170346077c1358697002a1c4c0e085e9034e071c36741c1873a1dd41ca83830bc6077c34b8015254617440c6818f071617642f681c1035a09b442186550e22267c3a58d31026909b604c826d27b91a5e00385df0bc61a5c00a84008d2f079c2f981ad0bda177c1c8838b0d2e1c92135c1a303be4b84003839d0bbe0e442f1826b002a17cc20085ed269e1c94339870284d7068c97081df038e0e5400384170bc64a8c00a871304d617a40d386cf84e623b49ee426b8ba20e0c2f69387269e1a043a593dd108619520d1c01525c2001c13585e70bd217cc2fb81a30d9d23b600f8b1a8d9f177c2ec839d099600440e483950bc64a8c20b86cf0942210c32c46cf8e260e8c417829f0d9e0b24000801f27b91c4e99c8b5907ae32fa367c39d0eea177c2e8818d0bc60e8c414882f0002007c20a85e5086e1b3c902889d077e33346648bff17be32ea367c39107160e541c18bb316b22f846028d0719d230c40218ac884d7178c1ce85df25c2001c2008391072a0e0c38992a30c12079c39285ed035a072400886cf04d60b5a03fc9eb122e242403f88ec922f064c0c689168e2717441c583830c12196432b85ed108602643898317177e1d2a9efc53b05fe02629eec5df0ba206341c585e3070602642f28314a7b7179418d53d9862a026215bc2b70de54dde2f99376a7af094c0fe53d586c20c6a1f5c3eb07d207f29e9c585098d4f460f18289035a17a413952bb87b2187c95d83c086a70a342fb8352a5d30f5497443658d020d7c1b253cf8f3e4dba9e6d3c502194ad695a83c093b30b244ec887a93e318344f8473583f64e3c29285ad0a15151e39a87390a8e161c9c753cb8a161b6a9e4c70519de14bc24f53c7800e005420153c58a5614c424f53c38a5227da9e0c259018119862f98660a77f14942c38384a50f167c3a78249250d2c9e2628b27098d49ae186926aa6b315b4960c82110d2150a220c3bb088132ae3328cab0e7d2cb6169929b05b10976001825c92db12342a048478bf206aa12ec48904b920f694f935885f3094c17c46c7867a4c1220fc6ed07ba2cb2026c1d307aa327c96083bf12fe20e42b98cb103720e4c026846d083e211c448883c86ab0d540b743018082481a175c2eb12d9075644e9201240a136415686c71769048e116804501421dbc90d81230fca1fd493482b30372084c915808105420aa40ea8309060216841bd87d102d90ff630085ec83e715f42d48384817702ec0f983fd007504be021812ea743297426d90c6a7271a0425189f5271f1a042504f158d923c529bcc57f0816159a88bc289057a4c92607cc0f01ed3e5633d82c90c1a1ba2692c5c51a4a16f25f3cbe721ee43f42578f9097cf445c5f38f94a22f12cc2569116a6eb197432d85fd25454cee09a836586ca09da992c68104e54c062c492b2a5ab0e24959425d84ba02f2407c675051a09cc407827480531e0c0e8933b005148d6339849f0bea2c8a894c6730941449e032847d011a1d5a883c6a710221b0417885f10e0d3e6e2f584130942128c2c28f158a4a24a2786c3d9072518a62be84970c5133462be85250b4a0e12591cb2307692e761af831696470edc97184a096070ed41d9852526012a3e21483b2937f17bc91a49af88a2) (ReplayFast.packedGroup 6 0x1de4099407f8bbe064c0c785e30f361d5c672807d08024b8420581a7174601fc5df85ff0e2506d61ca8383002208dc66e85df0ba2064c0c6818f0bc6064403881b50f360194002807d0816004c07a8c5d17462d242008963045a01fc00e890a836b1cd40da431790aa2ec20dac1910bbe17440c68071072a0e0c008823719ba064c0c7831717362dd40da840b000a03d45a280a1052723944808055123506d60088193031a001407a8b45052602840da891e862f06442ef85d1031a01c41ca8383002208dc00980f5036f06dc5db42938326063c4ca890b009e29920dbc193031a063c116899513da242c5328075009e28745bf41a3845a06da08dc11b034606340c7838b070604d418b855f1915068e08d8193031e0a4c1e5849b0f36068a24dc11b183a0a4c647853b031a06445bc8d03186621643f28495099a03dc005829f00222e7c1598c588933046c64b429382360a4a18cd2490f72486a149cc8b0ab232820d1cc8300fb33940d1807c844f1e6c66e411b800a004408d825f07220e0c14982d50d76089c5f2429386320f3c113811b0026002c5d48c5f052606340c880f70932007c24b8bd90eda2ab41318cc904fa31140d08713198e334a24cc18d031e026409b82ff1846010c99e43198236004c1138c5f05262d2c12f818d031e0e2c1c1819109321b7407b8937122619f424d8099026e0c6249bc5df0722178c1ca840703fa2552489c5df0722178c1ca85fd15d217b420085f303ea255236ec2270236004c07a92ed19a512660098227196d0a4e113811b031a064414f82ad17be03da113c391044e046c0098293000a00443898499003e097c0c6838303221b7426680f7053e0b5441284a50ede00043f2882f074a31746538b3d16911b761138013052600143898499003e20ca149c00b0236126414980110322063436e80f7099a13f42fe85d107061d2c00f8395241a10dc11b865c8dbb004408d82270bbe097c1c8838301ea0b5433c87790db50a4e00285fd023612642ac86dd04be19f40088cc70bda17cc14946dd844e177c2ec8cc70995126612f838b0706026418a83eb831a063c09b4227800a046c113801304be0e440c6838303220fac36e849701ee004416a84990bbe178c476c8f1080d1b7608d825f07160e0c04c86dd06290fae12f811b07d6209411383cf07220e0c00882d5031a064407b84cd10650fae0c6818f07160e0c00f8099026e128433e831885a31db45564293872a0e440fa838b0526063c0c88c6317b6311c5a88a5f03a2244a113ccdd0022046c0c68191044e13f433c80f709461fac002829f11da17e416883eb101123b612f838b07220a5c00f829f0cf20e5447881fd035a1db41684227844e004408d825f072206341c1819105aa03dc47685d10bc60e0c24b855925020ed41d8874b08162baa476c38b07064f623bdc4c116ed0fae00f876e85a3098c13382ff01321564168827d17e10b461c8838b072a0e0c62b42278236097c36e41c787b231b208dc11b04be23b467885df07220e2c2ec84c7052e2f74140894f11da046c6788bdd050206340c78135026e0bfc00f875a823723b40e383b904be177c1c8818d031e0e2c2ec839507061dec00880050236131c14b82d105fe026409a801f044e0fac5e78b39179a09fc499c1d12429243625589c887d70e541c881f5095e0a044ce8a3b18322d040e88c16844f177c2f185f90be6089c1ff8713095e0a0456042d18236001400580110ef623b40e383b904be177c1c88193031a0e2c2ec84c7052e0b44257828107d62674486826513e630645cb880500ea01cc49942d187220e2c1ca8383179e2ce41138bcd04fe25d4911422796720e0c1c5839507222f3c2ef85e30bf217cc1ff871317ae07f45f084ab03b2293208dc00500221dec16888ed04be0e440c6818f072a24dc09a813705fe007c08d83eb12d62f340d681fd2716089a1f5c28107d5046e12f811a8ef7097c11381c70772177c2f1877b14961dec168938b038e0ee42ef85e30be20014200477b838e23b4168801118ee1aec12f877b271617cc2f88c4f195a2fa4256827d12b600145b0477b98ee034c2ef8391031e0e2c1ca81910e0e34040028b6103fa0f640ec898b1286294c29182e90de222c455d877b052e28e24a9c4cd10a923b6476818d031e04dc4a9855f19b9254e12f8226926f097c49ac811126d249e59a83d917650b4612f81c70772004416848ed84be177c2e8818d032223b4493807091db097c49b88ed0022002c408825f126e178c1ca83830bce4a8c11b8af891db097c2ff85ef24ee24da168c5df0ba20e440c683830322140c16a80f6838f071c4cc85df0ba206340c7819100262f6416880f700e20014266800b175223b449a813691db2d2c2ef85e318462dec021877910b2101c65f84912702129465285f507690b460098bd9038e097c14f892705a2317c0c6818f001600145d48b4b12a6007c02188ec92a71a14932876f24421f941318b3d04fa43143b2492787220e0c00882d4838f071c0098bd891c30fa494041c7838e249c14088e0926b14ec00f8854924f26641f588e1802633221f5c18d031e12bc09a813705fe2c5a0e3c25f13320fac6118c37095e0e2c1c18315001e02640e3853b195d0fae2ec85df098e266412f818d07160e0c0c888e1050233241f580c30192)))) (q (q (ReplayFast.packedGroup 6 0xe2c099867b0bca0a54182860b09f207ec3f586ad053a16f438a88f112111ab603e860b0bf22efa182c1330bca01f433d88f1052a0c142f18a0f10210c1603e867b11e21ab42f18395136a18143a192a306091ab62ac92ed271e13e4209807d075a1ab493642958bca04cc33d807d00de177c2e885e30fb223c430288110e861d3414a8aea91af2c441d847d98bca17442ec856300fa0e2c2ec881106a617d439c471380fa0e440c9818f07160e541c18cd70f362e122f2c1330dba0e2c1c188d700fa17e42fa81330ba20e441c585d90706159414e8712852b441c227850483ef0e441ca81ff07160a540c78191168e310c6498c9b0bca2f4a099c1331216001c1ca807d0be20e2c2fa83910bf20a540ff81f7192e312c13f87d919fa076c5ae47d98e6a06340c8893f0fb203544e741f780fa17d468a413387060e2c18a8099003e242c2f3807d0be2177c1c885f50e0e17a4037838305a61b9426685f9072a07dc2f192a30e6a17442ec89a90aca13e40998cc9188a321462f8c2f197d04ce39a8193032220cc90683cf086e00ec32c81330456485c4f5490ba69e24d20dbcbe117d21bb45f6407d80fa06dc65448e980822dc246ac9ed01aa253202ac05511a9234e0c9818f0322013c492805311a504a639a92650f7604a203ecca90e6a0e2c1ca807d009223a4485815b044a237a485cd1f19ba223468f8cdd26c623a403e803d0e6a0e0c1c58391072a300c20884130a76242c26d844f1845242e000885907060e2c1c883951806123c2568bc691d301f468f8cdd26c61cd41c8838b072a0e0c4748b97001e104c020888d184614ec46d8c0291d301f401f8d1f19ba2234208843712162ec40078cbb000220e41df83d711d1242e66e8411089e337439a890b09b64c845d4490b99ba104c29d807d007e215203ecd1f19ba01f4485932116cd242e9b18b7107220e2c1ca838316f62164209853b0ab22e144888b6a91df006c04048e980062d5246fc8df11d1013e0c78191009e24aa46cc015046d013e0c981911292013c46c412982b604a49ef812a91bf064c0c6818f11be25cc02788ee91bf064c0c6818f00aa014c46f49098e0e1b7a09ac38b07060c6c09a48f989ba2152474c193031a063c4f0896900a223a247bc18f03222494028894891db32ec36c8c2291cb0f5c1c9412b82b604aa09ac0990ba206340c785d9026a159246dc4db10a9235e18d809880bb314c02e477b83b2071a39ac06f18111c4e18d85bc8db3156c1f541a1879e0682356c67700de177c2e885d90a0a125c36c877a8a030abc63d449b886e483224cc06f17e6137c61c440189b626421e5c4ad26510f2625292c684db07440ce41c7a41206e208dc4ad24a501fe6118bd902822dfa038c5fd24d901be66e807f01320e440c9818d031e0e2c1ca8383001612640088013000a04dc18d867f082610040fe806f11b601c43cd85f9079101c62ef85e3080e0e441ca81fd082e06340c78137070608dc3898071023606dc62e81d9169106de2f185d900fa10d208dcc311766329c5f08d0100864aaa08cc11b04da31b2038c18d031e27544c58a5100e204645cb40718326063451889d500e623e2037c07f01320e0c1c5818d031e126409b831b08264b8467285df0026178c002800b0cfe10542e88401080e0e5400882370bb210d403885e70c0a193c1da871716ee1ab426082730a060a7c0378b9b177a2ec45d484d9036d01be24c807f01320e0c1c5818d031e04dc18d867f0bc6002c009841500e2193c38b85d908264b8467284350bbe001420084070bce0ed45bb86ad04e60a7c0378011038d01c61ca85e30016126403f809907060e2c0c6818f026e0c6c33f84130ba2100495185d925c2339421a806f0bbe004411b81910bda195c1d68743094201c414f81c7079510062fe935687972e6c5cc8bb316ce086409341c788b631ca0dac5fd221d069e41a82850ff104ce62f81c71689046e0e881d9189101fe005811b0022337403f855918fe1a042ad83830716156418d8277053e2f0400f845a80ff046c008818d032201fc26680f70596004c0998c6718f6136462f41338322063408d807f099a004c07b82cb19da04cc5de84d9175104ce00f8191031a133407b829f08b501fe08d801119ba007c2ef85d1031a06440d3829f01ee01c4002850106ae04cc9058c5f072a0e0c11b807f093504ce08d801119ba06442ef85d1031a069c14f8071000a03dc2808357072a0e0c11b807f0d7614ec0998b631696497424d41338236004466e81910bbe17440c681a7053e01c400280f70a020d5c1ca8383046e01fc0da867b0326178c39a8b7f045a02840998401121104ce0c98395070608dc0c888d700fe19ec1c883cf026600841e581fd11ed1cd608d801119ba06442ef85d1031a069c14f8071000a03dc2808357072a0e0c11b807f0e6a126e24d83c28e6b007c90541b58cf6007c5d481b5106506660e88198836b2cd41e7892707ae0f2c5d141a7872a0e0c08d8011046e337400f81b505960d5c009800500fe069c5d4920d093710dc33d85e3072a1814208865926aa4a8a0d3c67b0bbe178c0d3840191da10020d3c395070608dc0d3813309361b763028bbe89370e441c58d84879717fc2f89355076504ce33d87130c0a04cc2f641a7832606344878a9d00e627e2099c3910716) (ReplayFast.packedGroup 6 0x12de28884b710e1173e2c9846326b10dde05f83770122024c4ed437793c6023c53142e1847a4cfa0afc50f0b96176c0c484cd02be030c0628a7514d229c45358a770b22047c29787550b8e21c453c87c70f6a4a4c41d82e90c26053c1a880490b9e041426f83e082bf143c2ed82e10032057c54b85d70eaa02fc0608049111e16742cc89e701222a420afc0190a1e176c0c4859106ee221c2e380490f8e03043fe815f11f90dde3aa8a85023e04ec5e442e18a1e06242ec859105c2171c3aa8377150a047c04542e18f8e1ed43fe810705c229a22ecc50f0b9606245418a7515122a5c17087550116041c08981170f621ed44ef8a57103605fc548806d0122240c2e8c2490161173e0c480190182173c2e885d70ae216442ec87531042492c2ee80c314d6007447d45dd8f92034c06b814d022605f44ef45d9951a007448345d79512007448145d18ba22a2c23a88fe8ba3007423889048b9f2a1c00e8900852f169c2be84bb052e01fc06a8b0882570504095450b837a2c740714501900a21445574499a39609fc867444b8cee38b21f7c3f30765088624f822109450e6e1cd849e87d726842a5807e87cf0764993401f803e203a1cdc01f16450e5600f8b028723007c9df438d803e3c521c5c01f12510e1600f92348707007c7cd41f3803e07ca18bc01f19a10bae00f82ea854f007c1f74125803e049214dc01f0f450a5e00f844a852b007c9a94293803e25ea12ac01f1279089e00f89a4843b007c10e41ff803e4b8a0fbc01f1375077e00f92dc836f007c1f34193803e20020c8c01f0bb9063e00f85d6831b007c2e74135803e0e6a06ac01f0719026600f92bc80ff007c1c2407d803e0a6a037c01f00c2104420a83a919a20f3202fc01f00c2017c09940618846104202fccd10829015616592c480a7018412a401f80fa063c0c982270bb2007c2f1843300fe1b6467680530269013e3068bbe803f01fc06a818d009e007c36c8bac803f2ea400f87351762136c04c853b062d013e027807f00aa1b645c04055809e2e0c0c68b7f00a71cd426d801f12a20262027c18d00fe01bc2ef85d107160e5466e86d90132141429d822500be007c39a88df009e01d44cf8052809f1cd446f804f01ae064c0c78292809f064c0c8804f00aa234a0c6c3b9026b017c29d809881ab4c8466e4053809e014c47b401f803e026202fc05f198a035466e41338c0233ca094c60b0dbd035600784cd00fa178c1ca83830c0e113c1e6801507d208dc504405f80fe044c66e805f11da01f40c781930f36257442a405f80fe337436c807d031e064c3cd87350012003c02f813501aa04cc07d8128826b01fc36c807d031e064c3cd839107160e541c18855170904ce03f86d9001e01f40c9818f0f36017c18b80a100fa063c0c9879b001e017c0c8807f11ba157c42a807f0db233e2094c85517b9046627c8c3481ab21545aa409987d601fe03f86cf00fe04cc69780d500fe334c39a811900fa063c0c9879b00fe137c0238833079e2e3c1c885df026601bc2e880d50a1601f42ec807f07060e2c18d80990aca1fac38187350ede228c3ed818d031e06445f88d2b02823b544968a1b1346315407d87f905b2001c3928dea823330f403fc13300fe0354611849900fa063c0c98cdd0f3604642ef806f0ba2142c9768af1185901fe0998d190266177c03785d101aa142c66e807f25da1cd403e818f03261e6c08c818d0252269c3b7920d0fca10dc04e822b001a2c14639412981aa331203fc1330bbe01bc2e880d50a16337403e818f03261e6c08c81b7026a01fc39a815b00fa063c0c9879b031a06445bd84df02522164419939512760a9c97681df02820314248871283bf06340c988f3032224ec1c583950fde08944f2413580fa063c0c98cdd0f3604640998134836f1cd403e818f032633743cd81190266177c03785d101aa142c5d48bbd09be00049768991176104d65c68bbd17da05040944119808e23a203fc0d5184601fc0948ba881ab04d41c5838327b20e0c0378133072204d416b819100fa00242ef85d1031e0e2c2ec839503be159c2b1867d052a1c14303874d0bda0a5c2fc81ff002a046406a872903ee14044c38a45128228dc06181b68a031cd4523850081ab03542f24295852a01f20fac74d0e71077e0ef85d100de177c09985590a0e07d2182c3cd24de10420fac07d0bc60e54303844f079a0fa420892a307561c442f641df801e0e0c09985d1072a1d2c303844f11b2197209ac07d03be17e40fa85ed0cfe1a0409a41f599ba01f40c781930f36077c2fc83910012183c1ca860103fa06ac1c5822481ab035439a411982322d645a181d31689077e2e8806f0bbe04cc0ef850700fa002439a83910bc60e541c181350cfe005416c81f5001e181c12182372546196421b83050bca04645a08b3501e22d122f2c735031a06444e84305872a0e440fa8735060a179406ac0d501b6036449845e5836604645a240d58e6a06340c8894501aa275a182c735031a064446a8735031a064448b41df826601bc1c5838303be0c6c00a8d2483bf01f4099806f07220e2c1c181df271e130418241df80fa04cc037839107160e0c0ef874d060b0a748fe932483bf177c1c8807d0d020a54382806f07160e0c2f3860f03be0b64387932524520a7214ac60115d104ce03e85df0722)) (q (ReplayFast.packedGroup 6 0xd2c06181648317163c53485b10b4a27740c5817f869605ba01cc3870a6a05fa01ac34506860cfc4c7833914d20e1c18e83890ba6162c39785870b0229b453a811f05de1f043e1813114ae00d40bf898f14e2251c01c8069018100e600c803710d628ba01ac98f14da00d403588fb00a238a201ac0c3022200e400c8035145e23ec028846f048a02ca177c14f029a014406188fb02ff00d408840c981fa0d0c19f80a3018a29bc19c8a6906960d144c78117030e0c743e587d12496233c0a7814d110e05fc535818d00fe162c2c38a6d14e2014406488fa831b14b429a80c282ff0c7407e834306720cfc5348345131e045c3e5924b029e012434180a3018a29bc3a981870712147c2e3847308d623ec53680bd0b16115c21940fd86860cfc05180c514de0ce4534834b068a263c08b83890ad217042ba857114e229d42d3831700fe29cc298852d128e29ac06b82e902da1f3409887a30032007447d808d017d028e1a18339067e29a41a58345131e045c2e685db014615e42b88a6d14ea0634241848108ee29ac47d8a7714de184c03a816f0da61f3a051c46106860ce419f8a69068a263c08b8753030e0e1c39080db0146270440f851f0a2a148c5358a73128e11fc3e2817f14d9028e23085d514d20d2c08b8753030e05bc051924b1042147c28a8a6b14e604d42438a6f00ea23ea051ca690696045c0b7816d08c2036c2528753063a053c0a6803d00e61dbc4a3889902e2148c07e86d1014622c447d8489090e29dc53586130d261bd206dca69022e1d4c0c3831d14e2146c41085c724961a0c0a68073018503161a18339067e29a41a58345131e045c3a98187063a0e241778a7301b603143de924b118a27040b7806d00ea23ec05f801908ce29c428d80e51042251c232803514d5119e1a18339067e29a41a583910b5e05de39f8a7c81b70cfc1a182ef14e60d144c7857501b6149453840c5867e0d0c1778a73067229a41a58345131e045c3a98187070e0c740a680c514e2030c28d87c500e6034c064880111f5031619f834305de29cc19c8a6906960d144c781170ea60e1c18e85870a4a0e442d78a7d018a148c4a387c501a613dc0bb40c586860ce419f8a6906960d144c78117063a0e24062873e85df0d0c19c833f14d20d2c1a2898f022e1d4c0c38387063a0e2428a82ef0f962704341924b09ce053c40d881f009229ac234846708c623ec53b8a6d0182188c2c5872a89cf0e241c3833f06860d144c7833914d2045c1a582ef0f9a218c28a837d0aea15c45388a7501b6172c298852d128e29ac06b83bb09ce1aec35e8a7d0e161d2a06dc343067e0d144c7857114ea15a406d807e85df14543a9818702de05b4036807501a6035c47d8947017e00cc00c8035145e29ac30c846507760f8435988730aea2f8c53840c5830e2324467924b0fa221e40a7816f08d2012403680c481b70d0c19c833f14d20d2c1a2898f022e16942d48a7314fa1af43a088cf0fa205b406980db01ae299c177894682eb01fc2c780d302ea277408b834b02da1f343e88863119e221c53787bf091613dc53984a30a2a13940f986bd14f9221e2c785b30b5a29f453986bd24ad1efe03f858f02da1f4446781770ae229d418b81f314e629f435e874082ef05b43e5924b13821d4c0c3814f098a05dc40f851f0a4629ac4a383a9022229b401a805111f505de232846314d60ea453641758ea6163c0c3817702ea16ac2db85b50b62042453a8a7d14de29cc2b8834d0a2a1af477992570026233c83f843910f1097634f870282ff034c1a18339067e29a41a5816d0f96492c34189c10bb611842ea8345131e061c18e8579029e014447d8489090e11f453b8a6b14de1d5440d881f14e6147c2908a79128e1a7c17e84fd098d042608b811f13ba29d42d5817e81930c743e5924b029e012434189c106860cfc06484a501860e1c1c48109022200d453585190f3a171c3aa825d14ed1e761a1833f07121184235847114da29dc311c58b17d60fec21a41098bb614dc29a852b018229e45358a7300661d4c517881b05ce29bc3ce931504722982039ca690696045c0c28387063a0e240b6816f01a601b408681090c461f142ed850f0a6a29e45398a6b0ea6036c533807311f600cc05e8a2f00920b9c30c814f0f821dc43e3929306f6206c379823914de1af4530865314f901ce3a9806d14d20d2c08b8185063a01cc2398a611042492c0a780a30f7e0b9c0df8a2e901f11ac410924b029e012402880c5817a23ea061c0c3128e031453840c38192030c4a542d584ea0b52406c073047602c2171c51b05c520060c2846900ea1684406435f86be06023f7c58508fe01fa029c48300a50bf629b82fd0e051b0e36192568883166422046d18312148c43c45d18eaa28f2181c6d10a5216bc181447588ea17423f5d0c30fb3086474047b588ee28523d1c0d702090c0e1818cee84374a74948821a8f37104439ac0d508251ca62148192870b13041c2472588f201fa389cf7f03b23e22388c1d31acd1b6689e83d907ba44aa171c68b05c61bc2367c309212d1126224807e8d5b07440e3460f94aa42c486d84b31f0d17962a584128bc717942f18ce7143d17968bb9187095e3ed22f1cfb519ce3f5a2efc5df04fa3c0a2efcfa504fe3f9a2eecfab04fe3fba2ecc463087d175e73483091c95) (q (ReplayFast.packedGroup 6 0xce4534869500421aec37d86cd00fe29cc2c585870b02144c03aca6d14e229d4235886e80430d0c19c833f14d20d341a2898f030e0e1c18e8afb0e060bf4539850f0a5e251c061859b14e2008417281490f32041c47d8049026218c43ce8870807318841c4804b06fa01d401c4089867e0d0c1c4837d0eaa1d3c3a98a7714fa29e401c804b00b6188403ac6fb0e961c242f6405b87124a8a025c627254500e61c3837d00fe1cbc398874b0e0e17f436586270bd900d61a1833f003629ac1a2898f067229a418e83890b92172c0a1803514da012c01c874f14fa16dc04c85a902721034615404b8b9617241a1833f070e146428f85130a4229c453c8a73128e1a7c12e870709fe13d40878723098500e623581430b1e061c40785c700da1a0c0bf89dd0b564d6453a4035867e0d0c19c8a69068a263c0a185cb0b1e172400d8a6b030e0c7420b803511f600e44ee834b0096234402d80750b8e1194537809902ed01d619f8343067229a41a2898f0286172c2e48a6b07121d543a7875314ee29f453c80990b5216bc9518a6f027229cc31083bb079a309202dc5cb0b1e0d0c19f83870a32147c2898a7114f229cc12e85af0d76495c53e404b863a0e243e38683029e05fc024806d017900e60a1858f030e16dc2da85b114fa29bc539874f069a119440d851310f220543e388cf0616053c361804104c6016c3c58802806b0cfc1a1833914d20d144c781430b1e006c5358187070e11cc01a8039128e148402589dd0b5616dc53a8a7d0e9e4b02025c5cb0b1e17241a5804b00ea29bc04c85ad14fa29cc3a780d71a4d012e0b787cf1382295c40f8379016100e61a28343067e263c19c8a69003629ac1c3803508e6163c0c383890096277403980390f9e032452b8a7908ea02c453b8245269a28ba025c5cb0b1e16dc2d8876114fa29cc533874f069a144c46386c2807311cc2e5858f0b92061c03a807314de270404c85ad14fa29cc3a78513103d00d62e5802d80320074088894680370d141a1833f131e0ce45348387063a00d401688fb003601fc0a18039029a053c024805114da012c00c81110e56030a025c31d067e0d0c19c8a69068a263c0c38035005a23ec00d807f028600e40a7804b0112163c0458a7d0b6e02644ee8a6f069605bc23487cf14ae11d44068a770c962982045c31d067e0d0c19c8a69068a263c0c38035005a23ec00d807f028600e40a7804b00a229b4044858f0e9e022c2d585a703fe27745378a73268e031423487cf138229e440f8a570a22145c23a8a71128e29dc34f86330c99022e19f8343067229a41a2898f006a006c03f81430b1e29d42a1834306720cfc534834d107e233c39f408980fe163c052808913ba16ac2db85b114ea29f4539834d0a8621b441f8815119e0c2c3618ac2811301fc2c7834b00ea29bc09a80990b4e29cc53e8a750e9e150c4368867107e1a0c40f88cf02da134c92b403994d2263c03f81430b1e1ef446289c110ce00e404489dd069601d40b68a6f026a02642d38a7314fa29d492b84dd0a8102262c785b714fa0d3439f40398f7a219c4e088c50f8e29a44c781430b1e061c0c58a7302fe27742d585b70b6a29d453e8a6f0e9e0d3492b84690a8213442e3401b867e0d0c01688fb006a0d144c7833914d20c741c4837d0b96143c29985270a6a063453c8a73128e0ba401c806d00360cbc083804900a21ec45368a5708ea29dc95183f7086900e601b814d0f8204c408187ed01a606044ee40378226042200dc33f068614d44a3853314f20ba43a9852714e60d144c7818d0a1e172c0c3833914d20e1c18e838906fa01b400d8051014e02a45368037029a1ff4089811714ea27740be80d30f9216642cd8a6f14fa1c2c9bc40378f821dc4925813106f620843f683490b322774530809b14dd006e29a8947003628bc00c853314f20ba42938a73031a143c0a887bd0f821f0c3b4813114ae040c3be80d914ee299c31b933303fa29840d88349047608ba016c34506860cfc4c78187067229a418e838906fa00e44a3802d0b96143c2998527031a29e4539875305d200dc00c80c1017e01240a887c10ee21f1c09887ed13ba023c0488a6114de0d24170859906f629dc2e3823908c628bc536863717d500de174875301160cbc0898117009204244ee80c1011e05f401b8a6101a628bc1a4823902a900b619f83430072251c01a8345131e0ce418e838900fe00b441180c100da006401b8a2f05ca059404480c282cb29a44c781430116053428b87bd14e627040c54143822e047c4ee85ab14e902261a1833f071200b40608037145e0064411803500fe00e44a383870112050c26583a90e4629b43838a790ea6148c245858f068a0d0c19f898f030e0ce453483890e664a8c2a88a7714ea11b408f8bc482870cfc19c85bd05ca00d403f858f068a0d0c4c7818714d20e1c18e838906fa1a14396869f0d32130453c84350ea605d42918a6d0286184437a88b110f2118c22e8a6e8287148c3a982e50b1e0ffc9518a77002a11b4123861505a6077440e82a514cd0226172803500fe163c1a1833f0712131495483a90e461a1434f8a6d254629e453b87530c2a148c23686d1028500b6016803500fe163c19f83430072251c1a2898f067229a41c3831d07120df405f800b001a02240078069165a27743ff8a67022e) (ReplayFast.packedGroup 6 0x2241a2898f030e0df453c8613012621e42e3881f116222443e38867013229cc04d874b0d7619941ba86f281370d141a1833f131e0ce4534870b14ea047c4b64099868a0d0c19f898f067229a429580c30ffa3f943858a7481270d0c19f801b14d6008453b8a790c26024403a8a7d00b600d40448345131e0ce418e838906fa024c539852b01863f943858a750b26029a049c343067e29ac53c86130a1e174c23885910b32167453a8a6f13ba1c2c1b686bb0ca62984198888b252602a4377409186860cfc03a8a7d003629ac0108a7708e200d41be83910a5e026c2988a7314f21c2c4a386130e961aec92a881d047a1664530865314dd01d61a1833f004229dc01a801b14d601d403f80910a5e29e43098098812300d403a807f06860cfc00d8a6b004229dc2388089068a263c19c8a69063a0e241be809314f2184c04840938a1e061c294853714e6251c061859b10e2171c44781310f8e01240a68113022e27740be80d30202006400e80c111f501d601a808906860cfc00d8a6b068a263c19c8a69063a0e242c585870b0229b45388a750a3201d2048c343067e006c535851f006a02241a2898f067229a418e8389012201fc2c5858114da01d453a409186860cfc04c8a71067229a41a6801b14d6147c0108a7708e200d40448345131e061c18e838906fa02f4539852b128e030c064859f0b4629bc4ee809114ce1afc08e8329049208f445488fb14c2492c049803702990326174818710e205c444781310492012408388fb00320302054c6850e6502661a1833f003629ac0108a7708e200d42c3839100fe29cc298859b0d7a20744a3405b8c220d0c19f801b14d6008453b8471006a02241be80a90b0201fc064894700b6026453e8a71072214bc5398a790b361af440e4099867e0d0c00d803501120084054858100fe03244a3850f013229ac53b8471068a263c0c3833914d20c741c4837d00b629f41a680d70a5229cc2cd8ada81af29f41a685fd0c2229ac53b8471030e29e4174923f0cae092447d8093017e00dc00c80e48193143c1a1833f14d629dc2388345131e061c19c8a6906fa14dc2958a7914e6016c53e80c5869a02f62cd86bd255d02a604c861106860cfc53a80a901630d0c19f801b14d6008453b8471006a02241a2898f067229a41c3831d071201fc2c5858714da29c41cf851900ea29f43298a61066222443b888170ffa0f8c0618019022102a61a18339067e29a41a2898f14ea047c04c84370c22006c535802114ee11c401a8089030e0c741c4837d0a1e026c53880a70a5629cc24685911789029e538850f14d2263c53a811f14d629dc2388187128e030c0af87fd14e61f0c9258529104e208453c8add0662165c07288fb00320dda04dc343067e006c535802114ee11c401a8345131e0ce418e838906fa0e4404d40998c220d0c19f801b14d6008453b8471006a02241a2898f067229a418e838906fa29bc04c8a750072161c1c8807f013729cc298815f128d02662fe865500b71604385874b028e1cca01cca710a3211c40c3811f0b2621e42e388910f8e1fdc56e87fd029e28bc47d80c3009200cc9e04021806a02241a1833f003629ac1a2898f030e0ce4534838707120df40108a790a3e00e453e864b0c922984537846500b64a8c308809914e6026c53a859301b6171c4ee87c70ffa030c052c0e90f89026e2c0870b0e961de4399409988ca0eec2cc8871103e20ec42583e10882006403680770149016e1a1833f003629ac01c8a7d006a008453c80890712161c1c8807f14e614c44a382e92546161c1a28343067e263c0c3833914d20c74323864b0c9222f45308a6f0e660d2440d87090f2617b411c862b145d00e61a1833f004229e401a833914d20e241a6805b00fe4a8c3088039072214c453989470b361af4045d25716020ca201cc38906860cfc0458a6d2546184401a805b00fe00e419c8a69069a006c535802114f2147c1c3837d013229cc29c859b0d7a495c46592930de61bbc16f82e70d0a299c51787330c5601c407582d681330d0c19f8a71067229a41a68345131e0e1c18e837d0a56251c06180990d7e299c04d89dd022e168c06480e502de006400e806d014b101447d409ba5be03cc00682d881330d3419488a71152231492587410ffa05445378a7500921ed2045c03500b601fc01c8343067e008453c801b14d60d144c7831d0712105c04585a30b3e166c4ee8a6f14e60e442958a71128e030c1cf809114ce1afc7dc83af0be24a8a048d2df0d36024408988fb003a0392045c343067e006c535846b006a016c03f833914d20d340108a790a3e02241a2898f030e0c742e3881f0f8e231492b86bd0d7e29cc53383910a56036c06189dd029a044c34d407588d6061c08f85cf0b2a203c53785c700da1f1c341817f029e2774028809111f5016e1a18339067e29a41a6801b14d6008453c851f006a02241a2898f030e162c2c08a6d14ea11ac2ca8ada80730d0c19f801b14d6008453c851f006a0d144c78187067229a435d803900fe162c2c3858100e900e639d8021006a0cfc02d85ff007217bc9c8866f07221b7a01cc5ff0c22174c35d834306720cfc534834d0e7629e439992990e7a14ac46592f7128d00861c492a30712012c31085ed06860cfc01a803914fa18d45178089003629ac1a2898f030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b49908a6100a2159c11d8113029500be1248613247d00b623b847b14da29dc028925b0fd100764c7803914e215d42ed802f0222251c0168755167629dc00e848514d500b62ed8461030e223c2e380510f8e29b40a6847f006e29ac036802d18e900be4c78a710aea11840c38019009629dc3aa88730b8e295c3e38475005e0532025c09f14e2263c242848114d60ec4536806b073e014470d4035813e0df418e838714d2263c01c8a710aea176c2308187018604340888019009629dc242847b090229ac1d88a6f14da01ac1cf805b00a22df401a85c68097030c1c385db0222006408680d306fa0c74534803914e215d423081870eaa012c0288a6d08fe11dc5358a6f00b6207c43989c110c21acc03989dd01d229cc1dd83df095a138a02dc5990b4229cc07489dc809709243aa8a710aea173423085d5030e00d405985c70f2a492c0a78113022e047c01b89dd14ea03a45398aa50b32111c537403994e215d42ed85bb0a32146c28e851114d629e44a38a7308fe121c242830314da23ec53b8a7d069a00e41778117014a277201cc7bd0f862314413925715ba1aec30887048043006c2ed8343067e0e1c0108a77090a120453580390a3e148453c89470d3e0974264864c80730d141a1833f131e006c0108a77090229b42bc848911f6014423d8a6f090a29ac2ed84610baa0ce45348387063a0df40168035109200e4420839d07be10741dd8a7514e6125c593403986fa0c7419f8343067229a41a2898f003611840108a77091223ec2408a6d00a215e41c385db090a29ac016803508f629bc2ea81871302131434f8a790ea6171c40d859314e6125c53a40358f8e1ae40a780ad005f01b401b40218036176c230834506860cfc4c78187070e1d540108a750ae200bc241847f08ee23ec5358a6f0b2600d45398513077621c441d802d07be0f841ce861313021a7c53c403586860cfc0108a75003600bc23b8a6f0b2611fc535848311f60d144c785710eaa11840c3803514f2147c309887911222b7201ac34306720cfc5348345131e008453a80350ffa006c017847714de164c24188fb0ae21d542ed84610baa061c1c3831d06fa1a7c12e8303098e1aec3668a7d09fa0d349e69287255e03fc4a3403586860cfc0108a75003600bc23b8a6f0b2611fc5358345131e15c43aa85db08c2061c19c8a69070e0df43de924b118a208428f8a7904ba0c0c35d832114f900be1a18339067e29a41a2898f004229d408f85710036118418e837d14da00bc2c885930b2e29cc53789dd08fa11e447d8a6b00a209240a792710f8601b452b885b016600744a3402f86860cfc536833914d20d144c7802114ea047c2b88755003611840c3831d005e29e405189dd007223ec0288035029e4a5c5394039867e0d0c19c8a69068a263c00d8755004229d408f8187090e11f45358a6f0a3e173a01ac755030e01440a79271249601b44108b310a46251a017c343067e00bc53e80210036176c1c3837d0d3e097418186cb0bb6175425184c6805f0d0c19c833f14d20d144c7802114ea047c2b8801b0bb617541c3834d0b2a00bc53c869f04ba1aec92b88c910d2150424584c6805f16541a18339067e29a41a68345131e15c43aa801b08c2061c1c380a313ba1cfc46788790da214544a380a514e5008600d85db0baa0d141a1833f131e0ce4534802114f200bc396870b14fa0d3401a8a6d0af200e45398497098d00d6230848308fe11dc47d8a6b14de0924309859f195500be00d85d50e661aa41a1833f004229e400d802f08fe29ac309848311f6092423b8a6f0b9a11841a2898f030e0ce45348387063a0df402588bd14fa0d342cf80a3247e277416f82e705d2299c517894701ce070c596402f86860cfc0108a790036176c2e685d5068a263c1c3837d14da15e401a86a900b6125c2b0804b14fa01d42dd851f0a46028c5358947005e277203ac497068a0d0c19f898f14da15e43aa801b0bb61734230818700ea140c1dc844314de167c21e40758d521d9202dc343067e29e400d85cd06fa29cc01c8a7d00971d943a540398a2a1d5400d8461068a0d0c19f898f030e0ce40628a68806b006c2ea873280431d5400d85d50d3e1ccc1c3801b0bb6097435d869f0e0e11842ea834506860cfc4c78187067229a4385870d271629f4478862d069a130c535848b092e29cc289859b24ae232c467886310f213842bc83bb14da11dc537401b867e0d0c1a2898f067229a41c38389003616e42e185750ae229c453a802114fa0d3401a8a790a5e1a7c12e87070d76184401c8a7724ae23344138665048e26e4517862f271500e60258811137100d61a18339067e29a40108a7d069a0d144c7801b0ae229d42ba8a71062e29cc2bc8a6d0b7215a41c480fd0d7a27742d5807f0a5a14c44a3803514ee2fac308808a806b0ba45358a730d7a29a41a68d5106a1008600d837d06860cfc1a2898f0ae229d42d4870b0e9618142ba8a71117a26e200dc34506860cfc4c7833914d20e1c18e801b14d600d4044802114ee016c03a807f0b0e1cc42c0870714ea29e430980b1007229ba03ac343067e01d453e801b14d6008453b8471006a0d144c78339063a0e241be85d3012214a429b8a73128e057c385874b0df21cca048c343067e0244538850f00ea29f402d801b14d6008453b8471006a) (ReplayFast.packedGroup 6 0x10a499043ff88a601fa1f6c3ed07fe2a4c3468a9a87ff1a2c3448a9487db29ec53c868714e10fae6858a3516290f8e21783b087c310a49b142118422082c4c143df83a6484c5d343cba56e17dc8c343af947e4cc21d4c89d248222521cfc2ad17210e662a2807e872309fc1ba438d8d621adc2978c7886f713bc1e6437987b2076443e857a82d719a40b543779c16086477e424f8496093c031437583b606721a8c6a5278501de33b8076866f0cdc99243258d0a0c92185c3510615062e227818a86db19e45d540a78c0a029a1b5c4af01b50d7e06993a086a3034c830434d8aaa0faa187c30f2675036628b80d880a319f402843398b4e4de212ec33904b90d2e29687ee844f0fb411343498dca16bc370434380fa08740f58846866f001400592c7265e303a18bc249062d0cc678082191c1d0cbe23d865c86531d0c97d411d8ea60472192c2a5095e12cc897432187ae20ca18fc457175d0c7626c8ea882070d1c08143198bb215b457e430b9fea0ab480042db831e2c82103c207103d0ae615c82db0e250c0e2bf85a500fd0bf67708f091d9e01e478542f5859a36f40e98d9e85df182c27c83cc8387070c2a9807e85db4c9434092c717561ba42ff866c85d71d0c9ea42e98aba318445b831317f1024e419882f01250b9e2ac840c85cb0bd45f142e180fa08740f481a885a717341694165905e1f7441492010376067414f8164854718041f485f10c7614bc470424183b20f6426d892f0f6620c415882a30f061f5443a80271486067430e82410efa0c9c3b942dd9546223216dc1d103b63e5a16bc2d71ede40a4256904485af0b5c7b484b320450b5e25784ab1ec90b4e229930a859b364c85981d921310ae66b887111ac90a967d18fa709563e7a147cf871fb209fc7d1425d8e1e4c62124c5cd0bb61412123cb5725ca2b7a122c135076508f61418ad303a6289c44d423b8f4a226a11cc42300fd08de1ea92da845f0f541e541ff83a62dba0eec4c12251018622180608387128c25081a189e6063625f807e80cf019468780668317181c1e687ef082106269738ade830f034409f813a830b179c2f586b483031474192417f8e42490491086770e860d4c38c853b05fe22ac24941778bd205d61ea809315bd05c60e5931a82df1164224416d89ba4e9c587416584f24d020afc189030a136c0aad2070f4e037a0a7d2ff0449038e3fc80e30f5622920a6c749059a4bea0a5c6ed09be0abc1cc414987aa2ed20a3c2b50a15050e03e821d03d606aa095c67d023f17f42f6411787aa20ca088c0410255043e15c93d0821b176c9454083807a02840419206821300fc18c41078cf213e436d4103863e098416d88130615040666392a281b30b7406c810281ff0ccc17540fd87d218042f884f90cf20f344708297094503ce2f9927281d70d6c0d781ad05da077a074c52f132d039e29786a681cb1dac24840db85024e1414740d784c633ec9b740c986fa0e2411b40c58c0a2be2061c4a50341030633c84a1093e1514275807e817b156c2148423084e12ec03f80ad016316d43d740ad827a04dc19b930680b7016c0dc40a9855a2cf2053c74312324c2c3358bea814b0f644e98a428147028c1ea8bb881472b5483b409b826e0d7c09d40998cb200bc0b34093899a30ec1d240918fe620b4047c3bf01174a9c1d1408996ae0e8c1ee8dc880ef157c9b18743247901ce2f4855b00e6128a03ac075207a13ec8cd407589f213f481740738bd2156c1c684a080b701dc01340518ab21282025c5e904d21aaa01cc2cb06ae1a944d440378d4e14bc883403583f60e349c7403395de4992017c36b0e9500b60e88021855a2fda00ec4ab0922180c1d2401b8a4e01fa00cc343067e0ce41a28387063a0df4534898f030e006c23085db004229c42ba8039003a23ec244848708fa120c53b8a6b14de29b43aa839f005a030c086811100b600640198873145e1acc30b83e2805b0d0c19f801b003a23ec2438a6b004229c42418a6d073e122453b875508fa0df418e8387067229a41a2898f007215d42e684610baa061c01685c710e21f1c42e814d0ffa12d40898a75091610442b1402d86860cfc00d801d11f611f4537848714d6122453b8345131e008453885750b9a11840c3833914d20e1c18e837d0b3e16642c985a114fa29cc53a89dd0e160c0c64c874b14f2299c35d82df0c260d1c1a8923f115208f49258a61029a023c01b401d8042006c19f8343068a263c19c8a69070e0c741be8035003a16fc0168a6b08fe11e42428a6d14de29dc02887e90b3e16642c982490f8629f45398a7514ae1c2c181877d193229e40368a6705be00dc1a3814a805b0df418e8387068a0cfc1a1833914d2006c0108035003a263c5388575005a00dc0a687c10f864a4c422802f14ee012c537847714da0144210404b8036173419f8343070e0df42cf85990b26168453e8a7314ea2774385830325be1d2c53c8a670d760b7c1a8402f863a0d141a1833f131e008453885750672006c01a837d14d200b401b814d0f8221741c3801d007211ec2408a6f14da167c2c9839f14fa29d425c870b0d0a26e2016c37d063a0e1c1a2833f06860ce4534801b004200d400e85bf0b9a11842ea898f030e01b40168a6f0b3e16642c98a7d14e629d43858303193229e453382df068e00bc53b84810c96)) (q (ReplayFast.packedGroup 6 0x17a40b081d11d2e01cc7238ceb243648543f287b904f230fc13a8ea905fe04bc11441f389561374072410583ea034c00881051cad013605d822f009a3a5c740846f03ea004471b8a2503e5013611780bb009a3a0474b8127002238dc26d82e505923aa2172c1270bd209cc00382791a8a091e1ba876715b10136740822f017601342698e970dda1364172404d845e02ec02683d5048e15bc0088e330dda0f544de84df02ee001c6a0424787aa3a6400884d91c72091c57184170a76104c74742ed874a13341e442e582ee07ce0038d4482ef076c95d4127814a398a05dce57017605dc09392390fca082c3b741779cae3a7c2f88e7302c208bc74b40bb853e0fac72b8e811d3e17c47398105056a3aa474f85f11ce6058474b80a51cc617a423780bb09423aac2ac8e8c817702ec34285e904e609dc19981950bce125c0bb86e109724f540398e8c82ef1a1437e829c817717c4739810501a617a413982770666179c96384a30dca0bb425282e501d21bf41b0817703e601f405d8d4487d70fac72b446d852639ea1f5c29f014a398c1f592c91d550fae2f480a51cc609cc13c81d31c8e011c90a4345899a2b7a0face9f0be239ca0b2c2092421029605281651d19029605288030faa073c0fa92cf1ce609fc2f8819d1d3e076c0e984e31a8907d6052880b10121dbc0e780471c8e3a3403991031d2d02960e780a504c9073e269804d1d4d05962f485e705fe0c247238eab26c6157c59f871d02760d142c581f50869058674681611d020134753800f22064b447074161820a013475384ab0c8210dc4598e8c820b013475381651d2e12ac71b80af068e17a42f38161039e35140048e251d020a0c08284d91d520fac40488990d221bac372829f05962b9c73143eb895620b442b83a709c24cc20e7c04d1d4e059474b84ab1c6e05dc2644161809a3a9c0b28e97015e0d1c2668e25020b12ac1418a2b07d64ca449081cf03a2213c3cf87d510ee034406792bf17de15e41968521020a05843d641659c6e132c0b280051a890bc638a86e8845f3a341498eaa82cb02bc1a385e903a205dc252849f104a13347548a7f11d620e4156816482ef0f5c057834703a20134753895b074a09fc417816588da398a057c1651d020f540268ea7015e0f044189219046e3892057c0af1d2e059474083d50bd2133424f84a30afa05da0c4c3a5105e3a345bd80731c8d05de252804d073a26044bf8435086e131a057c1651d020f5402680af1a8a3a9c4de80051c6d059605780091a8902be0268ea70bd207641ee80af0fca1f7c3f9882d10ea0dc490e861f094a3a5c376849f02ee3aa427c8e80815f0f740ec804d1d4e389425992db0f1220a471b8013240a1e1443e8e811442009c30e805b015d02961408e24809b08bc7468ce10d0a11bc0b28d450312395c740804d086e0f742088091082e1f9455a82052489013602680a4845f08bc0078e0e845f1a1423781891cae05946a28ce103b611520c4c4fd0d0a11bc0b28d4519c2076c0c484a50f1238920c4c68502ca3514268827908de338427d8e6305e23a5c5088e2482cb05940048e8082cb1a1423785e907aa059474b8189099a127c25283a51052481427384e283131a1423783d5045e12940c444fb84fa3892178c5e9094217bc13a825d05e108be0b28e97045e138e0038e56845f1a142378ce109c64eb473182ab055a38dc4128ea882cb1a14237822f09f6395c26784d902ca0d3e2568e2482cb1a142378ce103a60f545c38967074a1d744148165064e480443e8e631a2606ec30f861d04f60d3c2e892930de113ee342846f09f613f60088e36845f08bc71244fb87aa136c57184e1048d139e670868508de138c73181d302ee20bc3ee8ba71c49138e0e9846d02ca20e40bb44d199c21a142688e2489c3105c29d84131d19134e93d8ea689a311bc1ba87d70f0a48140ed85e902d24db425284ad1d2e127c2668ad9099738dc264c0131d01131e2088e8c898b151c19f926a8973112c1a9830d0a8d12d69c785bd0d8e04ea258c0730db9122626c84af01c9121e24393ba828f056c0a3448797fa1f92242c4d91321120e490846e8193032495643479d3e17cc72942df87ae487215bc691068e0b7c15b447b89620f4c1d244798ea21d4c347446f811e1fc2234c0f90075023e237882f1652023c023804524be4dac039800f000649349b3846907ae4cd41d2408f88f24bc4047846908de2ca42f4800326d600141168c6f0ede499490b87e50f764a340de829f04ee0bfc5668473249a01cc01a812f24bd11e6047800708d111c610c9236811f11c49b592d9011e4bc423ac1d108a9023e047801526cd11ce25689ac811f11bc4178839011e2ca2238c46f105e20e4594800f26ce023e1eb808e88df4b643ee8cb108de4bc42388469161607440dc8203000111c6968800326d511be968800d26d511b665887dd0bd2067436b81ba88d337b42f78de485e31a0424f93250aee0bc436a93c888cf17a42f38357059610f2231c8c10c49118621b935088bb17dc3c84459808a4dea22ac045045a071a224d0c30be646a2097c53b025d111e77f8ef91d9a3acc4e28ef6888717a45bb44418bea17c450785db220d10f63a186c110220d4437044338d9214b422a807e81c31404070415582b6010c07d81548843011c0208e40883b) (q (ReplayFast.packedGroup 6 0xb342f88406859b12fc1f142a78712094c9194239897e2a9a0dbc3e50769062e1fa807e82cf049425f82e70e4a0eca0a3c2b5034d049621382388043074c010411189ba0a0c257928f162901be2ad838280bf004c017403383160bd2017c0990066113c303800f00be39ac00a84150822002403781250aae04440a38167005e13bc1e683cf1eba01143af878307564c5c6e2818b25ea3eea0c5c2cd06ea076c87c4167828e0264303844f082a155c29d800908220054735800f054e062c1e684cd02ce21540228f0b1aa63cbc15a849524b24e720b3ceb91f72011447c41478132181c2278125082a155c20884170a76002400a800f028e0a9c1e684cd116a220425684b91d8a3ad44df88f51d6d051e04c8417089e181c007802f09de0f341e7816707462c6c4148045240221f475a8d4b02f63b02088c06f00be181c22781250822105c20a853b001200547358099001e0444277818b079a0f3c0a38f6d02cf12b452783a0828f3b4480a84c308a90446037805f0c0e113c20a85570a76104473580990066003c01782a7079a133408884b91da104464568f7280df113c02f8411082e105429d80151cd61b9c04c848b0066181c00789fd0aca0f342d48111079e19740b3822704560ff40378b1b092e19d417e406fa32241d4798902d220213740a3405f889e1054227834b00de01842fa805f0b4a0e540db841080bf4a842278607001e0f3402f879b0aae103a037c44f0c0e01bc2bf837b079a11fc21a437b899a14ec1bd8099001e12e4702804110a90d2e20484cb00bf113c303834b00be10440888427081d132e2048099091600cc22789fc88130dec04c844f0c0e003c2ab854d002a1044004840f0811131e72a8d3b03b239c2261d0151af2076481244b9808a2152207c44f0c0e018402f81b700fe0f34277802e881314ec1d58f2d1c0a3ae40208a18875714ec245804525a21dbc42a88590fca133424983cd17ce0a9c1d593311ad20a447d943aba3020a446e0437b889e104420b84150a76005404c800f07560dec2049313008238046fd8e1111ea007c70144098132113c2088417082a14ec30386508757002400a8033001e0dec70a8f071e2e35841ccc04108e10dee22784150a76104404c8607008a4b444178cf712a60f321a5c099091600cc2278607079a103c20a84110afe10d2182c67b04ee09cc17589f70dc10c0e13b833304e50b4e88a91532106201c8f04099813200cc8f14167889e10442bf80150066181c00789fd0aca0f342d4865d02ce19a431993490dc5062e22786070aae0494153837a822316a4169402f8066113c303802f090204420bdd2450cbe062a0b6c5cb0b4a10241e6402f8066113c303865902ce0c1401741158a9e0e6204cc44f082200cc227860701320f3423f84150a9e0a9c1a580c10223044498540998066113c30384f909e613a420a830309020262088c02f0e9619641c08bea80f7120421a406f889e1042019c44f001e2ebc00a801300120a4c20a84110aaa152c25c807f00de410c6ee84c721063d2c8f08fd7222a010c0ad82b501f600ca037c607089e10542a5855500260a4c20884b900fe199c20b853b175e003c0bd806f0012005426584d1022212b4263807b1ab63bb47888f5b01f6137408a816c80f712b403d80fb0756362203dc93912c2056c03d88f9211d0eae021811a8223132c22784150a9615540098293082212e403f853b175e003c263811123123cac261906e8223113c20884150a9615540098293097201fc26384d10996181c333853b175e003c0bd806f001239ac63283ab015e0f34266811111f200f401f8eec89a3003c761844f175e3dec265844f082a152c2aa80130526104425c807f0a76010c47c84c71fd1132e0098f6d0026003c76d844f175e004c7fe844f0526004c20a854b0aaa104425c807f082e01bc3038043023613243a68e6b18ca17e471b904b1e26403a264c013204d044620b8baf099236346af80430222351c214811b1b85132607d84c91de2132c08a8938899712b42578f2f0e9a3d7a08ac48f109e21643cf81150001132607d81550992123c49c896110b201ec00044c9895a12bc839874d2125131e30380a70e8613bc37d92988987010c47c44b98c0e176c240847f1232141c1e64497808a011c1e493131ddd0bf6022804707920bf477188f51d950fae0228a5a8793011449143c7808a011c76f437583a20b321a3cf19045a43ba0c5c1d90c3901be303844f18d2004c149841500de104436485550986062c2838cc7014d0c1622785a90829017e1f485f100be0ed2172c27d2505017e227805e852308b492241e183c2078c2fb829b045f0a4403e41f5876a4f4c1d941cf925e2b9498e41a782b608b4285404b8cfe0c442e285bd06ce012c5b94189a10240e48a48079237905862f49395078e4d2a057c0a5259e0d1c0578e57002a02949678347015e395c0088e37039e3a041ea89bd1d2e38942598189001a383a097c2b509be069c56f41058fba32c42f481d324721b5c0ce40a5814a18440ca81cf0d0a17ec02685e90bce04bc7078e8d1d56018422783052616283c266873b1d5233fc4528cb1020a38dc00893651cad04165838104825f003c02640a5809a003c7078045009a0294082c0151cad029602681f51d1a00246a281051c6e003c70780a51cc6) (ReplayFast.packedGroup 6 0x158c21185848b1f34e49338d468b0b398c9338ea8884702ec1168047009a158c10c929f0fea084c18485f1271615c48ae404d8ac6011c28b80bb0772108c72c92671cee01349c54423845a086494f87f504260c24899418d884616140c645638a2e19fc2b182431e551506116876f0fca1fd4159829f0a81158e0238563017506362ac81dd25da06342c5c5af16ed15c600084848ac719fc1dc876f0fca1fd411682b3053e150402680708a8308649418ae104250dde1bb92371ab1147e0e88a2107ae016a0a3c4df028d145e05d80470a82158c28b8561008e162c28f896f0ede1f6c3f285710b1d162e33b80470ede1f6c3f2858b0b1f3d2491d8e0a8b1708b41598d13053e3a542b282728b0f181427745638a82011c05d85170ef24e2c2b185610af61dbc2bc457b9e3a25bc7a645798fca152c4b791528a2f150402380bb0ac6145c2b48561a5da014426684a50ac115a678e88071e9d145e02380bb0a2e158c2a082d38362044c16945638a82011c05d85631e9602ec023876f0fca158c2a082b3053e3a5c2b28d228ac715649c784a503f613342b0d20d0ac2494a28bd2ed00a21334252920d0a2e158621b841705cd1506023876f0fb61fd440485610ac615a42bc81d30a8115e678f8e0d0612321c10c857784ce06cc10945759e3e201c7ab4569808e000442c876f0fca15a4159829f0d82133449085718a9620422b4c5630ac2011c3b787f50fca070411681d30ad2499c8ab4569a2b23a8c18482190425158e2b085630bfa2c4c790856792de3d622b1c5610176011c00085fd1626158c00088590ace25bc25593ab22b9159e8ad926723ed158605d80470002216429381d30ac2159c2b48e0d250609e41ab86dd1db2346c9b545698ace1584023876f0fca0e7436e85fb0d0a152a2b3c5610176011c29381d3000212148f6456584f24a0a2b1c5ff24ee011c3b791030fca152a2b0c0470a4e074c2abc0010bfa49b4047d103011d15362ed85d308524acc3ab40bb80be02ea2a5c22d1a26023a2a0c0470a731dbc3ed83310335139e3f28c4c817702ec27380470006372c91b876f0fca46a41028d128a6f02340334533a352148614f8b3c8a1f105c99044e781763ce422a81d323510cae10c929f045a48443fa84e7042502ee05d832b1626143c29091b1008e14dc299853922ca09fc94289331b9514e620e912a8a6f011c299916501ab10a473584130be203541d945338002440a290c50f06562c4c57f80472362000423cd10322c902ee1958b130c22143c05d867711e214843f592372362459423c8e8081770cac589850f0fd602ec29991b1227e27ec15691b28a6718449368aff22ca14cc29ac4ab08ae22ca299c457115a3f1205dc521162602ec29984ff227d14ce299914081772c4c308926d15fe46c48b28521246e06c405d84798956340c42c882f1136248424983a7243a11e429f853d0832144c6618ab08a6746dc9338f3a86570cac3f585210bfa2e248d4453184322e22290c11308410cae290832b22ca17f402380032642105c6e58b1b07ba46a2297c1d1246e1dbc1028c068a43181402385210a5b3ce423a8dca8a431484903920123662c1c79c452b83a6149e3b792150a4b1f940ddc27903760a7c6914523865610ca290c005206110ce2f389cb08521cd4735432b8bce272c9278e6b065610ca28fd1511cbe102478e451b83a6115228bc04324a51456327840f0e2d0c1e72f9155064a0c1c7d1450f80be0eb614991a086f70eb425f837a8a17074c1ec82470dae1eca283c60720ed07fe13c829f03fd140e1bc92068a031bb40ed861e89ff09fc908410384c2307c60d810289fb0abc56144fb893e1a8c35344f38bea1d92277d201240a1d0c0dd81b9053e08ac3608b950cb913a61c284f90cf208a424f84bb18e216a41f144e18cf610d49634221853e1382085c42d076503ee07d810b128505b627c8679045208840b6849e89cf0bfc273416d98e200240b644e784f24a6a151c5ef271506de13e8f76812b18fc04a82a3166506460db819089c709e445744e184f22e42269d3cf109d134626c8a7e8997136c155891c89874bcc5da40c38bf24ec406144b989b20f649798ad8818717e445d80c31769125e1568ac30ede09e43f28af70ff50e361eb856e851b17cc3bb425d8d0217dc14683c50b7a09741c6449597f62b440ce447d94fe1d9c13640db8966036a1b8c37114664912227c27901d74c9407585bc888b133425292e882f710dc0bd418b87f2062a21ac6050e861a9c29783e2858f457482691fb22420b1c847440f88262cfc9c4440d83760f544b8440984321a5a00dc5a50035101e64881ba87ff086473143f587b220dc92243518c5e0d42085d3c502150f8e36f932d0dd10e2e6d18ddb03a63662060c6790182153c250437b881a11141ff4245897e09141c5837b00ce11f4208438b897612fc1c581fa848b156c03981fb048a285a0b6c5cd02d9070e2088413088a04520d0c4bf03420b6c0e1822107990eae6ab822d1b410e8639c871a872b375c07d8fd0867f17ac0c2833f0d5d0d96007902e82fb003c89d409d813a002c1b2817c86f712ec08a433f867e1cda1bacc1506770cec112418d8a4a06321a5ce970432436218bc25312ad04d617d84291cd6104c09a831707610bd681d8dd501f63f3a166c07f0472)))) (q (q (ReplayFast.packedGroup 6 0x1dbc404826504fa0ae41a7845516be3ae21abc8111f710d261698309008e2db4403876f13222024266826504ce09f414f83470d8212821a3cb5f06910b4e18480470c2225bc403876f101211bc132938b04fa3fa20c6c39310b20f3c46b408f9342283a019c039022600cc2148e6b0826019c0468039006610a4209853b0a461d347358437017603540478127a4c2011c5b6920d240e0e4c42c84cd24020f3c99883b3076217a42a584351ebd023e01c80330852104c29d8e6b086e02ec96680bb007200cc73584290826035421b853b24c2011c903839324020f3c1ab83b31d6e3b1c2338eb0806700cc0478127031a02ec0238b6d090a108c8c1852b226d049e0478033017606c400182b9008e2db4293848508463ea2047c0bb068e00cc05d808f031a03dc0238575001640aa047c0330176023c00180471ad2481c00081d1090a049c2fe84ee811f00e405d8b6d090a440c09385ff0ef23dbc1698fa6806702ec1a3808f072e06340198f191e5213c6023852a806706c467587e5045a11546898033000a4092250d1830a363cba1cbc08f017603dc0938605008e481c90084ef13d20d5e0d8822d08aa344c15c8349800a3daa047c0bb011e0d1e26d8b6d1321023e05d808f0bfe1de41a49027007206c400282d31e320d1c6d380430d590d269c587790c2200e4237910316f603b217bc8e715da0d32169c67706ae0154165830d053a0bdc1a486e10dca1c5427882550825023e04780f7031a3cbc8158475000a370a0c6cb6d08e5023e30880f716da049c9c591eb0c22023a093cfb91ee23ea40dd80051ae903de5b68484819b056407b404da31a4e2c8c04039819a01340938039008e063425082931cbe0f7c74a418d808e17c49c5876f0526202472f8b5b1d35049e1498039019a0134023876f0fb6049c74a81d30696066a026c0cd009a02ec16980bb009a00e4066818d0be24e2c1cb804716da1dbc242880916ca399a1cbce191c4e0794184853b248d06360c680cd009a02ec169cb6d090a108c754418d8cfe090c01c40cd809a03340c682930b1d06360268039019a0e5c2f8938b031a0b4a29cc27d0a1f0ab456143978526049c2c740cd807e00e4026921b0f1a0e5c10c85850176033401f876f0fb648ec0008485240e000c1a740cd807e0864000848524361e342f8938b0b0a03347d443978176013401f8001090a1dbc3ed9207007248ec0938003069e086401f921b0f1a16121a7c1b10572161c7f141278cfe090a01cc039024e0d3c1498e6e869f013401c812701760d3c0238b6d0ac220bc72f896f100e0e5c74c8e9b0ef23a521a7c2931cde011c2508001069e20bc1cb8e9489430a4c71043978a1e2d5a1a7c0470c220a4c9908071082e4aac921412780720e5c1a78e59100e049c73b44719cce1de473243978072013405d834f008e0e5c2958e70872f2db42428e77008e15d21a7cb6d04a30d3c4d6409f895a0e5a01cc04d017600e404f825088d30f5c58580910fb5094601f876f0fb61fd44048251043211a41838c8688d344bc2ac81e484a300fc3b788090fea1f6c2b082192476321c183825122a10c1e184857684a3331c183409f807200fc02680bb03621dbc3ed809f04a211a40198c8688d300fc0008485043248dc6d3896f0a71094604f803f000212143b787db04a2440c29c923b1bd2108e9908457014d027e01f8001090a1dbc3ed809f0846128491d913112de2ca44084423807e0004242876f0fb6108c3088ed50ac62ca49c544239f3e03364b78422813f00fc0008485105e1dbc3ed9103013e48ec8ab82e51fbd027e01f92650f42486c3c6876f0fb6086464381cb084605042568057074a033404f83cf08d100e60268293007211c42c7c219007e1dbc90d87db0f1a48ec7ea85858a1e483a0ddc1d107ae02443ed87e5037609b2128d2070f0a07441eb923704a2271a238c03f0ede1f6c2384565998e45e2238c293198e477c76a8fd6807300fc02680bb000211c40018401007e0004242876f0fb6159401f8001090a149c881852b03a2379c6f48d7d00721b722b2c4a1247619fc8128357059610f6302843c894348ec8c14471807e00042388401094111c601f8001090a15942388575a71600044c884cd08ae2b2a238c4711b85159601f85272206074429cc5390ef237b229cccc71be51286308803f00021214417876f0fb6128429c856327163c4c23745639daa331c8c64539828200fc93287a124361e3429384ad03960e9491880cd079e065c28bc0f900ae027c01d44a189423d947dc856506ad1286881842388461de47f34423998e3fb20c6c5590cfa22340c684a0809b145c023804d084614e42b185751c1a380c1ef8df88aeb011c3b787db24763c7c2ba896f09e63d522b1c0471e5214c47024539884601340238541045a102410c929f0fea084c1849156824f049c4084423809a108c02385631c1a074c29c45638ede1f6c91d8f528847013421185418a363a7a211c67f008e15021fdd3ab15ca2ed2026c5170ac601341fd85f12716331c790880712de3d7a1fdcf19100e25bc79787791e5901362b18047009a108c2c285f1271608b435685930b1e19f4391818d07f5164e74d92671cbd16160238471043217c4116929f24361fd43c6821306121614391812b1b59161620b920f1f49108e02685f12716) (ReplayFast.packedGroup 6 0x3bc0028182815b02b401c805f1c823b9c831867f0812090c83b40ad838a4d8c5d784770abe048405688f504362ebc21b855f1da606dc71741c5824202b401c88f5005e3fe2090c0ad02424d8c5d78477086e157c0a881c5043711342c6809a838b3c6c72d81b7843206320a8c67f062605442d9871e831b010494f822d010e1fd40ac869d042505469648313153e04f2090c0ad007200bc773906308423fe49038775024102b601c8151031a4d8c2af8baf086e017c792808702b202b2096cee7025a102413f9077198e41ea0a8c151036e2ebc9b1855f086e105c0568159010e07140098e06838b004c0e24087808a021a0e2c2190082021c75d84ad04fa2222043c22d010d06de01c8013036e04b20a8c00502a10636009906a82a300e40a88baf01de10dc0c1c0131b523c6c72d81d1014208b464381c524550546009907881df157c964831301de04f2096d2831c8104867208ee708420cac83e40bb895a4eda01cc0bb091600e401980470612201c5b6876f1012099c14f8150817f22cc1eb8a048177122c05d80bf030600e40198113024204b406a84291cd6104c21b853b031a3b3477f80051a9e0f1c786418d80862dec0c6412d807200cc09680010ede202440380390612099c14f8033030605464c888c321cd02fe0c18039017e05420d3c8110ef20bda05fc0490066011c184839716da1dbc4c887f5101213341338265053e0aa415081a7017e011c116845504261edc11f83270435069e3608c5082a300e41848033025a060c3b788071012099c14f8151000220e40d390b5000220e487083450d81069e85c856521c50546184812d0ede2024133829f00022164403861102a242e455f938a82a31844873938b25b2230c49040bf8d823c12030c42900c205440048389017e0d020a8c29500121532096c03f008637fa01cc033022604b40a881a700720b2c15c909e859700cc00183b31b2100e601981a7214605440968e4d0072000c6c84039806600e484f803f00021214855867711e242941ec8c6b0016400a01cc03f00720bf485241a780660cb40968151034e42c433f80031b32090c86b842303b20f6486e8a4105950cb60968151034e2db424285630066108c87342f1800636620d3c033025a069c0a8800307663662165c00b2015069e0d38151025a00cc5b68839105e1214597842321c5069e0968033008e0004417839d2642331c20b860f074d054609680bb801e02ea096c0330596060c1a7812d1dea3bf40a88ef7085239ac2198413086e49b429d9261259a3c142338ecc82a300cc1dc839d008e149c6a78005088d04b601990a7069e060c1658033025a436433f804300661dbc00087e5090a0acc0d3829f1322439c214843304ee13341788412825b060c165803321b219fc0248033045a010c3b78001243611543f287f50f720acc14f8991135a09dc25684a9091a0bfc109812d047e0cb493a8150869f0b2c01980d5069e3bd477b80ed998e03b4038434f859603543088033069e158484f434f830600cc1a790a3008600cc0008485220642ac3bc90a8869f0d3c30880430aad15d602f8ef8868f017c86142cb869e0b2c01990a685970b2c0198f0085970d1c2bb8182834f42e42ba829f0596401426d81a68aef011c3b787e505660a7c2b880330cfe348c21e90e68aeb19fc85c843d1a4515a623388108acb052487340399a0612148558779007242a21a3c34f068e011c0c180330ac6427c2f8938b0ae242aa2b1c6110066158655f8070868f00cc1a3434f806643621a3d0a71e02011c3b792650fca1e84159829f1a4609e41a380af00e10d1e1ce8cc70c1e48c47c5418380be02ee01990c28073340c8814033852600e40c180330176044c1a382b922ed0d1e1a783b3008e000c1a3453796da2d7a1a7c34f02260ae47d880470ede1f6c29b81d11a16159229bc34f02260ae40018dba8a4f0f5c4e392a707250d3e1a783b3876610dc208841714190ece1eb804707250d3e9908cc7082e000c6ef8d6f008e4aaa0c1c18300660d3a1c5c4371e190d3e149838b069e0ecc22a81d323ad0ece75f83df1e910e2e149825f069e1dbc1c583b30af24e2a1d9c96f100e331c8f2438b8ad21de42bd41bb886e03c20c1c03300720a4c1a780bb03760ecc0c1876f0fb60e2c75f8f271e92148c3a681d31a163d321c5c34f0ede1f94078822d086e344c7359174830700e414980bb006606ec1d9811307163b5c0c18f2687170d3c11686ad08aa06c40e9838b000a41020c1c4291cd6060c00284a1882617941a4806687670a4c1a7800116be475a1a7c11307910d1e6ed82fd80022d7a059c0b309ca218c3cb41bb807200cc05d81bb01aa0b4e1499176837703540dd82d3198e0d1c14981b102263e8c78e82fd22aa03c495392aa868f01c41498f4b19d61f940788b07056610dc14f891523c10b4e0dd8293208506ee16981d107ae02443ed87e5033a06e466381bb045a26ca169c005024f0a4c6ee4033817600e40198121024e044c15c82d3072e0c240238b6d240e1dbc404826504fa0ecc1a38b5f069d0ece2118fb8872f4e8c24242b9885239ac29b8412824f122c01c80bb02260ae42148e6b0a46060c06a84130bca019c21b874d0a760d2409380051ed90d263ab92d5017d0ae601980bb05a60d241848047017606c45b68807240e)) (q (ReplayFast.packedGroup 6 0x60e29f853d08ca146498640b3a6ca451a00ec02d003a02cc0c1418da29a452c2448fa0830733ac40487f5008611548a483070612065c13240b399d61f94059867f16f6216467587e505660a7c121916d198e472c25589212756133436091cc828b02dc031401d805a46f4090801d01e300b4021876f0fca02ce9b291c2803b00b48cb802d003a004c0599149077a40e2059c5f110850076016801d229225bc66391ca803b1804308804324ca49043af92190cfe45b466380b3003a10dc00980f1207104d628d9194825b004c80d4121805a3d02082cb7304e903b60e98bc281671fc41fe91c4813300b48de4087a6c2124a016c293005900be2f883f7151d00b6017802d21b101861ea826a809302841ec81d900734c7c3af403383a62d7c3ee8cb10002060c0cd402f80660c7c0174033852600b47a5802d006601848419363085245dc016803300c2420c5d784370072012404c91a101da0114116921708aa021c3b7921b072648340e687e524d20f4c1e8859d277602cc9154099805a0262076c3d703a202443f281c0807300e48414061805a00bc5d793630abe07dc03080ed020a001447a8ed6820b382c020837681db00b4017855f175e4d8c0fb8e97005a00bc09080618abe2ebc9b181f7007302b48a9403789360b9a017c033005a0a4c841402d805e0c7c01c8037005a00bc9b18429175e10dc05680611dee427c1168145031a42e480280051b260fd40d390b280c300dc03080ed11ea403a076c037005e02b40308039175e10dc77a9003008a0dca030c02f007200dc5d78437000a3c046cd804511c900e61a38037805a00bc01c8037063e4d8c2148417175e10dc056806101da44cc81384db05564b34320818d2572165c2b5822d06aa1f4c2a140ed993e03b447a8edb25a2440c8238cc7209503b6790804506e6407a030d363085200140308dbf03a211547954061815a4d8c20b8baf086e2c7c64f80611ab608b49688145220611bc6f7938b1bc9018658f8db0806f00bc18f802f006e0182053c05f22c90186056805f227e23d48184037800a004c296402f80724164016802f057200e4016802f00c20ee4291874d0852104c2aa853b1cd610dc2f2848b036203540538135002e062c1d89261006e3bc428d9088814f001401c8d8903a211547764061857210a420985230e9a14ec06a806120ee41ec0e983af1eed00be01c802f014e41bc0018d8908d2082c29340a7825a00be01c906f007200b401780a70332001476588f51dc603b477583d503a62d7c520810510223bc20cccbd11a9a02440e884690a4e1f94077c2030371029e0d8804525a21dbc2938b5f22061f94159854b014e0014843938b061601c46639068814f361c6638d8a80bb03bc6c3402f805e01740cc804525a2481c88192012776152c847832320f100be017805d014e066602f8ee6814f19fc022822d25a2481c88192011a26152c2f680710a0d017602f906a805f017c831402d805a0c7c02e402d805a394c0168f0100ba2ebc21b80ad005e00b41168041214e0514906876f099a1f94159829f0d82439a02ec02d00724162017c02f0abe00b49ae90c2805f00b401c805f20a900b6017831f036e01740178039014e000c01681991c2e38f4722827d04220f7a0ccc21900821d7c3ea923b20ca3de46c3827d033100b62f8938b038a385c71e8d37005a39220e2c5f127160104000899109b2423a053c67f036e017401780390006071469b84572642090c0538e451c92136428541c580ba00e4020867f0ebe1f5491d8243210d06de017812d801e00e483c40978abe2ebc1898096814b22dc11092c880bb00bc18f802f0072017471f812d1c82385c256809f1c92029472283d503a62d7c3ae8cb10002060e1018d12814b02949c5412d88a222b470b405d8072017409680411eea1dbc3ed923b1daa41b46639070825b0104096800116be11cc7bc412d808218440009103132226b423784d9095a4e2c7be40ef8ef2362a02ec02f0072003c835800f27523dda017c02f00ba03bc5d78437025a060c0228e0e8307060c2a08e0e830717c49c5831d241904b60779363082e2ebc21b80ad00ba00bc0968183008a38146fc84ad04fa067c4d64183830606dc7028c9f1c1906de90684db0ede1f9411686ad1a26350c0028e34831b0aac26d8a1c8307000490684d9014a4e2c1288e76825b380c72c8045193e00049068e612206136423840ef807201746fe804508aa1dbc0e987e51c8a0acc052938b1c920ab40388e3c80bb00bc077805d025a01045d784370ede48343ed84d9024248ec7a98f5b198e01da096c05d26c62ebc2af80ef005e010420b843700021dbc90687db09b2048491d812d1eae3ca4881846f102104b6090812d02a3103c1a9412d800220bc79783a7198e225a077c05d175e157c21b80ad01dd040e2f8938a81df08640c68f20815b157c5d780ef02a1017601c8eed00821dbc3fa87e5043208b422a82b30426073414f82ff250649fc081402f807200bc056805d00be3a0202ed363082e2ebc2af812d089a004c04d813f0432010402e412d8fd604b4002804102423b4c1558b8913f63cdc6638f3a825b010409092371aa902b602f80ac8243010410c929f045a1f943fa81bd0426098490840ad825a3902017c0ad175e157c0908151005e44fa090cbaf086e) (q (ReplayFast.packedGroup 6 0xdea0fcc6770869074612c82a6829b179c19f41478cee10f2082c389049d03ee30680fa812f025c0564021832a008207dc37f029903be157814681c309f42ee407f80fe152424e8589013502962e481530a92026a04cc67f020900a641a92050f520382010c029005a008404c801d1f9609b41558bf703a20902010c02d014a00841358f6680430294016801d0132074c0108ba70fae002c81e858706c9029647a809981de0a540528099005a03ec0fc81d303fe44b41c2914b0f0e3e820ffc295003a00b412841f9852a00a4016914681f703bc14a80a507720264014801d005a06c41ce914703a60f5400181f9080636ac33e80d301f63e82077c29501de00b48a240a5803a003c052802d22750296052801d005200b40ff42a186f236aa0bec8111fa103be077817c853b082c10787e082d309f425681688483000c6e8417d813200a400e802d052a01b46448c8d228e0634128824102f90a56014802d014a470a0ffc00f232906360208530814b00b429580470319026600e802d03fe0074016829509e24204052800301310a56014801d005a09b6005903683ff002c80d418da10222dc0ff92c8820f011c8404095902244da03ac2a5064a12b48aa402980520a540838029034600740168c3518c212942668003053a01d40c6827d012a133423e8dd2831b3ebc4c28d6c80eb01d47e6409584da36e203ac27d186a01d45c9818c80eb02541cf8074853b31842528c35099a44b46d5800f130a44ea130c8111b01065e4089032805300a4077c01d000600b40dd88f50133002c6bd4029805200742f8802d00e206ec128402981320984014801d005a36e47d781d101de44b45fb82ab032d09b613e8b93032f002c81040ef805a36e40528106805309840838197005a044c01480ef037714bc107820b164903be6b68b53169e06ea014c02d04da12b414e81d107ae00a43ae87df01de1d7a14ec02d1ba509b66b680a51f41065e130810702260074016826d001e371c7de8cb9196a07442568197174d09b600e8107005a05f400788b704f2044c6e38fbd197232d413684ad032d06360078dc682e708443b792110412304a0abc313116e05cc0ab833d2585041e0c68107052b17c4095418d831a00b4840802d003a011c001852f1b7106360838295005a420400e8003008e19f40908dd2820f00b48de8107005a420402383090ede2024132827d1f99041e083802d2102007414e82a10be2011c2fe874d10220632150c047000220bc7d0912d095a1f8c128429d820e00b40be801c852f136426d902a820f041c016867f048645b2083c02d210209ac023801d00da00b414a8001020e21640018d7b1ada2d4c5a78c6b06e6136c25683d307a2123c929853f06310a5600e802d001e465a135c00b00390986001801c84a3000c6d5423f9022357a113c8111bad086e4088dce803b00b400e8f4083831dbc27341bb84fa12b40dd8cd8832f06ec3ed401d803a01143b788090fea1f943ed822d038206f497e819704c2084a0ddc82d10ae0e9c1d28491092616442b6851308d64b020d3c8111b65068e2ae82e90626131442f401d805a3d04016801d2291068625680e4803b00b400e908125920a7c022845a832320446f041358dda05da099c67d02430f5c0008833105e133461d87e2820f07443b78525126503c6266849a803b007409040dd8c0e4e1a059c22705dd02566e380131af5007600e80f1008600b406e8095240e069c05981d10b0d025601680f1003a025206ec043012a481c3b792010fb602cc0e88ba71f7a3f2c0098af51ecd02ce6e883df1ad90256021876f0fb602540e8819d240e480413c80b3240e4804691829f034502566e8852b1b55007604a80f1003a1844021867d005a0004903876f10721e1490087db025617f457480dd1b723ebc0dd916a81bb147c6e9409581e20074016810700861dbc3ed926524421ea40998013012a331c073813502b60aac4bb82f501b904ce7de8dc703a2342c6639198820f03c400e802d02650256300867d0be203f41f48191098212ec04a81a109022cda073c67d09f2041c073849e837707446854133808619f410d8013037608fc128815b24ca1ea414a849f094645b42f882970265094681e80fd204108fe02181b1047e481c9008c3f160a07441d541bb8cfa004c300804304a209ac0ad8b7b24ca20bc3d48295093e12941d283cf03760f3214ac4cd09f20e5406f426b80263d9c81e8d7b054624cc141903a84a3010c110823f88ea35ea10dc61100863ef46e3913b03a21dbc03887db1a164d12101c7430c0a0cbc06241a7a40e48040d381d3189a0f7c7e841a79f9614e48e3414784fa2b0a09acf670a7240f2078c0f1005a04d40219207028e069c30284ef000a074c81b822d242d069e0219207240208b49338d13238d051e0028fcd04fa331c4b78459207504d60168147001204d20a3c04301e24994910802d040609f40a3800908b240ba0a3c25f002630340d38779233103c601680f12291038e26f82b501c503c6078821b003a0014021867d005a481c900812b198e0acc14f90391a460c0c0a3829d239a1bf44d442218eea481a10dc02d0012465a101c0091f79071640884f3220e043422041b98e8619dc22581b78e32160439c41a7a336499c89d401d805a00748de41998bfe4d0a00ec01d0241) (ReplayFast.packedGroup 6 0x1747ae80e11e9601e44d540e1868a3caa051c56700bb03a402e9081014606040708043031309ec6e9418180ba028c0708011031103868e7834522d9028e02e908119d62024184849904c90176074805d01c206041dc92d1105e0abc848885301460eae20b888c855f01143af87d52122156442981dd20da3dd49b48d828303038402e80e9030201149329221055e059613f816524450abe0228d8b138e105c44690948303362483780450ebe1f540b4909504fe25ac1c89283211603542eb40e180ba03a402183ab01c2060413dc6730241060602189c7082e22342458043138e2dec41787e30ae60f5c4b78ceb101220e44db8a21078234b4694827d087610e425b40e199d61f6c07086730c1217b42fa88bf26d23ed2070cceb061225bc404918702d2038206fc6090bd9017606f908301be0604074804525a220e4417805d002209ec1eb84d1243a0abc5af81631ff61de480042af82c63ffa13dd2d108023fda02ed2d11b0612145af835500ba36320b1c9c702c6236a06fc18101d2010c93287a90022037c4b78ddd0a4e45e493190230eca0abc8bd40df802233ac404804312de0c24132827d01be149c7da40df99d62024132827d04f6037c03c8d6281bf037c6bc43ab99d620241848ac504c906060748181210600441d5834521210eae022908d1ef60b447fe4181875606021d6c34523c50eae67588090612099413e83451fd5060667588090612177c13240df808649943d4815b11b627fc26d853d0302037a1cfc46f16be0dda1cbc27d1d910e566ec83d722e50dee7868b5f1b750dde8bf8f0d1b7d08ee774803f1c15061e29d818681d303a400a91b4844308ec06841f58852487a017c02f0be207d492783f304424aa21b2d3a504764dc201cc3dd03b600f401c41c5868a0712074c01501d244fa124c4ab140507163a186770c1a090c00881c50bda0bec1248443141e04346144241848230d2074c015232e00540748f3883ff067c88140e9802a430c00a80e9075905a619f855903fe0142074c01501d2001c3388685068a18242f6846f22ca372c0b48fc28073028401c43458c121d32074c007002a03a41a292d108f20d948b34345808a03543ec84ff236103a602280e90ede4b443ed834506cb281c4d64355a5a2440a074c3551b9603a4214936320f103a602280e904fe29249418e7e86ab0114184896b236103a602291ab1b9a03a4741434f850222e21a3c03d25290d166db91630722459a172cfeb05ca3aaa1a0c6d9077d03860708264867f18249c340b5816a018a197c4d911290cb6020921086570f640ed84c2864f1364268832595b245fa18ed2b527390c661ea83d71ba1028e05183a286174c049c742b5856a2b22183c41b25810bf60ec845485f310b41f742f7895a3aca157c2af17750bd60218f0c810b00f404242efa71e4c0c0fd42ed87ae08a2174cbaf26c610dc20b8b1e85a31dac65140858142021490342cb8022402215cc0470eda3032159c01120210aa6008900a84db09b486742a783b212e2136c26d21390a9642c83fa854726347c74295807e4992146d38f088a07ea136c02d21d105ee1ec817a80b70f640ec805b077d038e0ad80e282f705ec1df426b808e08a212fc3d9106508a63af883324320bb2110c42f271905b610c8a1282c309f45244129907a1914561411990164eba00ec00f003903a610c80e78ede1f6c52140dd80be45ca06dc05f239d01fe9048b3c809707a40d5401d80be3d0400e801301b640fa00ed1cf003a012c2fc88430096036c03f91d501b6453c157804b01b60e147e991d3008a0b4206dc01d009617e406e404ba39e012c300801d0be64e1a025d1cf0096007412f91cc8097473c00990390c0e036c0d19081270e039c15a81b10d76004c02581291a49036e8e780e7003a259400980e90992406c81d903701b63d9a074c0e711ea452200ec05f01d24354074801d073a181c659938681d3017c07440fd80424752077c021239d039e00a910c803b017c00e40358ab600d200ec01d01d23bec86a801501ce426c009900903464204021822121a503a68e7801501d1039e073816081d30084886401d803a017c850801521e200848a740b3801236aa00ec05f0166005400e8f46816702cc00a80e900be004c07e40e980be05ba059c0e900be02cc86a805f0232434c022876f0fca4eec00a909a81670ef402f80ef002a02cc88940ef80be442402f8015008a03ba074c05f01d2435402f80e92102005484d80b324ce434a074c05f210208a401081b10086017c3b787e515ea4724074816d23a908a602f90810086017c00a9113016603ba0b7c013207d05b627e827d1fa503be010911121e203bc7c940fda012008480b401d9e1e007477d40b3802a182c00980b302c101fe30580fd02da13e433c80130452127c2a48553097601fc1f2816f05dd097e33e828d02c105c668b817126f509660d693d7035d09462878c4d02e309e40b8424f95ae11520fcc1ad05f206ba0b0c607270e19f427c84fb03f1039e3038b1301cd04a617f816081d3182c00980b38cf217b427c80090cf208a424f857d01664a240b786fb01d204a41b386490c8502ce114867909f2127c2be80b282db13a40b6424198c202944fa41f98cf207e424f41678976059a070c25f01c101d61ce8074809300f402441ff8976))))) (q (q (q (ReplayFast.packedGroup 6 0x420c67580e683bb137c09a4151800e01e4017815103ba07d695891ce83bb01e40a8802f0c12473c8e68dd3068a2bfc8e5832b23850546017815125623d7401792b1002207748274151805e18240a881f515fe3d720fac02f02063d4c6ad8f5b06563d620a8c02f0c12054406a8aff1d5600f42b891fa82a300bc081801102a2411c6bf904d0656412a0a8c4db02a1040e33a810283bb136c02e803d14023aaa0c4cb7b090901e60c480792369062606d807980f2044600a919680f300bc33f805f22ca090c02f801125620d148d091a9236646c481881111f8500be0178079214d060617b89ee80f300bc780802f00f243a20bac43711650546968899080f300bc03c90ce81d320bc41c817480f30a4c074802f0302062486790b521b2214c03c815102260d548754079a0b201e40e241518abe4e2c4738150831300bc0c490ce83b726348694189800e0604074802f03122ebc21b804506ee2ae41c94189805e0604074905916f620e40c481c58022403a0c4d0b521c24bac86c4181800e06240c0802f033f05a48674181833e478c0cf8181005e4354074802f085239ac06a8413086e14ec0088d9d008a3c3446d900c833f0604017819f1b32432c074802f085239ac06a9363086e435c17a9056833f06040ed80e9005e067c1dc81c521a5067e022819e83b710a44d09363094106060c08189805e43a20c0c0e9005e0d140c090cb1c9e00f4932924103123e120cfc39d196602f20c4d0d119460b2a0c0c045005e0d143b7921b10121e340c08d9921b639447c38c0d20ae4d8c20b834b15310606074802f0ede2024932924100020d1400884851f1606040c48ca31fe601dc8084189a0b6121403b90ea83033034872416d869a104c20a845304a9059e14282ff065d05969d593b9074904f625f855925da162c0b340bd800202f201cd15f102202f48ae402f800e00bc01c8f2080bb136c5784039807200bc02e8db122be45240748baf26c610dc20b8b1f2265044e968848480bb017408940bd90720a9202ec345005e00e402e80e9027a456c8a481f50532088c1ff855b082a104c22980bd084e049424e87330a520fb209ec67d052630d48a58dab099a3e8414182470486451a02ec05d022700bc8af405d805e00e40748db122a601140d8805d0226456c2448fa48227044c2f89323229a4d8c06a841702da399a089d14700ee456202ec04502260f640ed8c6b2292456c03b84c3058d00be02e802f007203a409e8f4102ca35847988527072e08420b2c853175e4d8c21b84171ea6327c795413d805e01741a28f5c824304fc17f813a80bb00bc02e803901d20e1409e8165008a19cc0904165a5a220bc1c2813d18c21294663916d06320e9209ec673011504868b981211bb1022e03980de80bb03a4017803900ba022c02292d1027a478a0b1d17d0a4e378a09ed1bd10a62ebc21b837b23ad022e09e91cf027a4b446f8808b231504f602292d1105e04f48b68dd326c21f8a09ec6710d0a214c5d78437073e037a02ec0e9005e0eb49688345239e17d43b2848523f500be02e802f1e810176022876f1012059402e40b19d222044749405da39600be01c80e9005e017414980b1027a09fc7988d5b02c6067c417413d85263d82058c045016204f414992d11be220bc0b1413d8526463a058c27f0ab601bc3b79215158620240e5829f2446072400882ff027a02c41ac416387ae0e8c20b921e80eb0f5c3d7921f086e105c563405d805e00e4074805d00ea06c47ac8f311ea2058c6ad4075a6c6105c03a827f1e5606046ac83d7033e20bc1d1418184fe07fa03ad363082e157c6ae8f4d1e5a0f5c4e383a3008220a47089205176a01d47af405d980201720b1c3d704fe243416f84ab144a0e3499581db105e20ac267880b10fe488c15b8ae680bb011402e80e9005e4b44417918f1bea1f8c8f384ad02c600447b7405d9802017203ac8e72645017601c9363082e00bc0748045230e271c6f6402f807200bc14981f505c900be01780391eba4d8c21483311eb209fc1089210805f00e401791e3008a4d8c214834b09fe477a017c04501d200e402e876f0fb601d48fc827f07224a0c8f7802f1d5501d69689363090a105c214816d00ee3aa202ecdf126c610a402e8d5d066234cc13f832c80bb4d8c214804500ba377c1a584fe80bb01149b184290002121402e827f2506351202ec0771be500e602e906700ba3c8403a805d01d200e40c08385008e06248994181807203a403a805d02c206048af804710a60ee436c8833099a4bb20c0cdb51b4e214c29b8dae82c319cc081c5f501bd00e602e914900ba457c074805d00ea040c6d88b7b1072214c1dc8341086e0584143913322ae023c01c80ae82c34574193915282070d148af40e79106058203ac07500ba452203ac07500ba0a4c8af4075808e017407480e700ea3c8c78e8bcb01c23c6203ac05d01ce03a4081912f00ea36b2081cb7b105e36c489982df22b5039e02e8f2100ba454c0748db1008e2dec242915d01ce0ffc06a8e6b0716455a073c04701ce455c081915e82c30f64280408b87ae20e4417808b14410386928921c80eb01d45bd882e80eb01d43f140a3869218e43ab405d80ba3bb402e8f4100ba03a405180e11eba011c2ac885303ba05840238d5b0756271a0b0cf291d7205846a940e18146) (ReplayFast.packedGroup 6 0x161c0e581b3037a0a7c0a392fb03520e3c1c382248367072c11581b3018a080c1318cc1154106de0db871e819306b40d5833b0192095c06241ff823212120fad207240209420eecd051bd23d5c68481dd1d4504a60fa82ad184e3a040948f3883eb333c6658f3d1b9e3a140eec24f0245073e47a903c838b3d6c0618f4a83431ca48a4419f817a45320c4c3470475060e05e91fa826f04dc1998b9c830344ec8a682a1228d05e63f28809163105de00e82cc82d308449924167803a0bba0b0c4290489057e0228e08809f0654027415b8c0a0c120a8d251046d03e668180e8819b054486440ad86260262041c5fd137d020615681d502922014428883502ce489a013c0ad21d1008e266829f0ebe1e0c90d92690142008c1dd8027004a06cc07c80cd0101008e14f803d0ebe1e0c0508085010606cc0ac93b50045055642b81ce82a300b485e411396f603a2081ccb101d1034e017826c815b00b4867402f809e02b408180d3005e4ac48744103815a013c0cf90e8815b013c05681031dfa3c1c1498efa8207044c056804f020642fc02f90ca8227040c027801d217a0a4c8644103815a013c08190b1215e0a4c85d4103809e02b408182a90022402414990128207013c08190e90526433a081c04f020602b486e84df008a20cc1eb80071b31040e056804f02063bf4027802f02be3bea081c103005e02b40278015217e00540af90bc820700bc02792b1217600bc056804f0772040c0a8815f02b5040e02292b1020612c486f4103a196001c1768d96815b013c01780ad0022040c77b8ecd000e00546a781811df1040e95890bb0226040c968883910b24bac68d815482b70b2433d830304ee4ac4008860d27aa0c6c3708f9506fe0e0411a852913e2141464085ad0c6a196a0aac46f0db9054695890d482274ac40ad4103a562005486440ad809e00bc0568ef700223b34089867f02063bec13d80de8207013c0814113809e02b478341038aea3bea056c609009e00bc08190b9022602b482e8011202243b49368b7b03b902b6017804f0206434c05690ec8227005486341038916040c02790ce8207044c027805f2192017c069804f005e025c0088a5d020640147f9804303423d8a081c02f009e034c081860924da025c13d818920a5040e02f801114ba025c82a9007000e36540aa8f8281a7034c0278f0081a7034c02790d881a70544069804f005e431c08190eb056601141688f8e81a7034c027802f21d2025c867415b8022404a069c04f038a034c02790e881a7054406985090c1200bc936804f219e013c069817906be41640ad84291cd6104c21b853b259a430a0adc15b044627940c487ea82a3013c02f90ce81172db4074404f81163d74027808b05263d02045c02f009e022c0af81f4811700bc027815103461a0404591ce82a3013c0a8801120720044149904e82a300bc027815102c205a4840817716da20e48b68a7f039105a6149816909be47ea0b4c293008a060c848416182a200bc0278161239e05a40bbc4df239905a63408345048647348e581ff23850586017804f02a21a040b4816101be17c48fc91fb23de1bb426f8177000e37c2108d2c70cda0db20ffc6ed02ee07260038dd283071a049ca829f264a1714181827905fe0c6c90a934b06ba072c29d83830391057e16485c52562276443d86810116037c18d82eb046a3e548ff835113e10546027807980f2039e00e91b480f30a4c00e9196809f05448de804f02a226c4073804f00f205440038d5714463af2073c04f02a20054799404f82be01e40a8802f01ce0044958903f03fe013a073c15101ce057c0178079048e47520afc0e702a200bc0af80152339057e95891cc81cf011407384d900f2057c008807902a2001c1908d7a82bf011426c815f25a2060c452874f0ea61b120c1c4d911b60dcc9038c6b0306039429f853d08721e9c1e983d702b612b457940e78422039c0a88287802240e2073c02f0cfe039c9648313053e011414340e780f2054400a908116f62164073428789ba481c1d492648423473c0a8c079005e054414c82111e9e4ac47a8421180be3cd410883d7050e0dbc41c8b6d1dd202b47a84299805e054414c91e32562478214cc02f02a20a648f180112086025c02284df054a49fc17f90832696118490642a589be025c14f939521050a660a8805f23410a1e0088ed68423001c6ac415182a23d74108815100f200bc14382978022413a143c4db25a2216468d8287052e19ec33a912509210a5e0ff80de850f4b4442c8d1b04f6316c06f84ad0cea3fba108c15100be46d20a8c60900f200bc04b92b124da00440a8824704f63b747658b6d10722164108427b89b6302c449846e848f182493681ff25a220e442c821100224ac4826421189b2052424141ffa5a2077641c885925d6346c237418389b6039447c8833241a12a425383d108764b020a8c05f1e72004402f903100be4b4442c80e700be4ac48d940e7a6be316a03cc07901ce45b203cc0e722ee039c03c802f02a2060c79792b11e61060e0178f3117422e9404b8ee507d6004476888f906e631ac0c188a082a300bc0a880e72562462a0a8c0e700f20044022829715e1039e003802f00f205448f1860924da4ac41a2801115fe039c6ac8f4f1dae3d340ee8f4881cf039c05691bc81cf37748eb91e124c6)) (q (ReplayFast.packedGroup 6 0x71c987871b0402006202dc0a900520124026802300b6010440882071d51016e02d800b0245016e149800102e21dbc42c87e51012094402d8c0d1022079418f853b2662421202dc00b00b5008e06b80a900520124026802302be0562011c0d702be02a40148049009a00040b8876f10b21f944048251027e2ab409c80b110223d14127919b004604ac58a82ca81af02a40148049009a035c0aa81598ede1f94128817c82ab010470f41238ede05c43f2825110223dc206bc0d7020e1dbc3f2880904a2048c09fc81123a1035e005813f008205547478e3118c20a0415584a501ad04fe3b781710fca094409cc8112079016e4089050809b45b40e2827b0ede1f943af8783000220e4026813f02b20a047d68eb900b6121c7d9938b1f7101361498baf009a10dc09c8e1b02c63ae209cc76f0fca0a043ad82ff0272204410841c5838a0c7c7ba880706ad071618f813f0502056402380411c7d05663ad850f06122044839413fa0e2201c154404d975e10dc1498e7522ce45e402080011e1a121402641398502143c903878f0ebe1e7c50c84af0a762a04068813f027205640e2822d11de11520e2c44b1e5d048e60690808093457c02480411d55012615a802902e23aac8fc904f1fd6348468e82810eb6082400581231eb900a60148965009105e6023804104f60acc4d78e3e8093036c014c029009202160208e6280930bd40148049070a19c489f80850436397a042d13f000200e2024d15f00530bd40bc83850092021402280470082391c5d78437038a3a5c7408e250556136c0148a0a810b06c424b80850ce20a44184875b04f22aac98d8c1104a60e1c12181fc85231d9484740858ede1f9424b8baf086e19c417e822d052202141218e9e85fb204418f8f5a809319c40aa8497009202c20e2ce370016383a024c171048620448f6904d2366012400581c482f305e417a42f79c26030c70541799d56010424b84f323f50556020815f1cf6387c744800b1c620aac26d802902aa05e217ac0a9226639cc020876f0fca2024175876523110ad6054918a848b17f422e421b8ebe1e0c7d1824322a24cdc024901d00163c720e7c4cd0f6504b68be93ab232102a605485f70be604b40e780af027701046e58001105e35cc6f282371bd904b609d82a1025904ee054812d015e23d400e85f7073a065402085e31406004c9bf412d815204b405741339c3a3a0c9b98e7e825b17dc2f4839d032a01040008839105e04b41eb8a7f074a1334252849f0bc504b62248fc326e646c2054c0a91b6204ec0548133025a073e02f8dd2825b35ac6e382931b92086c24393a91aa902a609980a9227e017c0548e5d026604ec054913f008200747d08323228a453415a812c815304ec054805f039d081e1568c26839f073c14c876f0fca202417580b0839f01043b788090fca204400982eb039d02a609d8133015239ec1498e7d048a0114210831f1c0d02a609d8133040e010405482458ede20243f28811048a0bac7e3938123590916408800110b2331c50384930a7607948818245236d02a6020876f0526204440487e51f7e469415680a9155a0a4c8cf8cc72345081e7de82f500821d7c3cf8001105e21642568911092228b42c888f502360e9465c841908360f6c103880725810bd6020876f0fca464c9a7812b233602a48ca413b826604ec7348e8711ea004c71d42d1801638c209dc1330276453c8ce88f502dd04ee09d805f2285058e11680848277017c020813b06021dbc9008809269e0bac8dd413ba34e010400084731f9104ce0b1813b02660b441498d3e85a304ec0b18293012604ac18c41338276058c17a82931cba0f5c099810702be387c61a800b099a0b4471842f58276058c1eb8093808219f40d98092827704ec8e742d185560c7209dc13b1a9204ec0b180411b6a4d3c3b78df70fca2024175413b82c604ec03a8e691c96201c9a78eae859720243f2914510222f548df416382c60b2c1688dad1a8201043b782ef90121f944088de105d70ab4913820d03790b4616581631ba60b446a284ad036626b2168cd35008220442b88d748597058c16591bd0276397c4088e9b100e121c721831f1c150b2e0b182cb07ae3f3425683a5105e06cc74642cb87ae02ec09d88111c4e136470c82ad184e20ca0b1c2cb073a058a165c39d05a20b2c25680bb135a0f5c0d98d4885cb35246c7830900821d6a16fc0470eb5058e8e08e9d0082058a168ce931fa60e5402082cd895a1782165ce291aee04ee0208526826f12b413c80410366499442c87a11222034429d813f026e04ea0c3c4ad008206cc932875b10b21e8417f818712210b263d09230858f0e2419a8bf4856f3d74848934f24ce47ea159c0411cd90abe11d91ee855320448c642a584f204be93e8454820700748cb9325053e065498492d70206374c17091170576473409790388207040c59e41b78e8e06da150c05f22910a66007815e84f701140208e0484ef471c6eb82fd1e89098e10e81aa849f4eec22a91c703b2375a123d1cd090e3d02122c4871e7506fe0df8222847712ac1ea822b82ea25fa111c6770c0a0ca208ccf5700164122062c0c504063302040c149010220e42f48118842345ec9dd8f2683670104000410d8e8619dc101865d021a117c2d683e2828f1d0c2f38677007a4a7c90387e51012) (q (ReplayFast.packedGroup 6 0x1f40358005034a02dc3ac8431279a11fc01d41038d02040c075406b843a01f405b806a823308740a2807c822f473c0d1801d232e473c55b80b301ba042c08383190451042e058916c81bb17cc0758289028502ce8e7801f0165035e2c1830a81934e3c4c48166818700749e540b5843a02d403e40b1803e1a042fc839b047203ac25d828b0512473c06180b1010a0c442e28367074208e42a8818f0316042a061c5f901d60a241458681073612ec00f834305f20c442a3818f10bd02c68e7801f016202ce18885c506ce0262058d1cf034617e4075828b05121a041cd84bb047201f410e884704b609340e8842d031e0b6c0bb81f70b5e196a049c2c509ea05a2042c07d043a012a030c02922bd01360f8814f0cc101261db83b507f20492014c019001200a42f985f70bf2006447a8049090e01340018061100e3bb2030c00300e6001416b8ed31dae3b644c68ed0809b012424388f52072002c7a040498052006400188f50be617dc002904f1c6e413476d8147206100a600c8009003200a40268049004623d4002904320622044061904c80930064024804d11ea00a400c81f5000a04e202dc0470082000c6fe404d803223d4002904e805300640048029009a016c73688111cee121c4038e05063e38fa02dc029009a0104932876f24421f94175881123110136014801900b6018402680930cfa4d3c0588045010902c600092650ede48843f282eb01d23a8a049c8f50162011405980031022024a059c2d102bd02c6932876f24421f9417580b110223a8c71380951d3502c67458e891c3e0f5416640a986120b7a042c04905ba0212049ce0b03fe384a030c05b0052006402680610cfa17b4020926524421dbc3f28bd503664d3c049806f0ab2079405482dd06121d6c1528f56815303a4844409381260f548e3406180824994910876f0fca2f54903806106121d6c13c81ad039611542c391cd00063b1c7a78f57012b0f5405d406180824994910876f0fca2f540d88003012a099410681c703960324123806101520f545b480bb082e4d8c7be40a9a112061c7f14061a10a476c0309362812b09e4097804124ca48843b787e517aa486c3c681b3110a20bc47a8279035a06bc0e58215184202541ea8b69022e0e4c1d2861f0832106c28885990ea648941714095a40e161c08c404d803200a4663804c80b700a400c809510223a14243805a812b006401480410ede1f94932922111ea0bac0028196805300a4755408580063832024c00302bd00a60148049008249943b792210fca2f549a791908093010447a848b009206cc932921b0ede20bc44292210f1a1f945ea808523de0f545b4811707260e9420c841b0a2216642728865109a209c21f84550396075c0d58663042a186c61087532549021600c82450099012600c88f5012900a60248e79009200647438029008a23d400180051bf500a60008e9d1c52216441784ad27563abc01492ef1d49016e0018e0680930124020916900021d7c3b7885911361e7c3f2880922fa3eec5ea91910eca463c14084af26622c543498c0d01a21354231815c805300a402640498032010447a804900b6021404a81b30ede2164417880901520f5463e84d7074902a60208b0d23e634346888fe50bc2124c24883a708f630341e884d5060d02560029034810b013400c405b80820064042805b0366125c417809507aa0e9425687651fe102563b291f480b71d94001805b23750216020801926ee00a413c84970eb61b3c09b8ff080b7121c79f40498032012402691a71fba47748f381b3105e08da024c0490eca47a2026c66106ea4dda024c041092d00a60f886610dee4bfc0b5822480330064014804900be02ca024c019015200a46d385f91a7201046d48049009a36b41c280b11b5501362fc80bd034d012600c8db50053006405480290bf236fa014c029003202a40268049070a02c469f8041070a02c46b68dd50502143c113404d805200640548049009a350402d8d3d00be34fa02dc0c31022351a026c04102e20134009805f1af50136020804d02e2372c06182610362002c11f8455039603246f7404d80820c0490082510321012669d804106021dbc900880917aa20446e14029815200646e280291a920104180920104a24d3c6fb4029803202a46a48dc5008200043b788590fca09446bb8de31bee00a43b28df480531d7c3cf8281095e4cc4172875b01a214ec0904023870a02c200cc0a9003217e4011805f22d9008e00c80a9032a48b42fc819511ea008c0208e2b001609ea011c5e700021dbc41c88850fca45940bd8abe8033008c15080188047008c02f801880470064054802300520a640b8876f0fca094400981388053008c0bc876f0fca202419182eb22e1008e06e829902e205ba00cc02900920064011804d016244fc0428039800200e48a9404d803201249ad9207009a20440958180809b00649ad8023009220448a2819f2275008e00c8049005202a48958e59226a44b47cf8041012a1224149912e803300a402480a9009a008c02d8019016319f409e80508033204400c804500820bdc7034019902200640948fe901863f5a00cc8110ede1f944048251025247dc140875b00323034847401985fe1dbc3f28251175e4d8c2af843708a6109c09283931e1a4c441e781dd0bfa1dfc31d81cb0c92) (ReplayFast.packedGroup 6 0xa2414581b1015a02343a3821d05b206ac00581cb1e82011465e407f80fe02766e9810705120a2c0329207108602348cb8093a39a0de48e1408d837209a4111407f80ca01a4144828b10864b2414f8313036206e4056874705b2055c0af867f0002465c8e68859114a0cba034c01d237901967f58065239e01a425689ad11664b4422b8f5c80d3473c034807b8e52462a034c01f00d200247f5807b00ca01a48e7807f0be6462c8fc82af236901fe00e80030dba01fc9328001248211cc0464069a39e017c034408da31e45a4257812c80d33fac03d8069001601fc0008071905e462c8fc91b5145237c2034c07b239e06c4038808d0bce17a42f9827504e61f9c1ad82c700fa01a400b408d836206b40d78c11062e0df41c38b2d04dd01c6032827900e101fe022939e80f717e403286dd0bf23aac8da8041030501c68fc904f236a01446f8406b808e010470b406983ca4c8422b82330afe01ec32c40678cd207ac31e4065803a478a031c0470082390a02ac28903d9014625784d3194500d65558317263500ae2fc81f9067a4c1498383b6803b00ac00e80350626157425a4043a2fe46241bc8dbe806b007401a91ce803b00742fc804300460142021c043212101468408043803a010c34085f90736129407582790056008c01f4043803a3fac34085f9073603ac13c84a5005600dc755403f9d1a3f3401bc2c90529007600e80552122007600f801d006e46c400e803700863f0c01f8051003e00740ca82950f421eec142937100ce09e426685bd264a03ac17f829f089249243fc84c50a760d4c8d94051805600742364043806e039a01fc01d00ca45a201bc043003e00dc0288069007e014c046403f8056007c023868104d62db493283d510721e84035803f00ce13341e1843700c64712034c043006e0144015801f0d0239d47db8b6d052a20e43d08067099a0f0c21b916f00c7156417387592725014600f918f1fde1a04015801f1d5a011c5b680e923e600fe9bb81f10cc209e401f403780a200dc029806300d201c42ac828d1fbd01c6029868101f23f2a031c05300561a040318e2300e2387a031c04716da4aac07484171d160b9c07892ec806f0144023801f0d0200dc8b6405180561a048c5806300a23fac034c0470d0206545b692ab052a03e441c84170f421eec9b8806704f213342de80eb07860bfc96b84370ec64922028cb6d01d23a9201fc21502820a5401f921b0f420f3c3c68517019500fe01f829510661e8426680668087010c028805585264202028c04300aa01440348047003a1dbc3f2805300fe14cc1e2407f803a0a4c8cc4069803a007c6e64051808601540348047156e00743428093013a014c7e0807f003a0f9c25280511f7901fe00e8fc11f8e1384275815b053e01fa04ec685008e00ac00e8195000212cc932882f14061e84029813326e21124227409380d21a14015801d1a7a014c09d4069803a0196149916080ab011c021805500ca0bb4034408d9fc23f3c038c559051901ae0298ea080d31a045b6805301d2007c6f3406580aa010c03280691f6e0f142fb829f00a620447d9825d07b207640e781fa80d3011c3b792650fca1e84029806900ce133412f801f230101a60158e751ce214841e24065803e370202ac04700860154176868116da03a40298de480ab010c02a8065008e014c7d9920703b20de42c38fb880cb010c02a8047005600745b6876f240e499441c88850fca1e84029806500ce1334192406782824b1c0fd84a50a760344271810880cb06c473884c7169a161c73b40558d0a011c3408db9006f15649769393099a1d6401b40538be601c2021c0e72122462c023822907ae37c201dc043212100ae00f868100760154015855b00e64e4c075842b02a60a24034830f043900ae01d8055003a0a4c00f805300060014031802b209e47e47ae909123f646d407191ee8057445c01585c50b7a0b1414581188057445c03180550526007c0158065043a4be418d406586fa019c06b80c1084a0192015d11700c60154149801f017200ac0608067043a0c6c14581a880cf1a04162836102d24bec314838280c71a040da40558d0217e4046405380a606c401d8055003a0a4c00f8067002e024c03585c50b7a0aec07a828b043a4b1c0fd80d700fa018c0348989020a101419c874b0cb5024e0d8803b003a019c00b82c3066e13dc27682550385019e02981b100760154149801f0016019c692806b86360e1c05940678d02002c064854f0186176c1498381254601ac2e2836706c6019a035c681001603242a780c30bb60e04951837d05264f541ae8067815601ac033405380761a042f98053011b05841cd40538be603ac14580dd0702035c0d8803b00aa007400f8681011a1714161836706c6014c00b408d8be603ac14580dd01ae06c401d801d06b6023400b833709ee13b4058408d8be603ac14580dd06ba00ec14993d50702035c0d88055003e1a0400580538192153c06185db00a60bcc031808d26e9014e2a785f3052606ac052805300d70ce404e40558526007488b806b012602cc2de8055051602d400b40b386360a2c163409386fa0b1404980d702d213ac058c255014b449c208406b8be64d3a01dc1170076007c0588005000602949c9855d239d00ee0588117239e042c55b80d70d0202cc0818289010a)))) (q (q (ReplayFast.packedGroup 6 0x2400b401b803600fc00591cd00630ab46138496803b04ac8e7401ba32e181400585f7003a19bc03981ef00d21bdc1c087490dc21b7c14f835b059e0d8c26691cf270e00c4101865d05f6006c21b81990396101a039c0730c0a002c2fb91cf270e00fc8de916d238612b41ea92e90bc213344af8c2680e7002c302874d239d01a60f785f7043a098c0d781eb045d010e0098028806f3fac4088fe8804717e4011400b806e010c2f9808d00e6002c7eb805f1fce3f7c11d8fc2801701cc0468043006e02142fc819511ea178c034800b01160014047804525a2149c4d68ddc811f3d2c05f8d5a81174df476d83552085002e001800b1afe02fc8214073811a010c01b85f30bd20a4c03980552122022c8f7408d80860654917808d006e004c0428029008617cc2fc819523162afc8bb83cb0bc6017c4d0816d06d60a048b285d32312132c21188e7011e409c2af840b000a028a046c0430bf200dc149918a810b004c7d280430be600dc009808522be0a848ad913f22ae12cc1ea92e9017613349769152810b004c7a14043806e010c042805f1f85021601b8013010a00a40218feb10223fa40ff8fd7270e238c2ac864f08290216021805b80263e92021c03700b6010c02a829300d301a402f8071a34246c41aa8f3880d3003c9d491a080ab036c8da404380b60e7401b805500d20a4c2f1807101522db44038281135a010a038c8f500e202144d6809f25a20bf4776408591ea01c47a59083208601143b782e9000a0bba038c003001635fc1748ffc80d30ee402d839d00aa23d4827800b000a3d74968807080b701540098029006e016c39480a680b701a402a8037002600a402d87291022462403fc1ff22ed01a601b829300b7004c02a802900f600da02ac03700aa004c02f913e80ab00dc02a801300b601a4408915300d7027c8ae4069806e0196149805480b7004c89980370e52016c009913300260064004913f002600dc00c802b006a018c01cd2d30071018e002831f175e157c229809a80c3004c0d0405b802644cc01b802300ab004c8af40439022479201bc05b008600dc01f91bd239e3f348b68f41008a472c12392d124ca0a040bf9396806f010c02d801d00aa00fc8e78fcd006e472c15c908080ab010c0ca803f1ba63d0402a8045045a1dec96b405b8bf200fc02191cf1022091a02acf41269e121c8e64043801600fc47a9038807f004c8a44037800a090201ac01300c1007600980292291005e00c8013803e00dc00b806500a600d4009805f012e065401f801d00863f0c9178fe91fce25f47ef404380be000c02581950092010a025c047008a3bb2024c00108e5010e8c4916507d612241e5401d807e004c001803500ca014c02f8097003a0f248d08fd723ae477c0a89176807f005c01a806500a6004c02f8097003a010c0244037802e00d403280530026017c00e81b1007e012c02a80a504f20a2c03180850bc600dc7f48fb51f8626347ef4037806a00742f1801700ca014c009805f012e00dc02d91651d0241e48d483652361016e26c80e5008a016a01bcea9006e423a031c67f0155012e01f801700ca014c01a801300be025c00e80438bc6012c0218047041e3624843837120dd010e9038001135a010a025d1b322ca372c8d483e7236100fe00b806500a6004c02f80970cfe00740d8803f00920154052828b016101268d09083008e01a201fc0650026005c01a8097003a06c401f80a504f2178c049403f803a004c032805300be005c04b8062802f0194029801300be19fc0d887430ad2108c04c8ab7007e01fc13982bd011a005a01ac01300be019404b85f90e521b7401a804900d63f0c2b88fe8809300d400985f90dba0194394805300be025c0d88049014a09e404e8041009646cc83c91a923620504257822115a502767548e8101ee391a024c5f903620124020809d04f22aac98d8259070e304204ec04b20f246c42578036809702f43af91f7211e1e7c64a40499a8a3a9c7548e9f054e3a0201ac01300ca17e436e872900a6025c33f801d036200d402580a504f22dcc3a28049094a024e7eb9083006e3a5a025c05f00c500d600e801300be019402985f90dba1ca404b82ff06220c3401a828900fa018c0258003042a062490d9203042608b47a54063a342018c034d1d723c2140c6ee401380ca014c009403f86220b1493f4013803e3f3400e803f00d246f40498195013a041c98491cd03e6122481c8013232d027603480650cfe02b455b81b1259222dc1898289036e0272056c0ad003a00fc8de93bd032a02cc0838dd314064b5a059c0ad00ca19fc01f8069156e06540d892c9116e0c4c14f8289036e0b6400582771ba64c2420f92d6815b00fc049c5f922d9023603e82e103d206a440c80c480d3019455b867f03720c4403f8273057a01f403481e90352092c062406980ca00fc3a180ad020e17e40ca80691ba63f3496b938122d901fe144808c807f01fc032803f03620294032803f116e01fc42180931ba5029633f8055035e06b40528c11062e0df416a8270814b087410f80aa80ff2044032403f80ca19fc145828900fe02c40348279014a3f3484091cb095e00fa058c08501570c440db40a580ca4b2403f8289051606c404680ad0e8e027600282d880ff01fc04e4093a32e041c049920680ff0194964829f00fe) (ReplayFast.packedGroup 6 0xe3b7804500063d72018cfeb0fb61f9401482050432344c755928523dd00a60cd92bf03a647e404191ee803300248748feb04fa05ca003c019000e37c40148035024e00a402f80351b9600640188037005e17e49918609113e37b46ad8def008a12246b94037891600a402f80351b960064018802f0c12227c2f18037263a00446bf4037806200d442c92d11ab500d600380188063003400c4029839200668868029003100ae14991148053448c014802b006243ec1f0905e806300a40158e570082122c00790fb20be1d34013c077004e4482015d12320be0c7c9b18f11082e011408d8f9880530064014804700923e62014c0190916003c02f90fb1b4a448c882874d223e00a4879926d0bf242740159283015e10a47358005082610dc4c9901880570a0c7cc4029a246122c007874d223e011c013912124ee17e44b7909c804f017c2b89104803344541499122802f17e406f872903ce1c9c98d92ff00ce0892007c02700121824136800f01de009a007c027003200a400b86050bfa148c010802b1d4a003c8fa402b80420a740c685711d5d00a601380290056181c010919c805700a40138607001242f2014c0270016009c3038009005a17f48d78017004e181c29180090fd60a745c440278c0e182488280170052148c30480190c0a44840078e5680371ca472b40198c12445400c8009005a478a00cc009219600848e04017804e006400d8605006200ac01081d3053a070489c85eb002d00c600490b900424642013c019003600242fe90b30042461200cc01b0032009c01091e2804f006c00480d30006181400c801b001243742fe90d701a6181c85f8d9906f220a404484172642432a00cc0270036181400c800921a6002401690ec803300c4013801b003218142fe802101fa47d41ea822b094a02443ed8883006900c6013801b0012181c30290c7004246ea013c01b0c0e17f40188037004217ac01381d3053a070400b9142806f002406640318036006430484d900620f540a48acf106212943ea8875006a002413640359656074c13c861f0dd60612018c01b0bfa00c40048021005a4332018d1c9013e3f92015c01b0012182413640278012430401091ae8037182487d801b004e181430491210bfa182488c84d90c12052441a9241092212b47cc40298c124432013c6070c12441200dc6092229006630386050bfa18242f580190012006c013803100523e240108fe4805300240158009095600a41518f82805300847e481d309560f544b3840d0ade00a2018c0090061009e00486070c0a17f40138039007e181c3028037006a466201bc0090c0e18140168036807347c401c91d8804f17f4013804323ae181c2fe91a90c0a17f4026809f23d9013601085fd2391010e00485fd01a6435c29a90cc804f12cc00486070c0a009c069804321ba0f9c17840438012010a013c4b300420a0c11e89672375006e2fe86090c0a181c00c8009004e17f430486050c0e0064004801b009a42b200dc5fd0c0a18243038019003600242f5805b14aa00847dd8021095e463a00dc0091f7242e48c6801b2305016e00484d900b63e047d98fb7026a0fc46b480051ec9016e26c80092756214442792010faa016c85b918103a6344c4bc80e480b745fc9d5884f10ee214444e84d90012006c0ea8ad30ff21b5c84f40198bd6179c5f3801921fa43fc7c890f521ee43e402d8a592132213c1419382803344548828019223601841ea8237105649049d5897f02ea444200cc0191f2d018688e809f2215016e0048be721fa43fc7c890f521ee43e452c84d910a2213c902889d10ee2b643fc8ad3069e367c14f827921de07b41389101035e06b418881de809b458c7d6801b22cd010e06985350966181c30281db217900fe86d802123cd00e68d5809f238900de8dc8035895a0f5405d850d23a100c67c680211fdd00ae7c38fdb1f7e074c37683d50c3e12544428279051e32c40768272805309e413f829f04e63ea2013d0b1004245f200dc021095e08f48c84019931a3e7200bccbd0dae4852009c0cf05620472007c0410ae1002e0138009801e002c00b80090ef2004c66380551fd6478c04f91fa8027002c122800e8013003c00580170012331c03d400f8052004c00780191ea6121c8f64019802e017c00780130052006400d802b0062011401a8497001500d600580170bee46cc8f08095006d00c67a58f3901023d6a015c293002d006e00b800900321ca40098029001617dc8c4916503fe0b4a00cc0130052002c2fb80190056478c02a93b323f5006600780170016004c2fb8019056d003e00780090026005c00d8029001617dc3948457006a00c401b88ad23c100d600980290016005c2fb918900fe4592015c01700f6002200dc0170052002401a800a8027004c1508017002600ac014801b22a644fc899806b1f4900d633985f7134207942f685590a8a045425e814d0dfe4f22015c061001100a600585f70ec9002600980290012016a00cc06f08b9002602180090056002c2fb8013023e006433081f126ee013412b92ff0c7900ae009913f002e002c2fb8765006a19c444f802b0072004c00d92d3000221644179153226612b40b24039975e157c28a402b802644fc00b8035002600640158063001617dc00980390037019400bcfcd0036002c4b291ce8013)) (q (ReplayFast.packedGroup 5 0x1c00080032246395c1f0841d1cd6035402584371e1a4462004c0050002002c00d909c800b004400c8001001a00bc3048009113e00140038003002a410c8ef801d0bf24c8c936801723c2454c00991d6803b0014000800d005e1824004889f003200548ef8f4b0006001c8bb82e921062dec4178a291fad00660048001001a00bc0038003008a01040258e0f05d21ca479540158002001c001805d0012003401786090a4e15c4813904d0bf249da004c005001a3d748f180450022413c003805d00010016000800d005e1824003800308ba001401185f923f2037c9a78681002e47ec8af91ef00260a5a002c00d000e00248c580051eb900261498000800f000402a80070006017c8828609001a00bc79c889f008a46c403c91a1001244fc029926d235217e412491648013000402f80792342015400391050c120034017889f23623ce400491650bf24c8c00b91b325a246a444d834f1f850026000805f00f2015400391050c120034017889f00e10016000800300ea00ec2934001800a00040068f40800b00148864001822201b4017804f0002002430491cf077201147468019239a005411a80110e8e19744e69038802b47348a4801f239600848e192d70022007481c80152379008600f91cb0006004c14340198c1200bc33b80f30032007c0868231004a00440104025805e078c0df40218cee03cc00c801f0e8618240108387057e06e436086e1062a0da4294873906a6157461440218e8619dc111821d035203fc5b9401f8bee2acc0f08262803319dc1c082350d4203ec1018100802b000c14d827900a23f32009c3d90295002630491cf000619fc958810f003e2adc16080f3239a01f43808015046249b48cb85f9015e4c2496b83d9278e08743768aa9040a2a32000c03d00da00bc8e78001002645b2000c111007a000400183d7001242048e7883910b220bc51083c107460e942668cdf19b6144461a85cf010e46f2004c003014200f4004914916f61e043b78839105e1e14404801922da00548cb83d7138e28844198025074a106c20c843b19be336c28e80a9061221c406382670262036200cc03d00da00bc8e780138bf20cfc40891bd239a02f408840098c1201b4027802f239e19fc00a926d232e17e48b6800307ae00f498492d701c2044c8de4005a39e00240024007801200b2001c0070012000c01680058042433a001c0071be2002487491cf0032457c018918b000a47bc0018fea800b00cc02a4003801243a48e7801922be00c48c586110bfa26fc8fc84b30506001482780030fb61f9444c819d00521a440e6820b040a085c93281bd160a1e8400940318062) (q (ReplayFast.packedGroup 2 0x24020800d22461d7c932878b2482004c0088141002a028478881e5052614ec007911526621d3488f4011800a003489180010056417c2458010802b010402b80590432105c0c9909c802700140068f98802300140069123001e1d3488a800100120104013400d8012000c1cc800a8013000c00481bb000a) (ReplayFast.packedGroup 1 0x180010376002a000c005000e000c8918001001243ec17483b320bd002600280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35566 : (runProg 6 (evenMask 217) (s35566,get4 s35566 0) p35566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s35566 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3542,Z7305,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1044 21),Z5258,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1866,Z6260,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6888,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3794,(R (R (R Z7463 u37 37) u54 54) u118 118),(R Z321 u3 3)⟩,⟨Z1317,Z5454,Z1317,Z1317⟩,⟨(R u112 Z2070 112),(R Z6448 u61 61),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2939 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z587,Z4807,(R Z7596 u61 61),Z587⟩,⟨(R u21 Z1471 21),Z5760,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2235,Z6662,Z2235,Z2235⟩,⟨Z3100,(R (R Z7090 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z775,Z5071,Z7756,Z775⟩,⟨(R u96 Z1645 96),(R Z6070 u37 37),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6777,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R Z7205 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3618,(R Z7354 u37 37),Z161⟩,⟨(R (R Z1143 u85 85) u118 118),Z5293,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1950 u54 54),Z6310,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2659,(R Z6910 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z354,Z3855,(R Z7514 u37 37),Z354⟩,⟨Z1362,Z5529,Z1362,Z1362⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6530 u61 61),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2985,Z7024,Z2985,Z2985⟩⟩,⟨⟨Z632,Z4900,(R (R Z7625 u54 54) u118 118),Z632⟩,⟨(R u32 Z1521 32),Z5860,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6687 u54 54) u61 61) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R (R Z7123 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z920,Z5127,(R (R Z7777 u54 54) u118 118),Z920⟩,⟨(R (R Z1734 u2 2) u33 33),Z6129,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2410 48),(R Z6810 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3417,(R (R Z7240 u37 37) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3660,Z7377,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1215 32),Z5357,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),Z6350,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2678,Z6937,Z2678,Z2678⟩⟩,⟨⟨Z405,Z3878,Z7533,Z405⟩,⟨Z1397,Z5610,Z1397,Z1397⟩,⟨Z2170,Z6580,Z2170,Z2170⟩,⟨Z3009,(R Z7047 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z676,Z4940,Z7702,Z676⟩,⟨(R u96 Z1559 96),Z5970,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2318 u61 61),Z6724,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3236 u55 55),(R (R (R Z7147 u37 37) u54 54) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u67 Z968 67),Z5164,(R (R Z7802 u37 37) u61 61),(R u67 Z968 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6166 u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6845,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,(R Z7259 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z289,Z3716,Z7421,Z289⟩,⟨Z1255,Z5418,Z1255,Z1255⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R (R Z2862 u54 54) u55 55),Z6986,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4755,(R (R Z7552 u54 54) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5695,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2210,(R (R (R Z6612 u37 37) u54 54) u118 118),Z2210,Z2210⟩,⟨Z3047,Z7069,Z3047,Z3047⟩⟩,⟨⟨Z738,Z5029,(R Z7733 u37 37),Z738⟩,⟨(R u96 Z1602 96),Z6018,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,(R Z6747 u61 61),Z2342,Z2342⟩,⟨Z3318,(R Z7171 u61 61),Z3318,Z3318⟩⟩,⟨⟨Z1016,Z5213,(R (R Z7825 u54 54) u118 118),Z1016⟩,⟨Z1843,(R Z6210 u74 74),Z1843,Z1843⟩,⟨(R u112 Z2484 112),Z6867,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R Z7280 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3560,(R Z7312 u37 37),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u53 (R u21 Z1051 21) 53),Z5262,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1870,(R (R Z6274 u54 54) u118 118),Z1870,Z1870⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6893 u37 37),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u67 Z331 67),Z3827,Z7477,(R u67 Z331 67)⟩,⟨Z1335,Z5468,Z1335,Z1335⟩,⟨(R u112 Z2076 112),(R Z6501 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,(R Z7009 u37 37),Z2959,Z2959⟩⟩,⟨⟨(R Z612 u74 74),Z4816,(R Z7604 u61 61),(R Z612 u74 74)⟩,⟨(R u21 Z1483 21),Z5787,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2239,Z6667,Z2239,Z2239⟩,⟨Z3132,Z7096,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5077,(R (R Z7761 u54 54) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6788 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3359,(R Z7209 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3633,Z7359,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z5305,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1957,(R Z6318 u37 37),Z1957,Z1957⟩,⟨Z2666,(R (R Z6916 u61 61) u74 74),Z2666,Z2666⟩⟩,⟨⟨Z366,Z3859,Z7519,Z366⟩,⟨Z1371,Z5548,Z1371,Z1371⟩,⟨Z2141,(R (R Z6550 u54 54) u118 118),Z2141,Z2141⟩,⟨Z2989,(R (R Z7029 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z639 u9 9),Z4910,(R Z7632 u61 61),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5883,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6705 u61 61),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7131,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5138,(R (R Z7782 u54 54) u118 118),(R (R Z930 u66 66) u81 81)⟩,⟨Z1749,Z6134,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6830,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,(R Z7246 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3679,Z7386,Z247⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),Z6378,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z6944,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z478,Z3882,(R Z7538 u61 61),Z478⟩,⟨Z1401,Z5649,Z1401,Z1401⟩,⟨(R Z2186 u74 74),Z6590,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7052 u61 61) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4957,(R (R (R Z7707 u37 37) u54 54) u118 118),Z680⟩,⟨(R u32 Z1574 32),Z5990,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,(R Z6730 u61 61),Z2328,Z2328⟩,⟨(R u119 Z3255 119),Z7152,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z984 u81 81),Z5185,(R (R Z7807 u37 37) u61 61),(R Z984 u81 81)⟩,⟨(R u67 Z1800 67),(R Z6175 u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2472 112),Z6849,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3460,(R (R Z7264 u61 61) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3735,Z7441,(R (R Z298 u66 66) u69 69)⟩,⟨Z1281,Z5432,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z6424,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2873 119),(R Z6991 u61 61),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z545,Z4769,(R (R (R Z7560 u54 54) u61 61) u118 118),Z545⟩,⟨(R u32 Z1432 32),Z5706,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z6630,Z2217,Z2217⟩,⟨Z3051,Z7075,Z3051,Z3051⟩⟩,⟨⟨Z742,Z5058,(R Z7740 u61 61),Z742⟩,⟨(R u96 Z1606 96),Z6032,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,(R Z6754 u74 74),Z2348,Z2348⟩,⟨Z3322,(R Z7181 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1027,Z5224,(R Z7832 u61 61),Z1027⟩,⟨Z1847,(R Z6222 u74 74),Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3509,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3579,Z7318,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u53 (R u21 Z1062 21) 53),Z5266,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6288,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2628,Z6898,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3831,(R (R (R Z7482 u54 54) u61 61) u118 118),Z335⟩,⟨Z1351,Z5483,Z1351,Z1351⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6508,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7014 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4843,(R Z7610 u37 37),(R Z617 u74 74)⟩,⟨Z1505,Z5813,Z1505,Z1505⟩,⟨(R u48 Z2243 48),(R Z6671 u61 61),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3143,(R (R Z7102 u54 54) u118 118),Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5097,(R Z7768 u61 61),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6102 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z6795,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,(R Z7217 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3642,(R (R Z7365 u54 54) u118 118),(R u67 Z177 67)⟩,⟨(R u119 Z1181 119),Z5330,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1971 u118 118),Z6326,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2670,(R Z6924 u37 37),Z2670,Z2670⟩⟩,⟨⟨Z378,Z3863,Z7524,Z378⟩,⟨Z1377,Z5576,Z1377,Z1377⟩,⟨Z2150,Z6564,Z2150,Z2150⟩,⟨Z2994,(R Z7037 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z647,Z4921,Z7691,Z647⟩,⟨(R u32 Z1535 32),Z5954,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6712 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3203,(R Z7136 u61 61),Z3203,Z3203⟩⟩,⟨⟨Z936,Z5143,(R (R Z7788 u54 54) u118 118),Z936⟩,⟨(R (R Z1760 u66 66) u97 97),Z6142,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),(R (R Z6834 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,(R Z7250 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3699,Z7395,Z262⟩,⟨(R u96 Z1236 96),Z5377,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6395,Z2016,Z2016⟩,⟨(R u119 Z2831 119),Z6952,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3886,(R Z7543 u37 37),(R (R Z484 u2 2) u9 9)⟩,⟨Z1406,Z5666,Z1406,Z1406⟩,⟨Z2192,Z6596,Z2192,Z2192⟩,⟨Z3031,Z7058,Z3031,Z3031⟩⟩,⟨⟨Z697,Z4984,Z7712,Z697⟩,⟨(R u32 Z1578 32),(R Z5998 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6737,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7157 u61 61),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z5196,(R Z7815 u37 37),Z992⟩,⟨Z1819,(R Z6184 u74 74),Z1819,Z1819⟩,⟨(R u112 Z2476 112),(R Z6857 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R (R Z7270 u37 37) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z304,Z3758,Z7450,Z304⟩,⟨(R Z1302 u81 81),Z5436,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2047 48),Z6428,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z6995,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u67 Z556 67),Z4776,(R Z7580 u37 37),(R u67 Z556 67)⟩,⟨(R u96 Z1446 96),Z5727,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2225,Z6642,Z2225,Z2225⟩,⟨Z3075,Z7080,Z3075,Z3075⟩⟩,⟨⟨Z749,Z5063,(R Z7746 u37 37),Z749⟩,⟨(R u32 Z1629 32),Z6042,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R Z6758 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R Z7186 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z1031,Z5236,Z7840,Z1031⟩,⟨Z1854,(R (R Z6230 u61 61) u74 74),Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3515,(R (R Z7292 u61 61) u74 74),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3614,(R (R Z7327 u54 54) u118 118),Z141⟩,⟨(R u21 Z1101 21),Z5272,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨Z2648,(R Z6906 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u67 Z345 67),Z3848,Z7491,(R u67 Z345 67)⟩,⟨(R Z1357 u74 74),Z5505,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2115,(R (R Z6516 u54 54) u118 118),Z2115,Z2115⟩,⟨Z2978,Z7019,Z2978,Z2978⟩⟩,⟨⟨Z622,Z4862,(R (R Z7618 u54 54) u118 118),Z622⟩,⟨Z1515,Z5840,Z1515,Z1515⟩,⟨(R u48 Z2253 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3153 u117 117),Z7118,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5116,(R Z7773 u37 37),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6114,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),Z6799,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,(R (R (R Z7222 u54 54) u74 74) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3651,(R (R (R Z7372 u37 37) u54 54) u118 118),Z187⟩,⟨(R u32 Z1206 32),Z5342,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,⟨Z2674,Z6929,Z2674,Z2674⟩⟩,⟨⟨Z392,Z3874,Z7529,Z392⟩,⟨Z1388,Z5591,Z1388,Z1388⟩,⟨Z2162,(R Z6571 u37 37),Z2162,Z2162⟩,⟨Z2998,(R Z7043 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R Z668 u69 69),Z4930,(R Z7696 u61 61),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),(R Z5962 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,Z6720,Z2292,Z2292⟩,⟨(R Z3210 u118 118),(R (R Z7140 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5147,(R Z7795 u61 61),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R (R Z6152 u54 54) u118 118),Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R Z6840 u37 37),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,(R Z7255 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3706,(R (R Z7406 u54 54) u118 118),(R Z269 u2 2)⟩,⟨(R u96 Z1244 96),Z5404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2020 119),Z6406,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6982,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z522,Z4742,(R (R Z7547 u54 54) u118 118),Z522⟩,⟨Z1411,Z5679,Z1411,Z1411⟩,⟨Z2203,(R Z6606 u37 37),Z2203,Z2203⟩,⟨Z3042,Z7062,Z3042,Z3042⟩⟩,⟨⟨Z724,Z5005,Z7721,Z724⟩,⟨(R u32 Z1582 32),Z6006,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6741,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7164 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z999,Z5203,Z7820,Z999⟩,⟨Z1828,(R Z6198 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2480 112),(R (R Z6862 u37 37) u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3493,(R Z7275 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z314,Z3762,(R (R Z7456 u54 54) u118 118),Z314⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6440,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),(R Z7000 u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4789,Z7591,Z565⟩,⟨(R u96 Z1456 96),Z5745,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,(R Z6650 u61 61),Z2229,Z2229⟩,⟨Z3081,Z7086,Z3081,Z3081⟩⟩,⟨⟨Z771,Z5067,Z7751,Z771⟩,⟨(R u32 Z1640 32),Z6058,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6769,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R Z7196 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z1038,Z5248,(R (R (R Z7847 u54 54) u61 61) u118 118),Z1038⟩,⟨Z1859,Z6244,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6884 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,Z7298,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3553,Z7309,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u21 Z1045 21),Z5259,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1867,Z6268,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6890,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3799,(R (R Z7469 u54 54) u118 118),(R Z322 u3 3)⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z6494,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2942,Z7006,Z2942,Z2942⟩⟩,⟨⟨Z588,Z4808,(R Z7597 u37 37),Z588⟩,⟨Z1472,Z5775,Z1472,Z1472⟩,⟨Z2236,Z6664,Z2236,Z2236⟩,⟨Z3101,Z7092,Z3101,Z3101⟩⟩,⟨⟨Z777,Z5072,Z7757,Z777⟩,⟨(R u96 Z1646 96),Z6074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6783,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3351,(R Z7206 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3619,Z7355,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5298,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1951,Z6314,Z1951,Z1951⟩,⟨Z2660,(R Z6911 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z356,Z3856,Z7515,Z356⟩,⟨Z1368,Z5537,Z1368,Z1368⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6532 u61 61),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2986,Z7025,Z2986,Z2986⟩⟩,⟨⟨Z633,Z4904,(R (R (R Z7626 u54 54) u61 61) u118 118),Z633⟩,⟨(R u32 Z1522 32),Z5865,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3177,Z7125,Z3177,Z3177⟩⟩,⟨⟨Z922,Z5132,Z7779,Z922⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6130,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6811,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3418,(R Z7241 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3672,(R (R Z7378 u54 54) u118 118),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),Z5359,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6358,Z2004,Z2004⟩,⟨Z2679,Z6939,Z2679,Z2679⟩⟩,⟨⟨Z471,Z3879,(R (R Z7534 u54 54) u118 118),Z471⟩,⟨Z1398,Z5624,Z1398,Z1398⟩,⟨Z2183,(R (R Z6581 u54 54) u118 118),Z2183,Z2183⟩,⟨Z3018,(R (R (R Z7048 u54 54) u74 74) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z677,Z4942,(R Z7704 u61 61),Z677⟩,⟨(R u96 Z1560 96),Z5974,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2319 u37 37) u61 61),Z6725,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨(R u119 Z3248 119),(R Z7149 u37 37),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z971,Z5173,(R (R (R Z7803 u37 37) u54 54) u118 118),Z971⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6168 u61 61),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6846,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3719,Z7435,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5423,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6418 u37 37),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6987 u54 54) u118 118),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4757,Z7555,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2211,(R Z6618 u37 37),Z2211,Z2211⟩,⟨Z3048,Z7071,Z3048,Z3048⟩⟩,⟨⟨Z739,Z5030,Z7735,Z739⟩,⟨(R u96 Z1603 96),Z6022,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,(R Z6748 u74 74),Z2343,Z2343⟩,⟨Z3319,(R Z7174 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1017,Z5214,(R (R (R Z7826 u54 54) u61 61) u118 118),Z1017⟩,⟨Z1844,(R Z6212 u74 74),Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z6868 u61 61),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R Z7281 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3561,Z7313,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u53 (R u21 Z1052 21) 53),Z5263,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1899,(R (R Z6276 u54 54) u118 118),Z1899,Z1899⟩,⟨(R u113 Z2615 113),Z6894,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u67 Z332 67),Z3828,(R Z7478 u61 61),(R u67 Z332 67)⟩,⟨Z1338,Z5469,Z1338,Z1338⟩,⟨Z2083,(R Z6502 u37 37),Z2083,Z2083⟩,⟨Z2962,(R Z7010 u37 37),Z2962,Z2962⟩⟩,⟨⟨(R Z613 u74 74),Z4820,(R Z7606 u37 37),(R Z613 u74 74)⟩,⟨(R Z1489 u61 61),Z5801,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3134,Z7097,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5078,(R (R (R Z7762 u54 54) u61 61) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6090,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6790,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3372,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3637,Z7360,(R u67 Z173 67)⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨Z1959,(R Z6319 u37 37),Z1959,Z1959⟩,⟨Z2667,Z6918,Z2667,Z2667⟩⟩,⟨⟨Z374,Z3860,Z7520,Z374⟩,⟨Z1374,Z5558,Z1374,Z1374⟩,⟨Z2144,(R (R Z6552 u54 54) u118 118),Z2144,Z2144⟩,⟨Z2990,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z640 u9 9),Z4912,Z7688,(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),(R Z5887 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6706 u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3184 u54 54),(R (R Z7132 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5140,Z7784,(R (R Z932 u66 66) u81 81)⟩,⟨Z1750,Z6136,Z1750,Z1750⟩,⟨(R u112 Z2431 112),(R Z6831 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,(R (R Z7247 u61 61) u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z249,Z3680,(R (R Z7389 u54 54) u118 118),Z249⟩,⟨(R u96 Z1229 96),Z5372,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,(R (R Z6382 u54 54) u118 118),Z2010,Z2010⟩,⟨(R u119 Z2822 119),(R Z6945 u61 61),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3883,(R Z7539 u37 37),(R (R Z480 u2 2) u9 9)⟩,⟨Z1402,Z5658,Z1402,Z1402⟩,⟨(R Z2188 u74 74),Z6593,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3026,Z7053,Z3026,Z3026⟩⟩,⟨⟨Z692,Z4959,(R Z7709 u37 37),Z692⟩,⟨(R u32 Z1575 32),Z5994,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R Z6731 u74 74),Z2329,Z2329⟩,⟨Z3260,(R (R Z7153 u54 54) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z989,Z5186,(R (R (R Z7809 u37 37) u54 54) u118 118),Z989⟩,⟨(R u67 Z1809 67),(R Z6176 u74 74),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2473 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3462,(R (R Z7266 u37 37) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3739,Z7444,(R Z299 u66 66)⟩,⟨Z1284,Z5433,Z1284,Z1284⟩,⟨(R u48 Z2041 48),Z6425,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2876 119),Z6992,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u67 Z546 67),Z4773,Z7564,(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z5707,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6632,Z2218,Z2218⟩,⟨Z3052,Z7076,Z3052,Z3052⟩⟩,⟨⟨Z746,Z5059,(R Z7742 u37 37),Z746⟩,⟨(R u96 Z1607 96),(R Z6034 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),(R Z6755 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,(R Z7182 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1028,Z5225,(R (R Z7834 u54 54) u118 118),Z1028⟩,⟨Z1848,(R Z6224 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2512 113),(R Z6873 u61 61),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,(R (R (R (R Z7286 u54 54) u61 61) u74 74) u118 118),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3591,(R Z7319 u61 61),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5267,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6290 u61 61),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2645,Z6899,Z2645,Z2645⟩⟩,⟨⟨Z336,Z3832,Z7486,Z336⟩,⟨(R Z1354 u74 74),Z5491,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6510,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7015 u37 37) u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4848,(R (R Z7611 u37 37) u61 61),Z618⟩,⟨Z1511,Z5815,Z1511,Z1511⟩,⟨(R u48 Z2247 48),(R Z6672 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,Z7104,Z3144,Z3144⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5104,(R Z7769 u37 37),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6104 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z6796,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,(R (R Z7219 u37 37) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z7368,Z184⟩,⟨(R u119 Z1184 119),Z5336,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1974 u118 118),(R (R Z6330 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2671,Z6925,Z2671,Z2671⟩⟩,⟨⟨Z379,Z3864,Z7525,Z379⟩,⟨Z1378,Z5581,Z1378,Z1378⟩,⟨Z2156,(R Z6566 u61 61),Z2156,Z2156⟩,⟨Z2995,(R Z7039 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z648,Z4923,(R (R Z7692 u54 54) u118 118),Z648⟩,⟨(R u96 Z1546 96),Z5956,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6713,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3205 u118 118),(R Z7137 u37 37),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z941,Z5144,(R (R Z7789 u54 54) u118 118),Z941⟩,⟨(R (R Z1761 u66 66) u97 97),Z6146,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),Z6837,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7251 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3701,Z7401,Z263⟩,⟨(R u96 Z1238 96),Z5379,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z6396,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2833 119),(R (R Z6954 u54 54) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z512,Z4733,(R Z7544 u37 37),Z512⟩,⟨Z1407,Z5668,Z1407,Z1407⟩,⟨Z2199,(R Z6598 u61 61),Z2199,Z2199⟩,⟨Z3032,Z7059,Z3032,Z3032⟩⟩,⟨⟨Z706,Z4986,(R (R Z7713 u54 54) u118 118),Z706⟩,⟨(R u32 Z1579 32),(R Z5999 u37 37),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z6738,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7158 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z5197,(R (R Z7816 u37 37) u61 61),Z993⟩,⟨Z1820,(R Z6190 u74 74),Z1820,Z1820⟩,⟨(R u112 Z2477 112),(R (R (R Z6858 u37 37) u54 54) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,(R (R (R Z7271 u37 37) u61 61) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z308,Z3759,Z7451,Z308⟩,⟨(R (R Z1304 u73 73) u81 81),Z5437,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4778,(R (R Z7583 u54 54) u118 118),Z557⟩,⟨(R u96 Z1450 96),Z5733,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z6644,Z2226,Z2226⟩,⟨Z3077,(R Z7081 u61 61),Z3077,Z3077⟩⟩,⟨⟨Z761,Z5064,(R (R Z7747 u37 37) u61 61),Z761⟩,⟨(R u32 Z1633 32),Z6044,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R (R Z7187 u61 61) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z1034,Z5240,(R Z7841 u61 61),Z1034⟩,⟨Z1856,Z6234,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6881,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,Z7293,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3615,(R Z7345 u37 37),Z158⟩,⟨(R Z1121 u54 54),Z5280,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1942,Z6305,Z1942,Z1942⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6907 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3849,(R Z7493 u37 37),Z346⟩,⟨(R Z1358 u74 74),Z5506,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2121,Z6522,Z2121,Z2121⟩,⟨Z2979,Z7020,Z2979,Z2979⟩⟩,⟨⟨Z626,Z4870,Z7620,Z626⟩,⟨(R Z1516 u85 85),Z5849,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2254 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3155 u117 117),Z7119,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5117,(R Z7774 u37 37),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6118,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),(R (R Z6801 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,(R Z7224 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3654,(R Z7374 u37 37),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),Z5345,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1995,Z6344,Z1995,Z1995⟩,⟨Z2675,(R Z6931 u61 61),Z2675,Z2675⟩⟩,⟨⟨Z398,Z3875,(R Z7530 u61 61),Z398⟩,⟨Z1389,Z5597,Z1389,Z1389⟩,⟨Z2164,Z6574,Z2164,Z2164⟩,⟨Z2999,(R Z7044 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4931,(R Z7697 u37 37),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R Z5963 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6721,Z2295,Z2295⟩,⟨Z3211,Z7142,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5151,(R Z7796 u61 61),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6158,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z6841,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R (R Z7256 u61 61) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3708,Z7408,(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z5405,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z6408,Z2021,Z2021⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6983,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z531,Z4745,Z7549,Z531⟩,⟨(R u32 Z1414 32),Z5686,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R (R (R Z6609 u37 37) u54 54) u118 118),Z2204,Z2204⟩,⟨Z3044,(R (R Z7063 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z735,Z5007,(R (R Z7724 u54 54) u118 118),Z735⟩,⟨(R u96 Z1599 96),Z6008,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,(R (R Z6743 u54 54) u118 118),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7165 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1005,Z5208,Z7821,Z1005⟩,⟨Z1833,(R (R Z6202 u37 37) u74 74),Z1833,Z1833⟩,⟨(R u112 Z2481 112),Z6863,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,(R Z7276 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z315,Z3763,Z7458,Z315⟩,⟨Z1309,Z5441,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z6442,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2934 113),(R Z7001 u37 37),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,Z4800,(R (R Z7592 u54 54) u118 118),Z567⟩,⟨(R u96 Z1457 96),Z5746,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,(R Z6652 u61 61),Z2230,Z2230⟩,⟨Z3086,(R Z7087 u37 37),Z3086,Z3086⟩⟩,⟨⟨Z772,Z5068,Z7752,Z772⟩,⟨(R u32 Z1642 32),Z6062,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z6771 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R (R (R Z7197 u54 54) u74 74) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z1039,Z5252,(R (R (R Z7848 u54 54) u61 61) u118 118),Z1039⟩,⟨Z1860,Z6252,Z1860,Z1860⟩,⟨(R Z2574 u118 118),Z6885,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3555,Z7310,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u53 (R u21 Z1046 21) 53),Z5260,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1868,Z6270,Z1868,Z1868⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6891,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3800,Z7472,(R Z323 u3 3)⟩,⟨Z1329,Z5460,Z1329,Z1329⟩,⟨(R u112 Z2073 112),Z6498,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨Z590,Z4809,(R (R Z7600 u54 54) u118 118),Z590⟩,⟨(R u21 Z1477 21),Z5776,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2237,Z6665,Z2237,Z2237⟩,⟨Z3103,Z7093,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5075,(R Z7758 u61 61),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z6076,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6784,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3352,(R (R Z7207 u37 37) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3620,Z7356,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5303,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1954,Z6315,Z1954,Z1954⟩,⟨Z2664,(R (R (R Z6912 u54 54) u74 74) u118 118),Z2664,Z2664⟩⟩,⟨⟨Z357,Z3857,Z7516,Z357⟩,⟨Z1369,Z5543,Z1369,Z1369⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z2987,(R Z7026 u61 61),Z2987,Z2987⟩⟩,⟨⟨Z634,Z4906,Z7630,Z634⟩,⟨(R u32 Z1523 32),Z5870,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6702,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7128,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z924,Z5133,Z7780,Z924⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6131,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6813 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,(R (R (R Z7243 u54 54) u74 74) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3675,Z7380,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1218 32),Z5360,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),Z6366,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2680,Z6940,Z2680,Z2680⟩⟩,⟨⟨Z472,Z3880,Z7536,Z472⟩,⟨Z1399,Z5635,Z1399,Z1399⟩,⟨(R Z2184 u74 74),(R (R Z6582 u54 54) u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7050 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4946,(R Z7705 u37 37),Z678⟩,⟨(R u96 Z1561 96),Z5978,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,(R (R Z6726 u54 54) u118 118),Z2326,Z2326⟩,⟨(R u119 Z3251 119),(R Z7150 u37 37),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u67 Z972 67),Z5183,(R Z7805 u37 37),(R u67 Z972 67)⟩,⟨Z1796,(R Z6172 u74 74),Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z6847 u61 61),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,(R Z7262 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3721,Z7438,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5425,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R Z6420 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u55 55),Z6989,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u67 Z543 67),Z4762,(R (R Z7558 u54 54) u118 118),(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z5702,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,(R (R Z6626 u37 37) u61 61),Z2212,Z2212⟩,⟨Z3049,Z7072,Z3049,Z3049⟩⟩,⟨⟨Z740,Z5053,(R (R Z7736 u54 54) u118 118),Z740⟩,⟨(R u96 Z1604 96),(R Z6026 u61 61),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,(R Z6750 u74 74),Z2344,Z2344⟩,⟨Z3320,(R Z7178 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5216,Z7830,Z1018⟩,⟨Z1845,(R (R (R Z6214 u54 54) u74 74) u118 118),Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,(R (R Z7282 u61 61) u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3564,Z7314,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u53 (R u21 Z1057 21) 53),Z5264,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6282,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2616 113),Z6895,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u67 Z333 67),Z3829,(R (R Z7480 u54 54) u118 118),(R u67 Z333 67)⟩,⟨Z1342,Z5470,Z1342,Z1342⟩,⟨Z2084,(R Z6503 u37 37),Z2084,Z2084⟩,⟨Z2965,(R (R (R Z7011 u37 37) u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u74 74),Z4831,(R (R (R Z7607 u37 37) u54 54) u118 118),(R Z614 u74 74)⟩,⟨Z1499,Z5806,Z1499,Z1499⟩,⟨Z2241,(R Z6669 u61 61),Z2241,Z2241⟩,⟨Z3137,Z7098,Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5083,Z7766,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z6094,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6791,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,(R Z7212 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3639,(R Z7361 u61 61),(R u67 Z174 67)⟩,⟨(R u21 Z1160 21),Z5309,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨Z2668,Z6922,Z2668,Z2668⟩⟩,⟨⟨Z375,Z3861,Z7522,Z375⟩,⟨Z1375,Z5573,Z1375,Z1375⟩,⟨Z2145,Z6558,Z2145,Z2145⟩,⟨Z2991,(R Z7035 u61 61),Z2991,Z2991⟩⟩,⟨⟨(R Z643 u9 9),Z4915,(R Z7689 u37 37),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z5934 u54 54) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z6707 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,Z7134,Z3191,Z3191⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5141,Z7785,(R (R Z933 u66 66) u81 81)⟩,⟨Z1755,(R Z6138 u37 37),Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6832,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R Z7248 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z257,Z3684,(R (R Z7390 u54 54) u118 118),Z257⟩,⟨(R u96 Z1232 96),Z5375,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,(R (R Z6384 u54 54) u118 118),Z2014,Z2014⟩,⟨(R u119 Z2823 119),Z6948,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3884,(R Z7540 u37 37),(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z5659,Z1404,Z1404⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,⟨Z3028,Z7054,Z3028,Z3028⟩⟩,⟨⟨Z694,Z4973,(R Z7710 u37 37),Z694⟩,⟨(R u32 Z1576 32),Z5996,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,Z6733,Z2330,Z2330⟩,⟨Z3264,Z7155,Z3264,Z3264⟩⟩,⟨⟨Z990,Z5189,(R (R (R Z7810 u37 37) u54 54) u118 118),Z990⟩,⟨(R Z1812 u97 97),(R Z6178 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2474 112),Z6853,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3463,(R (R (R (R Z7267 u37 37) u54 54) u74 74) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z300,Z3741,Z7447,Z300⟩,⟨Z1287,Z5434,Z1287,Z1287⟩,⟨(R u48 Z2044 48),Z6426,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),(R Z6993 u37 37),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z548,Z4774,(R Z7566 u61 61),Z548⟩,⟨(R u96 Z1444 96),Z5712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R (R Z6634 u54 54) u118 118),Z2219,Z2219⟩,⟨Z3054,(R (R Z7077 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨Z747,Z5060,(R (R (R Z7743 u37 37) u54 54) u118 118),Z747⟩,⟨(R u96 Z1608 96),Z6038,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),(R (R Z6756 u37 37) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,(R (R (R Z7183 u54 54) u74 74) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1029,Z5229,(R (R Z7835 u54 54) u118 118),Z1029⟩,⟨Z1850,(R Z6226 u74 74),Z1850,Z1850⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6875 u54 54) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3512,(R Z7290 u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3596,Z7322,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1095,Z5269,Z1095,Z1095⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6292 u61 61),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2646,(R Z6900 u61 61),Z2646,Z2646⟩⟩,⟨⟨(R u67 Z343 67),Z3842,(R Z7487 u61 61),(R u67 Z343 67)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6512,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2973,Z7016,Z2973,Z2973⟩⟩,⟨⟨Z620,Z4854,(R (R Z7613 u54 54) u118 118),Z620⟩,⟨(R Z1513 u85 85),Z5816,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6678 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z7105,Z3147,Z3147⟩⟩,⟨⟨Z883,Z5109,(R Z7770 u37 37),Z883⟩,⟨(R u96 Z1655 96),Z6108,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z6797,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,(R Z7220 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3647,(R Z7369 u61 61),Z185⟩,⟨(R u119 Z1192 119),Z5337,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1976 u118 118),(R (R Z6332 u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2672,Z6926,Z2672,Z2672⟩⟩,⟨⟨Z382,Z3866,(R (R Z7526 u54 54) u118 118),Z382⟩,⟨Z1380,Z5583,Z1380,Z1380⟩,⟨Z2158,(R Z6569 u37 37),Z2158,Z2158⟩,⟨Z2996,(R Z7040 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4924,Z7694,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5958,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6714 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u118 118),Z7138,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5145,(R (R (R Z7790 u54 54) u61 61) u118 118),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6148,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),(R Z6838 u61 61),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,(R (R (R Z7252 u54 54) u74 74) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z267,Z3703,Z7402,Z267⟩,⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,(R Z6398 u61 61),Z2018,Z2018⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6961,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z518,Z4736,(R (R Z7545 u37 37) u61 61),Z518⟩,⟨Z1408,Z5669,Z1408,Z1408⟩,⟨Z2200,(R Z6600 u61 61),Z2200,Z2200⟩,⟨Z3035,(R Z7060 u37 37),Z3035,Z3035⟩⟩,⟨⟨(R Z720 u74 74),Z4992,Z7715,(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z6002,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,Z6739,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7160,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z995,Z5198,(R (R Z7817 u37 37) u61 61),Z995⟩,⟨Z1821,(R Z6192 u74 74),Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R Z6860 u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R Z7272 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z309,Z3760,(R Z7452 u61 61),Z309⟩,⟨(R (R Z1305 u73 73) u81 81),Z5438,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R (R Z6432 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2928 113),Z6998,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z558 67),Z4779,Z7588,(R u67 Z558 67)⟩,⟨(R u96 Z1451 96),Z5743,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2227,Z6646,Z2227,Z2227⟩,⟨Z3078,Z7084,Z3078,Z3078⟩⟩,⟨⟨Z763,Z5065,Z7748,Z763⟩,⟨(R u32 Z1636 32),Z6050,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),(R Z6762 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R Z7192 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1036,Z5242,(R Z7842 u61 61),Z1036⟩,⟨Z1857,Z6238,Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R Z6882 u61 61),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3524,Z7294,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3616,Z7346,Z159⟩,⟨Z1133,Z5284,Z1133,Z1133⟩,⟨(R Z1946 u37 37),Z6306,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6908 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u69 69),Z3852,(R (R Z7496 u54 54) u118 118),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5522,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6526,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2983,(R Z7021 u61 61),Z2983,Z2983⟩⟩,⟨⟨Z627,Z4875,Z7621,Z627⟩,⟨Z1519,Z5857,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R (R (R Z6685 u54 54) u61 61) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3156 u117 117),Z7121,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5120,(R (R Z7775 u37 37) u61 61),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R Z6805 u61 61),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,(R Z7225 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3656,(R Z7375 u37 37),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z5352,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6346 u61 61),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2676,Z6935,Z2676,Z2676⟩⟩,⟨⟨Z403,Z3876,(R Z7531 u37 37),Z403⟩,⟨Z1390,Z5601,Z1390,Z1390⟩,⟨Z2165,Z6576,Z2165,Z2165⟩,⟨Z3005,(R (R Z7045 u37 37) u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4932,Z7699,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),(R Z5964 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6722,Z2302,Z2302⟩,⟨(R (R Z3233 u55 55) u61 61),Z7143,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5152,(R (R (R Z7798 u37 37) u54 54) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6162,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2458 48),Z6842,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3451,(R (R Z7257 u37 37) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3710,Z7409,(R Z272 u2 2)⟩,⟨(R u96 Z1247 96),Z5414,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2023 119),Z6410,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6984 u37 37),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4746,Z7550,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5692,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R (R Z6610 u37 37) u54 54) u118 118),Z2205,Z2205⟩,⟨Z3045,Z7066,Z3045,Z3045⟩⟩,⟨⟨Z736,Z5015,(R (R Z7725 u54 54) u118 118),Z736⟩,⟨(R u96 Z1600 96),(R (R Z6010 u54 54) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z6745,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7166 u54 54) u61 61) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1014,Z5209,(R Z7822 u61 61),Z1014⟩,⟨Z1834,(R Z6206 u74 74),Z1834,Z1834⟩,⟨(R u112 Z2482 112),(R (R Z6864 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3496,(R (R Z7277 u61 61) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z316,Z3764,Z7459,Z316⟩,⟨Z1315,Z5442,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z6444,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),Z7002,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z568,Z4802,Z7594,Z568⟩,⟨(R u96 Z1458 96),Z5749,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2231,(R (R Z6654 u54 54) u118 118),Z2231,Z2231⟩,⟨Z3087,Z7088,Z3087,Z3087⟩⟩,⟨⟨Z773,Z5069,(R Z7753 u61 61),Z773⟩,⟨(R u96 Z1643 96),Z6063,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6773,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R Z7200 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1040,Z5253,Z1040,Z1040⟩,⟨Z1863,Z6254,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6886,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3533,(R (R Z7302 u54 54) u118 118),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3559,Z7311,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u21 Z1050 21),Z5261,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1869,Z6272,Z1869,Z1869⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6892,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z326 u3 3),Z3823,(R (R Z7474 u54 54) u118 118),(R Z326 u3 3)⟩,⟨Z1333,Z5467,Z1333,Z1333⟩,⟨(R u112 Z2074 112),Z6500,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R Z7008 u61 61),Z2958,Z2958⟩⟩,⟨⟨Z591,Z4810,Z7603,Z591⟩,⟨(R u21 Z1480 21),Z5785,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2238,Z6666,Z2238,Z2238⟩,⟨Z3104,(R Z7094 u61 61),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5076,(R (R Z7760 u54 54) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),(R (R Z6081 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6787,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3357,(R Z7208 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3632,(R (R Z7357 u54 54) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5304,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1955,Z6316,Z1955,Z1955⟩,⟨Z2665,(R Z6915 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z365,Z3858,(R (R Z7517 u54 54) u118 118),Z365⟩,⟨Z1370,Z5547,Z1370,Z1370⟩,⟨Z2138,Z6546,Z2138,Z2138⟩,⟨Z2988,(R (R Z7028 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z638,Z4908,(R Z7631 u61 61),Z638⟩,⟨(R u32 Z1530 32),Z5871,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3181 u61 61),Z7130,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z927,Z5137,(R Z7781 u61 61),Z927⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6132,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6829,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3424,(R Z7245 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3677,(R (R Z7383 u54 54) u118 118),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1219 32),Z5362,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z6370 u37 37),Z2007,Z2007⟩,⟨(R u119 Z2818 119),(R (R Z6941 u54 54) u118 118),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z475,Z3881,Z7537,Z475⟩,⟨Z1400,Z5637,Z1400,Z1400⟩,⟨(R Z2185 u74 74),(R (R Z6584 u54 54) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7051 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4953,(R Z7706 u37 37),Z679⟩,⟨(R u32 Z1573 32),Z5986,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6729,Z2327,Z2327⟩,⟨(R u119 Z3252 119),(R (R Z7151 u37 37) u61 61),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u67 Z979 67),Z5184,(R Z7806 u37 37),(R u67 Z979 67)⟩,⟨(R u67 Z1798 67),(R Z6174 u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2471 48),(R Z6848 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3458,(R Z7263 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3733,(R (R Z7439 u54 54) u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5431,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6422,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u54 54),Z6990,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z544,Z4763,(R (R Z7559 u54 54) u118 118),Z544⟩,⟨(R u32 Z1431 32),Z5704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2214,(R (R Z6628 u37 37) u61 61),Z2214,Z2214⟩,⟨Z3050,Z7073,Z3050,Z3050⟩⟩,⟨⟨Z741,Z5057,Z7738,Z741⟩,⟨(R u96 Z1605 96),Z6030,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,(R Z6751 u74 74),Z2345,Z2345⟩,⟨Z3321,(R (R Z7180 u37 37) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z1019,Z5217,(R Z7831 u61 61),Z1019⟩,⟨Z1846,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1846,Z1846⟩,⟨(R u113 Z2506 113),Z6871,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3566,(R (R Z7315 u54 54) u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u53 (R u21 Z1058 21) 53),Z5265,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6286,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3830,(R (R Z7481 u54 54) u118 118),Z334⟩,⟨Z1348,Z5480,Z1348,Z1348⟩,⟨(R (R Z2105 u9 9) u33 33),Z6506,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7013 u37 37),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4839,(R Z7609 u37 37),Z616⟩,⟨Z1504,Z5810,Z1504,Z1504⟩,⟨Z2242,(R Z6670 u61 61),Z2242,Z2242⟩,⟨Z3141,(R Z7099 u37 37),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5089,(R Z7767 u61 61),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6098 u61 61),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z6792 u61 61),Z2401,Z2401⟩,⟨Z3384,(R Z7213 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3641,(R Z7362 u37 37),(R u67 Z176 67)⟩,⟨(R Z1173 u55 55),Z5314,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1968,Z6324,Z1968,Z1968⟩,⟨Z2669,Z6923,Z2669,Z2669⟩⟩,⟨⟨Z377,Z3862,(R Z7523 u37 37),Z377⟩,⟨Z1376,Z5574,Z1376,Z1376⟩,⟨Z2146,Z6562,Z2146,Z2146⟩,⟨Z2993,(R Z7036 u61 61),Z2993,Z2993⟩⟩,⟨⟨(R Z644 u9 9),Z4916,Z7690,(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),(R Z5951 u61 61),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6710 u61 61),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3194,Z7135,Z3194,Z3194⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5142,(R Z7786 u61 61),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),(R Z6140 u37 37),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2433 112),Z6833,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R (R Z7249 u37 37) u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3697,(R (R (R Z7391 u54 54) u61 61) u118 118),Z261⟩,⟨(R u96 Z1235 96),Z5376,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z6390,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2830 119),(R Z6951 u37 37),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3885,(R (R (R Z7541 u37 37) u54 54) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨Z1405,Z5660,Z1405,Z1405⟩,⟨Z2191,Z6595,Z2191,Z2191⟩,⟨Z3029,Z7055,Z3029,Z3029⟩⟩,⟨⟨Z695,Z4980,(R (R Z7711 u37 37) u61 61),Z695⟩,⟨(R u32 Z1577 32),(R Z5997 u37 37),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6734,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7156,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z991,Z5195,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z991⟩,⟨Z1818,(R Z6182 u74 74),Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6854,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3464,(R (R Z7269 u37 37) u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z303,Z3756,(R (R Z7448 u54 54) u118 118),Z303⟩,⟨(R (R Z1301 u73 73) u81 81),Z5435,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),Z6427,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z6994,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u67 Z555 67),Z4775,Z7578,(R u67 Z555 67)⟩,⟨(R u96 Z1445 96),Z5720,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R (R Z6636 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3073,Z7079,Z3073,Z3073⟩⟩,⟨⟨Z748,Z5062,(R Z7745 u37 37),Z748⟩,⟨(R u32 Z1628 32),Z6040,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),(R Z6757 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z7185 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1030,Z5230,(R (R (R Z7836 u54 54) u61 61) u118 118),Z1030⟩,⟨Z1852,(R Z6228 u74 74),Z1852,Z1852⟩,⟨(R u113 Z2550 113),(R (R Z6876 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3514,(R (R Z7291 u61 61) u74 74),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3613,(R Z7324 u37 37),(R u67 Z139 67)⟩,⟨(R u21 Z1100 21),Z5271,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1924,Z6294,Z1924,Z1924⟩,⟨Z2647,(R Z6902 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u67 Z344 67),Z3847,(R Z7488 u61 61),(R u67 Z344 67)⟩,⟨(R Z1356 u74 74),Z5499,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2110,(R (R Z6514 u54 54) u118 118),Z2110,Z2110⟩,⟨Z2976,(R (R Z7017 u54 54) u118 118),Z2976,Z2976⟩⟩,⟨⟨Z621,Z4860,Z7615,Z621⟩,⟨(R Z1514 u85 85),Z5834,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2249 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),(R Z7106 u61 61),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z894,Z5110,(R (R (R Z7771 u37 37) u54 54) u118 118),Z894⟩,⟨(R u96 Z1656 96),Z6110,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R Z6798 u37 37),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z7221 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3649,(R Z7371 u37 37),Z186⟩,⟨(R Z1195 u85 85),Z5340,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1977,Z6338,Z1977,Z1977⟩,⟨Z2673,(R (R Z6927 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z391,Z3868,Z7528,Z391⟩,⟨Z1385,Z5585,Z1385,Z1385⟩,⟨Z2159,(R Z6570 u37 37),Z2159,Z2159⟩,⟨Z2997,(R Z7042 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4926,Z7695,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5960,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6716,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u118 118),Z7139,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5146,Z7794,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6150 u54 54) u118 118),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z6839,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,(R Z7254 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3704,Z7404,(R Z268 u2 2)⟩,⟨(R u96 Z1242 96),Z5389,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2019 119),(R Z6400 u61 61),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z6966 u54 54) u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z519,Z4737,Z7546,Z519⟩,⟨Z1409,Z5671,Z1409,Z1409⟩,⟨Z2202,(R Z6602 u37 37),Z2202,Z2202⟩,⟨Z3041,Z7061,Z3041,Z3041⟩⟩,⟨⟨(R Z723 u74 74),Z5001,(R (R Z7718 u54 54) u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z6004,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,(R Z6740 u37 37),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7161,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z996,Z5202,(R (R Z7818 u54 54) u118 118),Z996⟩,⟨Z1822,(R Z6194 u74 74),Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R Z6861 u37 37),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z310,Z3761,Z7455,Z310⟩,⟨(R (R Z1306 u73 73) u81 81),Z5439,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z6438,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),Z6999,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4785,Z7590,(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5744,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z6648,Z2228,Z2228⟩,⟨Z3080,Z7085,Z3080,Z3080⟩⟩,⟨⟨Z768,Z5066,(R (R Z7749 u54 54) u118 118),Z768⟩,⟨(R u32 Z1638 32),Z6052,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),(R (R Z6763 u61 61) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R Z7193 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1037,Z5247,(R (R Z7846 u54 54) u118 118),Z1037⟩,⟨Z1858,Z6242,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6883 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7297,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3617,(R (R Z7348 u54 54) u118 118),Z160⟩,⟨Z1138,Z5287,Z1138,Z1138⟩,⟨(R (R Z1948 u37 37) u54 54),Z6307,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6909 u37 37) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3854,Z7512,Z353⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),Z6528,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2984,(R (R Z7022 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z628,Z4877,(R (R Z7624 u54 54) u118 118),Z628⟩,⟨(R u32 Z1520 32),Z5859,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3157 u117 117),Z7122,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5122,Z7776,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z6808,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3412,(R Z7238 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3658,(R (R Z7376 u37 37) u61 61),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z5353,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6348 u61 61),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2677,Z6936,Z2677,Z2677⟩⟩,⟨⟨Z404,Z3877,Z7532,Z404⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨Z2167,Z6578,Z2167,Z2167⟩,⟨Z3006,(R Z7046 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z671,Z4939,(R (R Z7700 u54 54) u118 118),Z671⟩,⟨(R u96 Z1558 96),Z5966,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,(R Z6723 u37 37),Z2308,Z2308⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7144 u61 61),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z967,Z5160,(R Z7801 u37 37),Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6164,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2459 48),(R (R Z6843 u54 54) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3452,(R Z7258 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z287,Z3715,(R (R Z7418 u54 54) u118 118),Z287⟩,⟨Z1254,Z5416,Z1254,Z1254⟩,⟨Z2025,Z6414,Z2025,Z2025⟩,⟨Z2840,Z6985,Z2840,Z2840⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4751,(R Z7551 u61 61),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5694,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,(R (R (R Z6611 u37 37) u54 54) u118 118),Z2209,Z2209⟩,⟨Z3046,Z7068,Z3046,Z3046⟩⟩,⟨⟨Z737,Z5028,(R (R (R Z7726 u54 54) u61 61) u118 118),Z737⟩,⟨(R u96 Z1601 96),(R (R Z6012 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z6746,Z2341,Z2341⟩,⟨Z3317,Z7170,Z3317,Z3317⟩⟩,⟨⟨Z1015,Z5211,(R (R Z7824 u54 54) u118 118),Z1015⟩,⟨Z1840,(R Z6208 u74 74),Z1840,Z1840⟩,⟨(R u112 Z2483 112),Z6866,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z320,Z3793,(R Z7460 u61 61),Z320⟩,⟨Z1316,Z5453,Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R Z6446 u61 61),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2937 113),Z7003,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z581,Z4803,Z7595,Z581⟩,⟨Z1466,Z5751,Z1466,Z1466⟩,⟨Z2234,(R (R Z6656 u54 54) u118 118),Z2234,Z2234⟩,⟨Z3094,Z7089,Z3094,Z3094⟩⟩,⟨⟨Z774,Z5070,(R (R Z7754 u54 54) u118 118),Z774⟩,⟨(R u96 Z1644 96),Z6066,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R (R Z6774 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z7202 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1041,Z5257,Z1041,Z1041⟩,⟨Z1865,Z6258,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7304,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35566 ok35566)
