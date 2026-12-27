import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s41135 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 17114587327) (lf 7231754255613330292744) (lf 2113540)) (node (lf 8117414157133615939724) (lf 981877088682983464) (lf 7305793443383040573466) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 9372026963314640552008) (lf 8120901719) (lf 8120901719))) (node (node (lf 42334217707533) (lf 3359007) (lf 8560172030501967134728) (lf 42334217707533)) (node (lf 6715398561535624495238) (lf 1135023665269669972) (lf 15838576682) (lf 6715398561535624495238)) (node (lf 963883583378350214) (lf 8855337967672552390696) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8523603999) (lf 1157554855733985288) (lf 8523603999) (lf 8523603999))) (node (node (lf 114910844559503) (lf 3391821) (lf 8707745985290935238668) (lf 114910844559503)) (node (lf 61026184060971) (lf 9371756716550672252944) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114897932) (lf 7822347323339725979692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621220008) (lf 17248190484) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7896026205551422750854) (lf 756694357259911184) (lf 7231862348601457147924) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 6862945485923151052828) (lf 105015642742935) (lf 105015642742935)) (node (lf 7583965201) (lf 7896107282434980642868) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 1157533967026012198) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 5682263782215928414216) (lf 4630683653)) (node (lf 86441664369572614550798350) (lf 819750800632234030) (lf 107763145932836) (lf 86441664369572614550798350)) (node (lf 516145) (lf 9371864810638310735902) (lf 516145) (lf 516145)) (node (lf 14564270233) (lf 9298140911126400680014) (lf 14564270233) (lf 14564270233))) (node (node (lf 918828891648401546) (lf 3457321) (lf 78074720927756) (lf 918828891648401546)) (node (lf 128104447402149) (lf 6641512492847125954576) (lf 127556503011396) (lf 128104447402149)) (node (lf 110514274869385) (lf 9371909852132142661672) (lf 110514274869385) (lf 110514274869385)) (node (lf 106390194915959185433296928) (lf 10805673996) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 15944596496389) (lf 3408225) (lf 8560027918612425900046) (lf 15944596496389)) (node (lf 131403384938639) (lf 9371864802941729341456) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 9371756733043346669614) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 1157536164975558678) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576584) (lf 774708756306296856) (lf 108861583835156) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 6862999529118679597084) (lf 12416639145) (lf 12416639145)) (node (lf 14631485652) (lf 9371846809433940754486) (lf 14631485652) (lf 14631485652)) (node (lf 16913465524) (lf 141302814277674) (lf 16913465524) (lf 16913465524)))) (node (node (node (lf 40133852274697) (lf 3326217) (lf 693629112224530440) (lf 40133852274697)) (node (lf 270361) (lf 1080963977066709046) (lf 8781695104366632828964) (lf 270361)) (node (lf 1515681) (lf 7895981175048344272936) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 9372081016405773746266) (lf 1810525) (lf 1810525))) (node (node (lf 96217938927759) (lf 3424565) (lf 84671790792716) (lf 96217938927759)) (node (lf 32438747504683) (lf 7526983229984559317008) (lf 8560199086184591867974) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 6715425585324827770924) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925351) (lf 725164211931660302) (lf 1925351) (lf 1925351))) (node (node (lf 117108525703317) (lf 3285391) (lf 107761669537806) (lf 117108525703317)) (node (lf 7583703081) (lf 9371702677753190219800) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 8855337970971087274030) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 1157536165243994138) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102814874558603) (lf 810737553593761820) (lf 7305658333195195957270) (lf 102814874558603)) (node (lf 104466222637210) (lf 7822338307344378200092) (lf 104466222637210) (lf 104466222637210)) (node (lf 14295802005) (lf 9371864826031473524794) (lf 14295802005) (lf 14295802005)) (node (lf 139653413519542) (lf 891820489163980868) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 110512261243017) (lf 3277079) (lf 8560036922513145774088) (lf 110512261243017)) (node (lf 94569275629730) (lf 1080973872671359048) (lf 7453367402570055188518) (lf 94569275629730)) (node (lf 13691846853) (lf 7822230227550390878248) (lf 13691846853) (lf 13691846853)) (node (lf 16980353237) (lf 1157507576733286408) (lf 16980353237) (lf 16980353237))) (node (node (lf 9346855575561) (lf 3293509) (lf 8560036924712169029644) (lf 9346855575561)) (node (lf 90673421238059478307602444) (lf 7822194185559232315408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053962173398221003) (lf 7896044227642150830124) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642281) (lf 1157536164438687758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87421443301523) (lf 3506553) (lf 8781559984283183562766) (lf 87421443301523)) (node (lf 11363464596172608667668) (lf 7527172385566955733016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8781650092566125297862) (lf 9150666020136072118318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 891802896977936420) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237069845) (lf 918823944785068062) (lf 91269800181786) (lf 51129237069845)) (node (lf 12685107373) (lf 6420241643651337650206) (lf 12685107373) (lf 12685107373)) (node (lf 14564384919) (lf 9372062984415078187066) (lf 14564384919) (lf 14564384919)) (node (lf 1040475) (lf 1157554859894734918) (lf 1040475) (lf 1040475))))) (node (node (node (node (lf 1204363) (lf 1056895) (lf 5534662808028219293704) (lf 1204363)) (node (lf 34636696870935) (lf 1144006675268616232) (lf 8781695098869074690074) (lf 34636696870935)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 8043708269816829296716) (lf 5973385241) (lf 5973385241))) (node (node (lf 9887797121271134789636) (lf 3178789) (lf 8560181037701221892104) (lf 9887797121271134789636)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 1062957271447273514) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7822338313941447966760) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1157503178955145228) (lf 14967070879) (lf 14967070879))) (node (node (lf 6493974569610265067656) (lf 3359055) (lf 8707908114877520871436) (lf 6493974569610265067656)) (node (lf 34637770743823) (lf 9371765723749927010320) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849541) (lf 7896161321232462676012) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723322570) (lf 909815645347594260) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 48929945346069) (lf 837759150552727568) (lf 8781388850795878055956) (lf 48929945346069)) (node (lf 855785096552431766) (lf 6862963500321660567580) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027448465) (lf 9371864822732938641460) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 1157554857747251238) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 7231790284410349322248) (lf 11208302727)) (node (lf 122606218076311) (lf 927837191689322542) (lf 129753378816036) (lf 122606218076311)) (node (lf 1056825) (lf 8043744273325080887326) (lf 1056825) (lf 1056825)) (node (lf 6241869899) (lf 9372026966613175435342) (lf 6241869899) (lf 6241869899))) (node (node (lf 25840603766799) (lf 3244331) (lf 6051198665889813790732) (lf 25840603766799)) (node (lf 128104447402121) (lf 7822104113566684741648) (lf 127556637229126) (lf 128104447402121)) (node (lf 119310502125705) (lf 9372062974519473537064) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105567) (lf 891801246301208588) (lf 2105567) (lf 2105567))) (node (node (lf 46731190509573) (lf 3514795) (lf 7231871352502177021966) (lf 46731190509573)) (node (lf 1071953480082833550) (lf 9372080975723843518480) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898083468) (lf 9371765740242601426990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 1157555956185153558) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50029859676187) (lf 900809545872900120) (lf 130851816718356) (lf 50029859676187)) (node (lf 12416622745) (lf 8043600157037493141532) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 9371900852629469298742) (lf 1744981) (lf 1744981)) (node (lf 138555109834932) (lf 141303216980010) (lf 138555109834932) (lf 138555109834932)))) (node (node (node (lf 9740205143287027277828) (lf 3211535) (lf 738665108498317320) (lf 9740205143287027277828)) (node (lf 1319065) (lf 918836589504331834) (lf 891803990382428198) (lf 1319065)) (node (lf 2105505) (lf 6862972514117985091624) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 88519813898248) (lf 6241869853) (lf 6241869853))) (node (node (lf 113810124955787) (lf 3522871) (lf 6125057699778824273932) (lf 113810124955787)) (node (lf 163831125229611) (lf 7379454313390888255504) (lf 8781695125257353756746) (lf 163831125229611)) (node (lf 50033081294923) (lf 8043591158634331406380) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 1157516373229092878) (lf 16040927463) (lf 16040927463))) (node (node (lf 954848893111279762) (lf 3408241) (lf 129751902421006) (lf 954848893111279762)) (node (lf 11879702673) (lf 7379481339386699038744) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 8855355985369596788782) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541343790) (lf 1157555956453589018) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 120407194820747) (lf 918823944650850332) (lf 108861718052886) (lf 120407194820747)) (node (lf 1548349) (lf 9371873816738053865500) (lf 1548349) (lf 1548349)) (node (lf 14564368533) (lf 9298086856935755857978) (lf 14564368533) (lf 14564368533)) (node (lf 13872528070709319761976) (lf 1157536168062566468) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 900812294652502150) (lf 3473689) (lf 882780298319052808) (lf 900812294652502150)) (node (lf 30239724216359) (lf 927853684363739212) (lf 8560181054193896308774) (lf 30239724216359)) (node (lf 47834058006599) (lf 7527091329569755938856) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 88519813185544) (lf 16980353181) (lf 16980353181))) (node (node (lf 44531361898505) (lf 3227975) (lf 882782497342308364) (lf 44531361898505)) (node (lf 103915460010125) (lf 6862972500923845558288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398212746) (lf 7527172396562072010796) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1621357445551554600) (lf 1157554856136638478) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 100615985504407) (lf 3391869) (lf 82473304375316) (lf 100615985504407)) (node (lf 12685058213) (lf 9371846792941266337816) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125265038) (lf 9372080992216517935150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 1062939679260966945) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237020685) (lf 1080953531370700830) (lf 8707610884998695272474) (lf 51129237020685)) (node (lf 12685058205) (lf 8043555122140730982430) (lf 12685058205) (lf 12685058205)) (node (lf 14967038151) (lf 8043699260418551283784) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 1157552661139882058) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 872488965) (lf 2105599) (lf 78074452492296) (lf 872488965)) (node (lf 52231030431771) (lf 918828892922937388) (lf 8560036937906308562980) (lf 52231030431771)) (node (lf 17114325179) (lf 9150422816960100646942) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 8855419052257054507084) (lf 14564384981) (lf 14564384981))) (node (node (lf 112710479093899) (lf 3326245) (lf 8707773004689676255240) (lf 112710479093899)) (node (lf 57727112241161) (lf 1117024659922944112) (lf 1062958370958917674) (lf 57727112241161)) (node (lf 40136939708425) (lf 7822347321140702724136) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587343) (lf 1157507577001721868) (lf 17114587343) (lf 17114587343))) (node (node (lf 7674638256168252833928) (lf 3424597) (lf 7453151216593801478158) (lf 7674638256168252833928)) (node (lf 61027123585039) (lf 8043618164838932889616) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849485) (lf 9298140892434703007788) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 1157555956050935828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 954852740864573456) (lf 7305658332095684329492) (lf 84122774184073)) (node (lf 8120639543) (lf 9297933718055750565916) (lf 8120639543) (lf 8120639543)) (node (lf 16174948553) (lf 9371927873127721943092) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 2105386) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 6051207670890045292552) (lf 13355835527)) (node (lf 7010483411371519295630) (lf 1080959579020197934) (lf 8560172045895129923620) (lf 7010483411371519295630)) (node (lf 1564849) (lf 9371927861033094037534) (lf 1564849) (lf 1564849)) (node (lf 14832853195) (lf 9372026969911710318676) (lf 14832853195) (lf 14832853195))) (node (node (lf 1216014782356914191) (lf 3375405) (lf 7305577262904345001996) (lf 1216014782356914191)) (node (lf 128105521160357) (lf 7379400270195359711248) (lf 129755928952906) (lf 128105521160357)) (node (lf 128107668906181) (lf 7379481350381815316524) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 1044923633632083980) (lf 2105565) (lf 2105565))) (node (node (lf 10182981046451145187332) (lf 3309929) (lf 8707610878401625505806) (lf 10182981046451145187332)) (node (lf 1450033) (lf 8043492068447412797464) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 8043618181331607306286) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416012) (lf 88521021145114) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1270064574955225115) (lf 981874339165716504) (lf 7453376399873705295892) (lf 1270064574955225115)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 1531274456747122708) (lf 9372062982216054931510) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 16711999703) (lf 13557309514) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 92918464454791) (lf 3375377) (lf 7453223270889304653832) (lf 92918464454791)) (node (lf 1351717) (lf 981886984287633466) (lf 1071947978161602598) (lf 1351717)) (node (lf 46734143692805) (lf 7822203205952626606120) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369933) (lf 141303082745889) (lf 8389369933) (lf 8389369933))) (node (node (lf 113811198697607) (lf 3440961) (lf 7453223273088327909388) (lf 113811198697607)) (node (lf 24741897609229) (lf 8043537100045640073232) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 7527091331768779194412) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958119) (lf 10805690382) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 3506545) (lf 8560172033800502018062) (lf 1237015)) (node (lf 16174686381) (lf 7379508360984463310872) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 8855364992568851546158) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 1157516374705487908) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8043492070650799079562) (lf 981874339434151964) (lf 130851950936086) (lf 8043492070650799079562)) (node (lf 8389107771) (lf 9150566931048665137180) (lf 8389107771) (lf 8389107771)) (node (lf 1761367) (lf 9371909862027747311674) (lf 1761367) (lf 1761367)) (node (lf 16712016089) (lf 1157554859760517188) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13624254603) (lf 3277083) (lf 107761266884616) (lf 13624254603)) (node (lf 161631833489447) (lf 1144026466477916236) (lf 8781559997477323096102) (lf 161631833489447)) (node (lf 179226167328839) (lf 7600896320263237877800) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087631) (lf 882794046778015752) (lf 6376087631) (lf 6376087631))) (node (node (lf 82209907356971112272592904) (lf 3457353) (lf 1071933684510441484) (lf 82209907356971112272592904)) (node (lf 846773498580074636) (lf 7822203192758487072784) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 9298059827641410191404) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 725164212334313492) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782161559) (lf 3539325) (lf 8559964871516177481748) (lf 118209782161559)) (node (lf 1499191) (lf 9372062965723380514840) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 7896026217641687826484) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 91270269976614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280076) (lf 810740302842593320) (lf 1062934181702877210) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 7600842271570151194654) (lf 16980091037) (lf 16980091037)) (node (lf 14430036119) (lf 8855365006862502707272) (lf 14430036119) (lf 14430036119)) (node (lf 16980484317) (lf 1157554862176436328) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1409392645) (lf 3162371) (lf 8559928836122088685576) (lf 1409392645)) (node (lf 52231030431759) (lf 1080958479508570156) (lf 882795691481841700) (lf 52231030431759)) (node (lf 12819226783) (lf 7600959365160463040542) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 9372062994310682837068) (lf 14564368585) (lf 14564368585))) (node (node (lf 112711552868493) (lf 3309863) (lf 8781713103371979554824) (lf 112711552868493)) (node (lf 89464347826477860678565896) (lf 5829855753602429288464) (lf 1071984262045827114) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 9371873823335123632168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778329) (lf 738678858970333196) (lf 778329) (lf 778329))) (node (node (lf 10403111059) (lf 3424599) (lf 738668407033200654) (lf 10403111059)) (node (lf 131403519221927) (lf 7896107262643771342864) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 7379508373079091216430) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639371844329504812) (lf 141297310842902) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 119307280490633) (lf 1116982327450206224) (lf 9932455956) (lf 119307280490633)) (node (lf 3825541145) (lf 7527055294175667142684) (lf 3825541145) (lf 3825541145)) (node (lf 14698602709) (lf 9371783759039157452854) (lf 14698602709) (lf 14698602709)) (node (lf 16980582581) (lf 141300532297770) (lf 16980582581) (lf 16980582581)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7231799291609604079624) (lf 7305658333200028598407)) (node (lf 8191210140627843072142) (lf 954862087988478004) (lf 8707755005684329529380) (lf 8191210140627843072142)) (node (lf 1548465) (lf 6862963506918730334248) (lf 1548465) (lf 1548465)) (node (lf 14967070875) (lf 9298239996915272777818) (lf 14967070875) (lf 14967070875))) (node (node (lf 113809185431691) (lf 3359023) (lf 82472767504396) (lf 113809185431691)) (node (lf 8560081976655523119240) (lf 6198817656675055681552) (lf 130857722298476) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 8043564137036567134252) (lf 128107668906121) (lf 128107668906121)) (node (lf 1777825) (lf 1157555955514064908) (lf 1777825) (lf 1777825))) (node (node (lf 99516339626131) (lf 3309933) (lf 891790796242894862) (lf 99516339626131)) (node (lf 3288703017) (lf 7379454317788934766616) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 9371783754641110941742) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399170220) (lf 17248239642) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 102815008792731) (lf 734173611149213724) (lf 6125057705276382412822) (lf 102815008792731)) (node (lf 4228341787) (lf 8855274910680699322396) (lf 4228341787) (lf 4228341787)) (node (lf 14832804037) (lf 7822338323837052616762) (lf 14832804037) (lf 14832804037)) (node (lf 139654621610198) (lf 15972810785) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 110512261111943) (lf 3490065) (lf 91268592222216) (lf 110512261111943)) (node (lf 1315079681179164676) (lf 1144016570873266234) (lf 127554489745446) (lf 1315079681179164676)) (node (lf 1459212463588810756) (lf 9371729708147047514152) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853197) (lf 1157503178686709768) (lf 14832853197) (lf 14832853197))) (node (node (lf 7600842271574581174410) (lf 3547567) (lf 747674506776330252) (lf 7600842271574581174410)) (node (lf 33538124849165) (lf 6862963493724590800912) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410282221707) (lf 7379535393577343860780) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892519) (lf 1157532865903755278) (lf 1892519) (lf 1892519))) (node (node (lf 47832447049751) (lf 3408249) (lf 8560181040999756775438) (lf 47832447049751)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 9371900848231422787630) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191861423) (lf 11007172644) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8043618172539877081226) (lf 783715955963707422) (lf 8560181045397803286550) (lf 8043618172539877081226)) (node (lf 4094009373) (lf 9372062967922403770396) (lf 4094009373) (lf 4094009373)) (node (lf 1540282755513507862) (lf 9371927876426256826426) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 8523849787) (lf 909835987185123398) (lf 8523849787) (lf 8523849787)))) (node (node (node (lf 909811796654784651) (lf 3391773) (lf 129751499767816) (lf 909811796654784651)) (node (lf 127005338443943) (lf 1135020366734786638) (lf 13153894442) (lf 127005338443943)) (node (lf 118210990497927) (lf 7527172394363048755240) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523604055) (lf 1157533965012746248) (lf 8523604055) (lf 8523604055))) (node (node (lf 79724190736521) (lf 3244363) (lf 127552744914956) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 7379508356586416799760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465800) (lf 141297176625172) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 8559982885914686996500) (lf 7895918115861830975622)) (node (lf 11437260579666835849238) (lf 7600770212876601507868) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 7583965261) (lf 8043618184630142189620) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 882796790993436705) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386137229) (lf 918826693899681832) (lf 111061009776666) (lf 103914386137229)) (node (lf 4228341807) (lf 7527082316872943042590) (lf 4228341807) (lf 4228341807)) (node (lf 14430036119) (lf 7896161336625625464904) (lf 14430036119) (lf 14430036119)) (node (lf 8523735103) (lf 5682227753418909384712) (lf 8523735103) (lf 8523735103)))))) (node (node (node (node (node (lf 1138823) (lf 140203773386943) (lf 7305541231908302716936) (lf 1138823)) (node (lf 8117414157133615890572) (lf 1080956280485314600) (lf 8560181047596826542106) (lf 8117414157133615890572)) (node (lf 8523341879) (lf 7379535385880762466334) (lf 8523341879) (lf 8523341879)) (node (lf 5973401625) (lf 9298276015816687157320) (lf 5973401625) (lf 5973401625))) (node (node (lf 42333143932933) (lf 3408159) (lf 8707745983091911983112) (lf 42333143932933)) (node (lf 8486322024707362447522) (lf 1117010366271782998) (lf 15972810794) (lf 8486322024707362447522)) (node (lf 1035941177416278150) (lf 9298059825442386935848) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14967070935) (lf 1071945231127920648) (lf 14967070935) (lf 14967070935))) (node (node (lf 97316510998665) (lf 3440973) (lf 7453376395475658784780) (lf 97316510998665)) (node (lf 34637770743847) (lf 7379517363785671557136) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 8043708252224643252268) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 882794047583322132) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 774708755769425936) (lf 7305649324896429572116) (lf 1253401)) (node (lf 12819292327) (lf 8043537106642709839900) (lf 12819292327) (lf 12819292327)) (node (lf 14027448525) (lf 9371846808334429126708) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074417) (lf 909818394999078950) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 6051198663690790535176) (lf 4630814725)) (node (lf 86441664369572614550765582) (lf 837765199141748782) (lf 108862657576996) (lf 86441664369572614550765582)) (node (lf 499769) (lf 8043708244528061857822) (lf 499769) (lf 499769)) (node (lf 16711884953) (lf 9371927887421373104206) (lf 16711884953) (lf 16711884953))) (node (node (lf 918828892453707914) (lf 3506473) (lf 8707502790911056789516) (lf 918828892453707914)) (node (lf 97318121824393) (lf 6715299469142098378768) (lf 129755526299716) (lf 97318121824393)) (node (lf 128107132035271) (lf 9298140890235679752232) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827037) (lf 882794047046451212) (lf 1827037) (lf 1827037))) (node (node (lf 29139004497941) (lf 3440993) (lf 8707601871202370748430) (lf 29139004497941)) (node (lf 131404458745999) (lf 8043708236831480463376) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 7379517380278345973806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1157552657650221078) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969822190145161560200) (lf 783715955561054232) (lf 111060607123476) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 7527082315773431414812) (lf 12416639129) (lf 12416639129)) (node (lf 14363033746) (lf 7822338321638029361206) (lf 14363033746) (lf 14363033746)) (node (lf 138555109834932) (lf 129753177489450) (lf 138555109834932) (lf 138555109834932)))) (node (node (node (lf 40134926016521) (lf 3178765) (lf 84671522357256) (lf 40134926016521)) (node (lf 270353) (lf 1116992774085738550) (lf 8781713118765142343716) (lf 270353)) (node (lf 2105529) (lf 8043555127638289121320) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 9372063014101892137072) (lf 6241869909) (lf 6241869909))) (node (node (lf 113810124972175) (lf 3359031) (lf 7305604284502109274124) (lf 113810124972175)) (node (lf 1342104577880981547) (lf 8043492064049366286352) (lf 8707773038774536716358) (lf 1342104577880981547)) (node (lf 8560262142083443769480) (lf 6862999537914772619308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892515) (lf 1157509776159227918) (lf 1892515) (lf 1892515))) (node (node (lf 117110136316053) (lf 3309935) (lf 108861181181966) (lf 117110136316053)) (node (lf 7583703057) (lf 6715389545532692463640) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 9150485876150976970798) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1044923634571608090) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407060603019) (lf 819744752848519196) (lf 8560036930209727168534) (lf 120407060603019)) (node (lf 104466222637210) (lf 8043699236229295472668) (lf 104466222637210) (lf 104466222637210)) (node (lf 1745045) (lf 7822347331036307374138) (lf 1745045) (lf 1745045)) (node (lf 2039929) (lf 891820487016497220) (lf 2039929) (lf 2039929)))) (node (node (node (lf 756688309946753158) (lf 3375385) (lf 8707610875103090622472) (lf 756688309946753158)) (node (lf 98967322140834) (lf 1117002669690388552) (lf 8560172046994641551398) (lf 98967322140834)) (node (lf 14228717765) (lf 7896017203845363302440) (lf 14228717765) (lf 14228717765)) (node (lf 14832803997) (lf 725164211529007112) (lf 14832803997) (lf 14832803997))) (node (node (lf 26939175854093) (lf 3342661) (lf 8707610877302113878028) (lf 26939175854093)) (node (lf 97318390243469) (lf 9371720687753653223440) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982156300426) (lf 8043618180232095678508) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129453998121) (lf 1044923633766301710) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 100615582834835) (lf 3539321) (lf 8781695092272004923406) (lf 100615582834835)) (node (lf 12416622757) (lf 7600959361861928157208) (lf 12416622757) (lf 12416622757)) (node (lf 8191291231262545068174) (lf 9298239972726016966702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 1157533966891794468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537051025421) (lf 927831144039825438) (lf 7231871359099246788634) (lf 33537051025421)) (node (lf 12685107357) (lf 6862963501421172195358) (lf 12685107357) (lf 12685107357)) (node (lf 14564384967) (lf 9372080998813587701818) (lf 14564384967) (lf 14564384967)) (node (lf 1040443) (lf 1071965573770756166) (lf 1040443) (lf 1040443))))) (node (node (node (node (lf 1335435) (lf 1056893) (lf 6051171642093026263048) (lf 1335435)) (node (lf 52228882915351) (lf 783720904101576748) (lf 91270471270436) (lf 52228882915351)) (node (lf 12819325111) (lf 7896044219945569435678) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 8855365009061525962828) (lf 8120901705) (lf 8120901705))) (node (node (lf 95117487743115) (lf 3195173) (lf 8707754990291166740488) (lf 95117487743115)) (node (lf 1384489) (lf 1117012565295038554) (lf 1071964470836232234) (lf 1384489)) (node (lf 44535120453701) (lf 7896125290236420390952) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038159) (lf 725160913262510092) (lf 14967038159) (lf 14967038159))) (node (node (lf 7674566190327676371080) (lf 3457359) (lf 8781713105571002810380) (lf 7674566190327676371080)) (node (lf 61027123585067) (lf 7379535378184181071888) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871749) (lf 8043735273822407524396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1157552657516003348) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 900809545336029200) (lf 747678904822841364) (lf 84628054252200188107210772)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 14027432137) (lf 8043708256622689763380) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 1071947981584711718) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 7305577260705321746440) (lf 13355786375)) (node (lf 105014032031887) (lf 954858789453594670) (lf 130852890460196) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 8855419026968287068190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869851) (lf 9298276019115222040654) (lf 6241869851) (lf 6241869851))) (node (node (lf 43432789811215) (lf 3260715) (lf 6124985642184786214924) (lf 43432789811215)) (node (lf 97318121808009) (lf 5829873768000938803216) (lf 129755660517446) (lf 97318121808009)) (node (lf 128106595147913) (lf 9372080988917983051816) (lf 128106595147913) (lf 128106595147913)) (node (lf 1826977) (lf 1157533965281181708) (lf 1826977) (lf 1826977))) (node (node (lf 46732801187861) (lf 3539297) (lf 7305658328797149446158) (lf 46732801187861)) (node (lf 1071961176731410574) (lf 6862891440528599253016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695823) (lf 7379535394676855488558) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 738678859909857306) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738724379) (lf 918823944382414872) (lf 7305793440084505690132) (lf 50031738724379)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 48933972254741) (lf 9371909859828724056118) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800359) (lf 13154656324) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 9740205152083120300036) (lf 3244303) (lf 90169080578056) (lf 9740205152083120300036)) (node (lf 1319057) (lf 927843788759089210) (lf 909818389160345638) (lf 1319057)) (node (lf 9445588753034933305504) (lf 7379481348182792060968) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 88520082333708) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198697611) (lf 3350935) (lf 90169349013516) (lf 113811198697611)) (node (lf 1417261) (lf 7527028265980833103888) (lf 8781713156148537688168) (lf 1417261)) (node (lf 181424653697099) (lf 9371756731943835041836) (lf 181424653697099) (lf 181424653697099)) (node (lf 1908967) (lf 88520215838734) (lf 1908967) (lf 1908967))) (node (node (lf 954862087250813074) (lf 3441009) (lf 130851414065166) (lf 954862087250813074)) (node (lf 16174686383) (lf 7527055291976643887128) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 9298077843139431333934) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740299874350) (lf 747687700647411745) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 120409073901723) (lf 927831143905607708) (lf 111060741341206) (lf 120409073901723)) (node (lf 4094124085) (lf 8043735265026314502172) (lf 4094124085) (lf 4094124085)) (node (lf 14832804037) (lf 9371873833230728282170) (lf 14832804037) (lf 14832804037)) (node (lf 2040041) (lf 1044942876494856260) (lf 2040041) (lf 2040041)))) (node (node (node (lf 900812294652559497) (lf 3490073) (lf 891787497708011528) (lf 900812294652559497)) (node (lf 1324087980348211239) (lf 981896879892283468) (lf 8707755006783841157158) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 7822239234749645635624) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9298154428528259072156) (lf 141296371318792) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 44531361882121) (lf 3293511) (lf 891789696731267084) (lf 44531361882121)) (node (lf 130304812884133) (lf 7379481334988652527632) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 7600959372857044434988) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 1071945231530573838) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 118208171548823) (lf 3416479) (lf 7231799298206673846292) (lf 118208171548823)) (node (lf 12685058197) (lf 9371864807339775852568) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092016033906830) (lf 7379517383576880857140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 1157554857613033508) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85835946946058649289785356) (lf 1116982328389730334) (lf 10335109146) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 9371720695450234617886) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 8855355999663247949896) (lf 1827031) (lf 1827031)) (node (lf 8389501021) (lf 1157554860163170378) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 1409359877) (lf 2105597) (lf 7231763262812585050120) (lf 1409359877)) (node (lf 34636696838159) (lf 927836092177694764) (lf 8707610890496253411364) (lf 34636696838159)) (node (lf 12819292335) (lf 9297996769550045495326) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 9298140910026889052236) (lf 14564384969) (lf 14564384969))) (node (node (lf 112711552835723) (lf 3162407) (lf 8781559980984648679432) (lf 112711552835723)) (node (lf 57727112224777) (lf 1135039058432458864) (lf 1044946171204288554) (lf 57727112224777)) (node (lf 57729259986953) (lf 8043708250025619996712) (lf 57729259986953) (lf 57729259986953)) (node (lf 14966972575) (lf 725164211797442572) (lf 14966972575) (lf 14966972575))) (node (node (lf 10134659219) (lf 3539285) (lf 82472901722126) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 7527172381168909221904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 9371927868729675431980) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 1157509776696098838) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119307280507029) (lf 963859940119330832) (lf 7453232284685629177876) (lf 119307280507029)) (node (lf 3825639465) (lf 9371720694350722990108) (lf 3825639465) (lf 3825639465)) (node (lf 14027399313) (lf 9372026952319524274228) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 107762944606250) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 6124994647185017716744) (lf 11208417415)) (node (lf 8191075032088930599054) (lf 1116988376039227438) (lf 8707745998485074772004) (lf 8191075032088930599054)) (node (lf 1564833) (lf 9372026940224896368670) (lf 1564833) (lf 1564833)) (node (lf 14832853147) (lf 9372081013107238862932) (lf 14832853147) (lf 14832853147))) (node (node (lf 1216014783430656015) (lf 3391789) (lf 7453151215494289850380) (lf 1216014783430656015)) (node (lf 128104447385737) (lf 7600761199080276983824) (lf 130855440597066) (lf 128104447385737)) (node (lf 119310502109321) (lf 7527055302971760164908) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 1157552656979132428) (lf 1810593) (lf 1810593))) (node (node (lf 10182981059645284720644) (lf 3342697) (lf 8781397854696597929998) (lf 10182981059645284720644)) (node (lf 3288719405) (lf 6346436649659320827928) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330891) (lf 8855274920576303972398) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135039063399415980) (lf 141297579278362) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1270064576834273307) (lf 1080953530968047640) (lf 8560199058696801173524) (lf 1270064576834273307)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429617172) (lf 9372080996614564446262) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711999671) (lf 17248632906) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 110510650499207) (lf 3408145) (lf 8560027915313891016712) (lf 110510650499207)) (node (lf 29140078370853) (lf 1080966176089964602) (lf 107763280150566) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 8043564134837543878696) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 725156514947497992) (lf 6241755165) (lf 6241755165))) (node (node (lf 6420178585566483398790) (lf 3473729) (lf 8560027917512914272268) (lf 6420178585566483398790)) (node (lf 59926403964965) (lf 9371702673355143708688) (lf 59926403964965) (lf 59926403964965)) (node (lf 129206509478091) (lf 7822239236948668891180) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911047) (lf 9530515470) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 3539313) (lf 8707745986390446866446) (lf 30238650343447)) (node (lf 11879653521) (lf 7379517368183718068248) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 9150512897748741242926) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192058031) (lf 90162772344865) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539944263826) (lf 1134996726765027356) (lf 7305793441184017317910) (lf 8043618172539944263826)) (node (lf 4094074925) (lf 9298140883638609985564) (lf 4094074925) (lf 4094074925)) (node (lf 48934106488855) (lf 8855419042361449857082) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016089) (lf 1071964470836232225) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 10403045515) (lf 3293467) (lf 108860778528776) (lf 10403045515)) (node (lf 161631833538599) (lf 981897979403911246) (lf 8707908129171172032550) (lf 161631833538599)) (node (lf 118211393167559) (lf 8043618178033072422952) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604059) (lf 882780302412906504) (lf 8523604059) (lf 8523604059))) (node (node (lf 82209907429036952849072140) (lf 3490121) (lf 107761535320076) (lf 82209907429036952849072140)) (node (lf 1062952877965025444) (lf 8855220860888101011472) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 42336231399437) (lf 9371846803936382615596) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 747686058761961492) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615985488019) (lf 3359103) (lf 6051225691885624573972) (lf 100615985488019)) (node (lf 34638307581975) (lf 9372080980121890029592) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965263) (lf 9371765743541136310324) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 141298384584742) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85837127663781805736230924) (lf 819747502097350696) (lf 1071941381091835930) (lf 85837127663781805736230924)) (node (lf 9298010295745849426076) (lf 8043564129339985739806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1761431) (lf 9150512912042392404040) (lf 1761431) (lf 1761431)) (node (lf 16980484285) (lf 1157555961688080488) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 2483134469) (lf 3187075) (lf 8707502788712033533960) (lf 2483134469)) (node (lf 86440483642843358226989070) (lf 1135001675037114412) (lf 891802890870800420) (lf 86440483642843358226989070)) (node (lf 17114325167) (lf 8043681222930297585694) (lf 17114325167) (lf 17114325167)) (node (lf 16711885013) (lf 9372081008709192351820) (lf 16711885013) (lf 16711885013))) (node (node (lf 112711552966797) (lf 3326247) (lf 6051171644292049518604) (lf 112711552966797)) (node (lf 97318121824421) (lf 6198790635077291409424) (lf 1071986461069115434) (lf 97318121824421)) (node (lf 114912455614661) (lf 7896161319033439420456) (lf 114912455614661) (lf 114912455614661)) (node (lf 778321) (lf 1157515273583230988) (lf 778321) (lf 778321))) (node (node (lf 1237139) (lf 3539287) (lf 90169483231246) (lf 1237139)) (node (lf 131403519221903) (lf 9371846788543219826704) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 7527082325669036064814) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441399271468) (lf 10805755926) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6789122479188201341064) (lf 734172511369134104) (lf 882786895388819476) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 7600842270470639566876) (lf 8120639529) (lf 8120639529)) (node (lf 14430150803) (lf 7527172402059630149686) (lf 14430150803) (lf 14430150803)) (node (lf 16711852213) (lf 111061479538730) (lf 16711852213) (lf 16711852213)))) (node (node (node (lf 1122313) (lf 3178761) (lf 7305586267904576503816) (lf 1122313)) (node (lf 1318945) (lf 837769597188259894) (lf 8781541981979301953572) (lf 1318945)) (node (lf 1548449) (lf 7379472340983537303592) (lf 1548449) (lf 1548449)) (node (lf 122610245001371) (lf 9372026973210245202010) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 87420906365063) (lf 3457327) (lf 7305586270103599759372) (lf 87420906365063)) (node (lf 8560118005452542083208) (lf 6346391609265000529936) (lf 8781541999571487998020) (lf 8560118005452542083208)) (node (lf 8560262142083443769540) (lf 8855220876281263800364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 725160913396727822) (lf 2105553) (lf 2105553))) (node (node (lf 117108525670547) (lf 3342701) (lf 909805195020812302) (lf 117108525670547)) (node (lf 3288702993) (lf 7527028270378879615000) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330831) (lf 7527172397661583638574) (lf 61029271330831) (lf 61029271330831)) (node (lf 1957999) (lf 1157532866709061658) (lf 1957999) (lf 1957999))) (node (node (lf 120407194837147) (lf 756694358065217564) (lf 90170020102166) (lf 120407194837147)) (node (lf 3959775259) (lf 9150422815860589019164) (lf 3959775259) (lf 3959775259)) (node (lf 1810645) (lf 8043699252721969889338) (lf 1810645) (lf 1810645)) (node (lf 139654621610166) (lf 15973228654) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 92919001391241) (lf 3522833) (lf 7231871349203642138632) (lf 92919001391241)) (node (lf 1315079681447600132) (lf 918844286085726280) (lf 129753513033766) (lf 1315079681447600132)) (node (lf 1459212463857246212) (lf 6715425583125804515368) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353243) (lf 725160912994074632) (lf 16980353243) (lf 16980353243))) (node (node (lf 7600842271574581174406) (lf 3178821) (lf 91268860657676) (lf 7600842271574581174406)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206375243915) (lf 7527109346167288709164) (lf 129206375243915) (lf 129206375243915)) (node (lf 15503777959) (lf 891801246435426318) (lf 15503777959) (lf 15503777959))) (node (node (lf 1252030385236410391) (lf 3424633) (lf 8781541969884674048014) (lf 1252030385236410391)) (node (lf 33538661720085) (lf 7379535382582227583000) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 8855419035764380090414) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485263) (lf 882795691481792545) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1286173) (lf 819744752982736926) (lf 8707754997987748134934) (lf 1286173)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 1540282755446259734) (lf 9298239979323086733370) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1024091) (lf 1157536168196784198) (lf 1024091) (lf 1024091)))) (node (node (node (lf 1155085) (lf 3440925) (lf 130851011411976) (lf 1155085)) (node (lf 127004935774343) (lf 1144027565989544014) (lf 13288128554) (lf 127004935774343)) (node (lf 127007083520135) (lf 7600959370658021179432) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376054815) (lf 909815644542287880) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316511015053) (lf 3260747) (lf 129751768203276) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 7527082309176361648144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 8043699245025388494892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465768) (lf 9932382228) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7896026205551489900690) (lf 734170311808974864) (lf 6125057704176870785044) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 9150296715071022415900) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448785) (lf 7527172400960118521908) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 882796795087323174) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 121506572181645) (lf 927833893154439208) (lf 127553684439066) (lf 121506572181645)) (node (lf 4228341791) (lf 8043591150937750011934) (lf 4228341791) (lf 4228341791)) (node (lf 1777753) (lf 9371900862525073948744) (lf 1777753) (lf 1777753)) (node (lf 14093889002892771967038) (lf 6051162634893771505672) (lf 14093889002892771967038) (lf 14093889002892771967038)))))) (node (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 8559919828922833928200) (lf 1204359)) (node (lf 1302559) (lf 1116985077504344104) (lf 8560199061995336056858) (lf 1302559)) (node (lf 4228243487) (lf 7527109338470707314718) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289))) (node (node (lf 42334217805837) (lf 3473695) (lf 8781532959386884407304) (lf 42334217805837)) (node (lf 8486285992611741450374) (lf 1135024764781297750) (lf 891820483057057834) (lf 8486285992611741450374)) (node (lf 1035945575462789254) (lf 9371846801737359360040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 14967070927) (lf 1157555955245629448) (lf 14967070927) (lf 14967070927))) (node (node (lf 114908697043081) (lf 3457357) (lf 8707754992490189996044) (lf 114908697043081)) (node (lf 25841409253391) (lf 7527091316375616405520) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 8855364991469339918380) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1157532866306408468) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 783715955024183312) (lf 7453223277486374420500) (lf 13745439023113)) (node (lf 12819292311) (lf 9371702679952213475356) (lf 12819292311) (lf 12819292311)) (node (lf 14027448521) (lf 7822338320538517733428) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 1157536166049300518) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 6124985639985762959368) (lf 9597689991)) (node (lf 87421577519247) (lf 900815593925050414) (lf 111061680865316) (lf 87421577519247)) (node (lf 499761) (lf 9371873817837565493278) (lf 499761) (lf 499761)) (node (lf 9150562459341049888920) (lf 9150666037728258162766) (lf 9150562459341049888920) (lf 9150562459341049888920))) (node (node (lf 918828892453732493) (lf 3162411) (lf 8781289767206029213708) (lf 918828892453732493)) (node (lf 101716168335497) (lf 7379382255796850196496) (lf 130855037943876) (lf 101716168335497)) (node (lf 114912455614601) (lf 9371927866530652176424) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827033) (lf 882782501436162060) (lf 1827033) (lf 1827033))) (node (node (lf 46731190542357) (lf 3473761) (lf 8781388847497343172622) (lf 46731190542357)) (node (lf 855780697969049742) (lf 9371873810140984098832) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8117504253868195217548) (lf 7527091332868290822190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 1062938032812687382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 810737553325326360) (lf 127553281785876) (lf 1269787)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 14631469202) (lf 9371864823832450269238) (lf 14631469202) (lf 14631469202)) (node (lf 16644735156) (lf 141303082745898) (lf 16644735156) (lf 16644735156)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 7305604282303086018568) (lf 40134926082057)) (node (lf 1319071) (lf 1144014371850010678) (lf 11140415526) (lf 1319071)) (node (lf 1450145) (lf 9371720700947792756776) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 9372081028500401651824) (lf 6241869901) (lf 6241869901))) (node (node (lf 113811198713999) (lf 3424567) (lf 8559982881516640485388) (lf 113811198713999)) (node (lf 163830319906859) (lf 6420223621556246741008) (lf 8707908146763358076998) (lf 163830319906859)) (node (lf 8560262142083443753096) (lf 7527082324569524437036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925283) (lf 738678859104550926) (lf 1925283) (lf 1925283))) (node (node (lf 117110136348821) (lf 3342703) (lf 111060204470286) (lf 117110136348821)) (node (lf 11879702701) (lf 7379472332187444281368) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 9371846805035894243374) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253550) (lf 1157552657918656538) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 120409073885339) (lf 837759151358033948) (lf 10066673686) (lf 120409073885339)) (node (lf 12617998490) (lf 9371864809538799108124) (lf 12617998490) (lf 12617998490)) (node (lf 14564368581) (lf 8043708259921224646714) (lf 14564368581) (lf 14564368581)) (node (lf 1693423836756377656) (lf 1157533969039278148) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 900803498022609030) (lf 3408153) (lf 8781397851398063046664) (lf 900803498022609030)) (node (lf 98967590576290) (lf 1135017068199903304) (lf 8707745999584586399782) (lf 98967590576290)) (node (lf 14228750533) (lf 9371756729744811786280) (lf 14228750533) (lf 14228750533)) (node (lf 16980353229) (lf 738678858701897736) (lf 16980353229) (lf 16980353229))) (node (node (lf 44531361898509) (lf 3162439) (lf 8781397853597086302220) (lf 44531361898509)) (node (lf 130304007577765) (lf 6641611572038928285712) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053955576194228362) (lf 9297996777246626889772) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 66527500509225) (lf 1157552657113350158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118207768879251) (lf 3187075) (lf 8781713106670514438158) (lf 118207768879251)) (node (lf 12416622741) (lf 7822320290746845429784) (lf 12416622741) (lf 12416622741)) (node (lf 8781587041621250719886) (lf 9372026949020989390894) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017710) (lf 909817295487451172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129237069837) (lf 963859941058854942) (lf 7305658335394219212826) (lf 51129237069837)) (node (lf 16980091067) (lf 7379472335485979164702) (lf 16980091067) (lf 16980091067)) (node (lf 119311441649815) (lf 7600977402648716738632) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523571259) (lf 1157555959406379078) (lf 8523571259) (lf 8523571259))))) (node (node (node (node (lf 1335443) (lf 1056889) (lf 6124958618387998687240) (lf 1335443)) (node (lf 34636696870927) (lf 837764099630121004) (lf 7231871364596804927524) (lf 34636696870927)) (node (lf 12819325103) (lf 8043618172535514284062) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 9298086866831360507980) (lf 5973286937) (lf 5973286937))) (node (node (lf 112709673787531) (lf 3227941) (lf 8781541966586139164680) (lf 112709673787531)) (node (lf 22542605918217) (lf 1135026963804553306) (lf 909835981346619434) (lf 22542605918217)) (node (lf 48933166964805) (lf 8043699242826365239336) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587351) (lf 1157506477490077708) (lf 17114587351) (lf 17114587351))) (node (node (lf 7674638256168252850316) (lf 3539279) (lf 81373390077966) (lf 7674638256168252850316)) (node (lf 61026049810447) (lf 7527109330774125920272) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 9371900847131911159852) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1157554856539291668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252200188107210760) (lf 918823943845543952) (lf 91269397528596) (lf 84628054252200188107210760)) (node (lf 3825655849) (lf 7527046286976412385308) (lf 3825655849) (lf 3825655849)) (node (lf 16174948557) (lf 9371873829932193398836) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 1157555957258895398) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 8559955857719852957704) (lf 10134610055)) (node (lf 122606218076303) (lf 963865988708352046) (lf 7305793448880598712356) (lf 122606218076303)) (node (lf 1564861) (lf 9150566932148176764958) (lf 1564861) (lf 1564861)) (node (lf 6376087579) (lf 9372062995410194464846) (lf 6376087579) (lf 6376087579))) (node (node (lf 43433863553039) (lf 3309867) (lf 81373255860236) (lf 43433863553039)) (node (lf 128104984289445) (lf 6420169578360718196752) (lf 130855172161606) (lf 128104984289445)) (node (lf 128107132035269) (lf 6715398563727063498796) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 909815644810723340) (lf 1810649) (lf 1810649))) (node (node (lf 46732801122309) (lf 3178857) (lf 7453232281387094294542) (lf 46732801122309)) (node (lf 8781505959783715618958) (lf 8043483061248158040088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 7600896323561772761134) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057627309) (lf 747686059164614682) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50031738740763) (lf 954852741401444376) (lf 7453367392674450538516) (lf 50031738740763)) (node (lf 12416524441) (lf 7379535384781250838556) (lf 12416524441) (lf 12416524441)) (node (lf 1531274456747122756) (lf 9371927874227233570870) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 17114800343) (lf 13288874054) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 7231862342004387381256) (lf 9740205152083657170948)) (node (lf 1351843) (lf 954865386523361338) (lf 1044926379994726438) (lf 1351843)) (node (lf 1613893) (lf 7527055300772736909352) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 108862456733766) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938911367) (lf 3375425) (lf 7231862344203410636812) (lf 96217938911367)) (node (lf 26941055131661) (lf 7600815242275805528080) (lf 26941055131661) (lf 26941055131661)) (node (lf 181425459003467) (lf 6863008545114027376684) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638257863) (lf 141296773971982) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087519248530) (lf 3457393) (lf 7305793436785970806798) (lf 954862087519248530)) (node (lf 11879686313) (lf 7600842268271616311320) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9371864819434403758126) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735787) (lf 747687708901818404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120409073868939) (lf 954852741669879836) (lf 127553416003606) (lf 120409073868939)) (node (lf 4094124077) (lf 8043744272225569259548) (lf 4094124077) (lf 4094124077)) (node (lf 121510330671253) (lf 8043735281518988918842) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040025) (lf 1044942874347372612) (lf 2040025) (lf 2040025)))) (node (node (node (lf 9597722763) (lf 3522841) (lf 909801896485928968) (lf 9597722763)) (node (lf 1324087980348211239) (lf 1080976071694614604) (lf 8781541983078813581350) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 9371765736944066543656) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826911) (lf 10805641224) (lf 1826911) (lf 1826911))) (node (node (lf 44533509398537) (lf 3342663) (lf 909804095509184524) (lf 44533509398537)) (node (lf 130303739076749) (lf 7527055287578597376016) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 7822320301741961707564) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 1157555955648282638) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 100615582834823) (lf 3473789) (lf 7305586274501646270484) (lf 100615582834823)) (node (lf 12148056213) (lf 9371873814539030609944) (lf 12148056213) (lf 12148056213)) (node (lf 1712209) (lf 7527091336166825705524) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 1071946882073083940) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85837127537679366701088780) (lf 774711505823563816) (lf 891797393312661530) (lf 85837127537679366701088780)) (node (lf 12684992669) (lf 6862972508620426952734) (lf 12684992669) (lf 12684992669)) (node (lf 14967038103) (lf 9298077857433082495048) (lf 14967038103) (lf 14967038103)) (node (lf 8389500989) (lf 1071967772794011722) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 2483101701) (lf 2105593) (lf 7305550239107557474312) (lf 2483101701)) (node (lf 52228882882575) (lf 963864889196724268) (lf 8781397866791225835556) (lf 52228882882575)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 9371927886321861476428) (lf 16711885015) (lf 16711885015))) (node (node (lf 95118293082253) (lf 3211559) (lf 8707908112678497615880) (lf 95118293082253)) (node (lf 89462576903014139050622984) (lf 1144046257687216240) (lf 1062960569982205994) (lf 89462576903014139050622984)) (node (lf 57730333745221) (lf 8855364989270316662824) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114587295) (lf 1157509776025010188) (lf 17114587295) (lf 17114587295))) (node (node (lf 10403094675) (lf 3359063) (lf 84671925010446) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 7600959357463881646096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 9372026947921477763116) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441600868428) (lf 1157516373765963798) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 101715094462601) (lf 981874338628845584) (lf 8560036929110215540756) (lf 101715094462601)) (node (lf 3825639449) (lf 6715398554930970476572) (lf 3825639449) (lf 3825639449)) (node (lf 16174948497) (lf 9372080995515052818484) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 141300398063658) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 675614713715015688) (lf 13355901063)) (node (lf 8191210140627843104918) (lf 1135002774548742190) (lf 8781532974780047196196) (lf 8191210140627843104918)) (node (lf 2105535) (lf 9372080983420424912926) (lf 2105535) (lf 2105535)) (node (lf 121510733373595) (lf 9372026971011221946454) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1216014783430770703) (lf 3457325) (lf 8707529812508821061644) (lf 1216014783430770703)) (node (lf 6789194545579406164104) (lf 8043483056850111528976) (lf 129757942218856) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 7600842279266732589100) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777873) (lf 1062926485121409036) (lf 1777873) (lf 1777873))) (node (node (lf 99516071190675) (lf 3178861) (lf 9529802766) (lf 99516071190675)) (node (lf 3288719377) (lf 6641584554839210524696) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 9150422825756193669166) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218401956012) (lf 10805788698) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1270064576834289691) (lf 1116982327987077144) (lf 8781559987581718446100) (lf 1270064576834289691)) (node (lf 4094124075) (lf 7896044218846057807900) (lf 4094124075) (lf 4094124075)) (node (lf 14564368581) (lf 7527172404258653405242) (lf 14564368581) (lf 14564368581)) (node (lf 16711868599) (lf 17248878696) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 92919001325703) (lf 3440913) (lf 8781388844198808289288) (lf 92919001325703)) (node (lf 10773132750418941878276) (lf 1116994973108994106) (lf 108862791794726) (lf 10773132750418941878276)) (node (lf 11953868503918762827780) (lf 8855220874082240544808) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8389369885) (lf 1157502079175065608) (lf 8389369885) (lf 8389369885))) (node (node (lf 7600770206283894702214) (lf 3506497) (lf 8707601870102859120652) (lf 7600770206283894702214)) (node (lf 33538124898317) (lf 6420241635954756255760) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813212455051) (lf 7896026213243641315372) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911015) (lf 882794047180668942) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 3252619) (lf 8781532962685419290638) (lf 47830836387863)) (node (lf 16174686377) (lf 7527091320773662916632) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 9298086850338686091310) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735759) (lf 90170758348836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043618172539944263818) (lf 756694358199435294) (lf 8560172038198548529174) (lf 8043618172539944263818)) (node (lf 4094074909) (lf 9371927859933582409756) (lf 4094074909) (lf 4094074909)) (node (lf 52232641372183) (lf 9150566947541339553850) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040509) (lf 1071964472111644740) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13624270987) (lf 3326235) (lf 111059801817096) (lf 13624270987)) (node (lf 100617059377319) (lf 1080977171206242382) (lf 8781695105466144456742) (lf 100617059377319)) (node (lf 113812943986823) (lf 9297996775047603634216) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087583) (lf 1157532865501102088) (lf 6376087583) (lf 6376087583))) (node (node (lf 82209907429036952849072136) (lf 3162443) (lf 108861046964236) (lf 82209907429036952849072136)) (node (lf 1062946280693858444) (lf 9371729694952907980816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710733) (lf 7600977387255553949740) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 1157516373631746068) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782210711) (lf 3383707) (lf 6125012668180596998164) (lf 118209782210711)) (node (lf 1396149973103861798) (lf 6346391615862070296604) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 5436465169) (lf 7527109350565335220276) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184944) (lf 11141390374) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86322065875085) (lf 837761900606865448) (lf 107762474844186) (lf 86322065875085)) (node (lf 1564735) (lf 8855220868584682405918) (lf 1564735) (lf 1564735)) (node (lf 14967038151) (lf 9298086864632337252424) (lf 14967038151) (lf 14967038151)) (node (lf 1153060608667254972) (lf 1157555961956515948) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 4630618117) (lf 3195139) (lf 8781289765007005958152) (lf 4630618117)) (node (lf 86441664234464075638292494) (lf 1144008874291871788) (lf 1044925280483098660) (lf 86441664234464075638292494)) (node (lf 17114325151) (lf 7600977379558972555294) (lf 17114325151) (lf 17114325151)) (node (lf 14564368537) (lf 8043735292514105196622) (lf 14564368537) (lf 14564368537))) (node (node (lf 774704907479523466) (lf 3408169) (lf 6124958620587021942796) (lf 774704907479523466)) (node (lf 101716168335525) (lf 6346364587667236257808) (lf 108864805060676) (lf 101716168335525)) (node (lf 119310502125765) (lf 8043735271623384268840) (lf 119310502125765) (lf 119310502125765)) (node (lf 761945) (lf 1157516373094875148) (lf 761945) (lf 761945))) (node (node (lf 1269907) (lf 3318163) (lf 7305649321597894688782) (lf 1269907)) (node (lf 105015105872015) (lf 7600977371862391160848) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 7822230230848925761582) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 1157532866440626198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969714099905612644488) (lf 734173610880778264) (lf 909808493555695636) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 8855220867485170778140) (lf 8120639513) (lf 8120639513)) (node (lf 14698586259) (lf 7600959378354602573878) (lf 14698586259) (lf 14698586259)) (node (lf 16980287669) (lf 141300800765994) (lf 16980287669) (lf 16980287669)))) (node (node (node (lf 13745036271621) (lf 3211529) (lf 8559964864919107715080) (lf 13745036271621)) (node (lf 270367) (lf 900819991971561526) (lf 8707773020082839044132) (lf 270367)) (node (lf 2105533) (lf 7527046293573482151976) (lf 2105533) (lf 2105533)) (node (lf 14698504347) (lf 9298276025712291807322) (lf 14698504347) (lf 14698504347))) (node (node (lf 96216999387271) (lf 3522863) (lf 6051225687487578062860) (lf 96216999387271)) (node (lf 8560118009301034123400) (lf 6862900443329807499280) (lf 8560199085085080240196) (lf 8560118009301034123400)) (node (lf 7969930299079227113608) (lf 9297942734051098345516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 1157506477624295438) (lf 1712289) (lf 1712289))) (node (node (lf 117110136283283) (lf 3211631) (lf 1044913185855193102) (lf 117110136283283)) (node (lf 7583703085) (lf 7822176175558769311768) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 7600959373956556062766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 891801247240732698) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102814874558611) (lf 774708756574732316) (lf 8560027923010472411158) (lf 102814874558611)) (node (lf 104466222637210) (lf 9297996768450533867548) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832803989) (lf 8855355991966666555450) (lf 14832803989) (lf 14832803989)) (node (lf 139654621479094) (lf 15972966510) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 110511187435657) (lf 3178773) (lf 7305658325498614562824) (lf 110511187435657)) (node (lf 99517413531813) (lf 927851485340483656) (lf 130853024677926) (lf 99517413531813)) (node (lf 117111747322053) (lf 7379508369780556333096) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 1157506477221642248) (lf 14832853149) (lf 14832853149))) (node (node (lf 7600842271574514024582) (lf 3195205) (lf 7231871351402665394188) (lf 7600842271574514024582)) (node (lf 90673421238059478307651620) (lf 7527046280379342618640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129207314800843) (lf 7600896322462261133356) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 1157533965415399438) (lf 1908841) (lf 1908841))) (node (node (lf 1252047979033067543) (lf 3449251) (lf 8560199055398266290190) (lf 1252047979033067543)) (node (lf 1387141674337476644) (lf 8043618169236979400728) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 131405532684431) (lf 9298140893534214635566) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407411798191) (lf 882795697723179044) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 15944730714125) (lf 837759151492251678) (lf 90170288537626) (lf 15944730714125)) (node (lf 8389107741) (lf 6862945487022662680606) (lf 8389107741) (lf 8389107741)) (node (lf 14564384967) (lf 9372026955618059157562) (lf 14564384967) (lf 14564384967)) (node (lf 1024059) (lf 1044943976006484038) (lf 1024059) (lf 1024059)))) (node (node (node (lf 24740957921293) (lf 3473693) (lf 7305793433487435923464) (lf 24740957921293)) (node (lf 100617059360903) (lf 1080980469741125716) (lf 13556596778) (lf 100617059360903)) (node (lf 118211393151111) (lf 7822320299542938452008) (lf 118211393151111) (lf 118211393151111)) (node (lf 8523604047) (lf 1044923633363648520) (lf 8523604047) (lf 8523604047))) (node (node (lf 114908697059469) (lf 3293515) (lf 130851279847436) (lf 114908697059469)) (node (lf 1433647) (lf 7822230214356251344912) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 8855355984270085161004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110232232) (lf 10805739540) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7896026202252887867526) (lf 734172510832263184) (lf 738671705568083988) (lf 7896026202252887867526)) (node (lf 12416639143) (lf 9297870667660967264284) (lf 12416639143) (lf 12416639143)) (node (lf 7583965257) (lf 7600959377255090946100) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 1157532867514368038) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117288054694580748428) (lf 954855490918711336) (lf 129752707727386) (lf 8117288054694580748428)) (node (lf 8523341883) (lf 6863008537417445982238) (lf 8523341883) (lf 8523341883)) (node (lf 5973401685) (lf 9371909869724328706120) (lf 5973401685) (lf 5973401685)) (node (lf 17114718431) (lf 6124949611188743929864) (lf 17114718431) (lf 17114718431)))))) (node (node (node (node (node (lf 1335431) (lf 2105473) (lf 8707493781512778776584) (lf 1335431)) (node (lf 17044242358287) (lf 1134999476013858856) (lf 8781559990880253329434) (lf 17044242358287)) (node (lf 8523341871) (lf 7600896314765679738910) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 9372081006510169096264) (lf 8120901717) (lf 8120901717))) (node (node (lf 9887797121270329483268) (lf 3522847) (lf 7453376393276635529224) (lf 9887797121270329483268)) (node (lf 8486322021408760414342) (lf 1144031964036055126) (lf 909834881834975274) (lf 8486322021408760414342)) (node (lf 1035945575865442438) (lf 7600977385056530694184) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17114587355) (lf 725157614727577612) (lf 17114587355) (lf 17114587355))) (node (node (lf 114910844559497) (lf 3490125) (lf 8707773006888699510796) (lf 114910844559497)) (node (lf 61026049810471) (lf 7822239221555506102288) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 9371873825534146887724) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 891801246838079508) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 819744752043212816) (lf 8560027921910960783380) (lf 31337759301653)) (node (lf 12282290327) (lf 6420241642551826022428) (lf 12282290327) (lf 12282290327)) (node (lf 16174948559) (lf 8043699249423435006004) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856721) (lf 1157552658723962918) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 81372987424776) (lf 10134560903)) (node (lf 105014032031895) (lf 918829992434565166) (lf 127554355527716) (lf 105014032031895)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139))) (node (node (lf 1171471) (lf 3195179) (lf 5682263784414951669772) (lf 1171471)) (node (lf 128105521160359) (lf 7526956208386795044880) (lf 111063962566726) (lf 128105521160359)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 1157532865769537548) (lf 1827025) (lf 1827025))) (node (node (lf 46732801155093) (lf 3490145) (lf 91268994875406) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 9372026932528314974224) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8707854109071898132620) (lf 7822239238048180518958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1157554856673509398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 32437673631771) (lf 819744752580083736) (lf 129752305074196) (lf 32437673631771)) (node (lf 12416622761) (lf 6863008536317934354460) (lf 12416622761) (lf 12416622761)) (node (lf 14631485586) (lf 9371873831031705026614) (lf 14631485586) (lf 14631485586)) (node (lf 16913170612) (lf 130852689133610) (lf 16913170612) (lf 16913170612)))) (node (node (node (lf 9740061028098951421956) (lf 3293453) (lf 6125057697579801018376) (lf 9740061028098951421956)) (node (lf 1319069) (lf 900822190994817082) (lf 882796790993469478) (lf 1319069)) (node (lf 2105521) (lf 6715398561528040243240) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 9372081032898448162936) (lf 8389369947) (lf 8389369947))) (node (node (lf 96217938911371) (lf 3506487) (lf 8707556834106585333772) (lf 96217938911371)) (node (lf 163831125213227) (lf 6641584550441164013584) (lf 8781695123058330501190) (lf 163831125213227)) (node (lf 1663051) (lf 7822230229749414133804) (lf 1663051) (lf 1663051)) (node (lf 15705358498) (lf 747686058359308302) (lf 15705358498) (lf 15705358498))) (node (node (lf 810733705035423890) (lf 3375473) (lf 127552879132686) (lf 810733705035423890)) (node (lf 11879702697) (lf 6715398552731947221016) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 7822338317239982850094) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 1157554856941944858) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120407194820755) (lf 900809546141335580) (lf 107762206408726) (lf 120407194820755)) (node (lf 12752216218) (lf 8043708243428550230044) (lf 12752216218) (lf 12752216218)) (node (lf 119311307415701) (lf 8855364999165921312826) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070709319761976) (lf 909834887673495620) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 900812294115631238) (lf 3424537) (lf 9127149576) (lf 900812294115631238)) (node (lf 1368103) (lf 1144024267454660680) (lf 8781532975879558823974) (lf 1368103)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 1157516372826439688) (lf 14832738461) (lf 14832738461))) (node (node (lf 26939175854089) (lf 3211591) (lf 9395585036) (lf 26939175854089)) (node (lf 130304007577741) (lf 6715398548333900709904) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173263995018) (lf 9371783753541599313964) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1621361844068098120) (lf 1062938032275816462) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 87421443301511) (lf 3219847) (lf 6051207677487115059220) (lf 87421443301511)) (node (lf 103915996881045) (lf 7896107267041817853976) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125297806) (lf 9372062977818008420398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 1157552658589745188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537050976269) (lf 981874339568369694) (lf 8560036932408750424090) (lf 33537050976269)) (node (lf 12685058221) (lf 7822194193255813709854) (lf 12685058221) (lf 12685058221)) (node (lf 14564384919) (lf 7822338331533634011208) (lf 14564384919) (lf 14564384919)) (node (lf 745531) (lf 1044946175029739594) (lf 745531) (lf 745531))))) (node (node (node (node (lf 89070240874630) (lf 1056881) (lf 639585916695986184) (lf 89070240874630)) (node (lf 52228882915343) (lf 900814494413422636) (lf 7305658340891777351716) (lf 52228882915343)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 8043735291414593568844) (lf 8120901657) (lf 8120901657))) (node (node (lf 95118293049483) (lf 3309861) (lf 8560199052099731406856) (lf 95118293049483)) (node (lf 57727112241189) (lf 1144034163059310682) (lf 1044943972181000234) (lf 57727112241189)) (node (lf 57729259987013) (lf 9371864816135868874792) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 725162012774154252) (lf 14967038111) (lf 14967038111))) (node (node (lf 7674638256168252850312) (lf 3391829) (lf 7231790287708884205582) (lf 7674638256168252850312)) (node (lf 61026049777679) (lf 7600896307069098344464) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 9371909854331165917228) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 1071945231933227028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107194376) (lf 927831143100301328) (lf 7231871355800711905300) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 8043555121041219354652) (lf 3825655833) (lf 3825655833)) (node (lf 14027432081) (lf 9371900851529957670964) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 1318954) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 8781316786604770230280) (lf 11208351879)) (node (lf 122608365592731) (lf 981880387217866798) (lf 7453367401470543560740) (lf 122608365592731)) (node (lf 1564857) (lf 9298140884738121613342) (lf 1564857) (lf 1564857)) (node (lf 6107521051) (lf 9372081009808703979598) (lf 6107521051) (lf 6107521051))) (node (node (lf 43433863667727) (lf 3326251) (lf 7231790286609372577804) (lf 43433863667727)) (node (lf 101716168319113) (lf 6862891436130552741904) (lf 127556905664586) (lf 101716168319113)) (node (lf 114912455598217) (lf 6862972516317008347180) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 1157536164304470028) (lf 1810641) (lf 1810641))) (node (node (lf 10182836931263069331460) (lf 3211625) (lf 8560036925811680657422) (lf 10182836931263069331460)) (node (lf 1071961176664227982) (lf 6862900447727854010392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197556295) (lf 7896044228741662457902) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 1157516374034399258) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270046982769180699) (lf 963859940656201752) (lf 8707745989688981749780) (lf 1270046982769180699)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 12544200349672429617172) (lf 9372026953419035902006) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114800311) (lf 17248600134) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 84122371432583) (lf 3326223) (lf 7305649318299359805448) (lf 84122371432583)) (node (lf 1368227) (lf 963872585778118714) (lf 1062940778772643878) (lf 1368227)) (node (lf 46734412161093) (lf 7600842277067709333544) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 141302814277665) (lf 6241820701) (lf 6241820701))) (node (node (lf 113810124955783) (lf 3408193) (lf 7305649320498383061004) (lf 113810124955783)) (node (lf 33538124898341) (lf 7822176171160722800656) (lf 33538124898341) (lf 33538124898341)) (node (lf 181425459019851) (lf 7379517379178834346028) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638257831) (lf 9529729038) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087519273109) (lf 3482023) (lf 7453367389375915655182) (lf 954862087519273109)) (node (lf 11879686289) (lf 6715425574329711493144) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 8043708253324154880046) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090831) (lf 747687706754334756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6862900449933387776138) (lf 963859940924637212) (lf 129752439291926) (lf 6862900449933387776138)) (node (lf 4094124061) (lf 8855419025868775440412) (lf 4094124061) (lf 4094124061)) (node (lf 14295802005) (lf 8043744288718243676218) (lf 14295802005) (lf 14295802005)) (node (lf 2039993) (lf 1157552660737228868) (lf 2039993) (lf 2039993)))) (node (node (node (lf 10403029131) (lf 3244315) (lf 1044909887320309768) (lf 10403029131)) (node (lf 161631296618535) (lf 1135019267223158860) (lf 8707773021182350671910) (lf 161631296618535)) (node (lf 179226167279687) (lf 7527109343968265453608) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376087639) (lf 9127862280) (lf 6376087639) (lf 6376087639))) (node (node (lf 82208726765350394861289480) (lf 3424585) (lf 1062926485121482764) (lf 82208726765350394861289480)) (node (lf 130304812884109) (lf 7600842263873569800208) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688581) (lf 7896107278036934131756) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608430249) (lf 725162013311025172) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118207768879239) (lf 3506557) (lf 7453160227091591118868) (lf 118207768879239)) (node (lf 846777897163456660) (lf 9372026936926361485336) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436465229) (lf 7822239241346715402292) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1157555957124677668) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 783718705078321192) (lf 1044919782924959770) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 7379481342685233922078) (lf 16980091053) (lf 16980091053)) (node (lf 1761479) (lf 9371864833728054919240) (lf 1761479) (lf 1761479)) (node (lf 14020102025498287898684) (lf 1157555959674814538) (lf 14020102025498287898684) (lf 14020102025498287898684))))) (node (node (node (node (lf 4630585349) (lf 2105585) (lf 7453124191697502322696) (lf 4630585349)) (node (lf 52231030431767) (lf 981879287706239020) (lf 11006197796) (lf 52231030431767)) (node (lf 17114325175) (lf 7527172388865490616350) (lf 17114325175) (lf 17114325175)) (node (lf 14564384921) (lf 9372026965513663807564) (lf 14564384921) (lf 14564384921))) (node (node (lf 112710479126669) (lf 3227943) (lf 8781695088973470040072) (lf 112710479126669)) (node (lf 89464347826477860678582280) (lf 1144052854756982908) (lf 1062977062656868394) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 9150512894450206359592) (lf 57729259970569) (lf 57729259970569)) (node (lf 778333) (lf 738667307118895116) (lf 778333) (lf 778333))) (node (node (lf 1220755) (lf 3408215) (lf 6125057700878335901710) (lf 1220755)) (node (lf 97318524477583) (lf 7822320286348798918672) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9372080991117006307372) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441600868396) (lf 88520752709654) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 119307280507017) (lf 1080953530431176720) (lf 8707610881700160389140) (lf 119307280507017)) (node (lf 8120639541) (lf 6862972507520915324956) (lf 8120639541) (lf 8120639541)) (node (lf 8855378520966094717072) (lf 8043618185729653817398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980582613) (lf 108862456250410) (lf 16980582613) (lf 16980582613)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 82472499068936) (lf 13356032135)) (node (lf 8191210140627843104910) (lf 1144009973803499566) (lf 8560181053094384680996) (lf 8191210140627843104910)) (node (lf 1548473) (lf 6715389554328785485864) (lf 1548473) (lf 1548473)) (node (lf 14967070923) (lf 9372081014206750490710) (lf 14967070923) (lf 14967070923))) (node (node (lf 96216999387275) (lf 3506477) (lf 5682272791614206427148) (lf 96216999387275)) (node (lf 8560118009301034123428) (lf 9371648630159615164432) (lf 130857453863016) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 7822203208151649861676) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105561) (lf 1157554856002420748) (lf 2105561) (lf 2105561))) (node (node (lf 117108257235091) (lf 3244397) (lf 882783596853936142) (lf 117108257235091)) (node (lf 7583703087) (lf 6715371531134182948888) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330887) (lf 9297996778346138517550) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135037413930401964) (lf 10335821850) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421711769747) (lf 1144003925751349272) (lf 84672461881366) (lf 87421711769747)) (node (lf 4094124059) (lf 8043618171436002656284) (lf 4094124059) (lf 4094124059)) (node (lf 1777877) (lf 8043681238323460374586) (lf 1777877) (lf 1777877)) (node (lf 17114521783) (lf 17248911468) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 110511187370119) (lf 3457297) (lf 747672307753074696) (lf 110511187370119)) (node (lf 1315075283132653572) (lf 1135009371618508858) (lf 111061815083046) (lf 1315075283132653572)) (node (lf 1459208065542299652) (lf 9150368779262130241576) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853205) (lf 725157614459142152) (lf 14832853205) (lf 14832853205))) (node (node (lf 7600842263877932630150) (lf 3522881) (lf 8781388846397831544844) (lf 7600842263877932630150)) (node (lf 59926403964941) (lf 6715389541134645952528) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314784459) (lf 9371765739143089799212) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892551) (lf 882783600947789838) (lf 1892551) (lf 1892551))) (node (node (lf 47832447000599) (lf 3375481) (lf 7453376396575170412558) (lf 47832447000599)) (node (lf 16174686353) (lf 7896026202248525037592) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 9371873826633658515502) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 141298250367012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618171440365453450) (lf 774708756708950046) (lf 7453376400973216923670) (lf 8043618171440365453450)) (node (lf 8389107765) (lf 9372026939125384740892) (lf 8389107765) (lf 8389107765)) (node (lf 1540282755513507910) (lf 9298140900131284402234) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 8523849819) (lf 1157555959272161348) (lf 8523849819) (lf 8523849819)))) (node (node (node (lf 13624369291) (lf 3375389) (lf 127552476479496) (lf 13624369291)) (node (lf 96218610196615) (lf 1117005968225271886) (lf 8781713119864653971494) (lf 96218610196615)) (node (lf 127008023060679) (lf 9371783751342576058408) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054863) (lf 891801246032773128) (lf 6376054863) (lf 6376054863))) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 111060070252556) (lf 82209907429036952849055752)) (node (lf 1062952877965025420) (lf 6715425569931664982032) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 88520618491924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 84672327663636) (lf 6715326495144419672198)) (node (lf 1396149973103861782) (lf 6862900449926877265948) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5436448841) (lf 7600896326860307644468) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 17248337958) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 103914386186389) (lf 900812295390167080) (lf 108861986488346) (lf 103914386186389)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 122609976533143) (lf 9371873840927309676616) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 5460866824533992112136) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 5534689829625983565832) (lf 2483200005)) (node (lf 86441664369572614550798358) (lf 810743601377476654) (lf 1071946878649974820) (lf 86441664369572614550798358)) (node (lf 516153) (lf 8043699237328807100446) (lf 516153) (lf 516153)) (node (lf 16711885001) (lf 8855419053356566134862) (lf 16711885001) (lf 16711885001))) (node (node (lf 918820095555379338) (lf 3424553) (lf 639588115719241740) (lf 918820095555379338)) (node (lf 92919941079177) (lf 6420151563962208682000) (lf 111063828348996) (lf 92919941079177)) (node (lf 128106595147973) (lf 9371900844932887904296) (lf 128106595147973) (lf 128106595147973)) (node (lf 729169) (lf 141296639754252) (lf 729169) (lf 729169))) (node (node (lf 1220629) (lf 3375457) (lf 7453223274187839537166) (lf 1220629)) (node (lf 131404458746023) (lf 8043699229632225706000) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 8043591159733843034158) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 1157533965952270358) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822190145161576596) (lf 756694357796782104) (lf 107762072190996) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 9371729701549977747484) (lf 12416639157) (lf 12416639157)) (node (lf 14698602643) (lf 7822320307239519846454) (lf 14698602643) (lf 14698602643)) (node (lf 16913465556) (lf 127554154201130) (lf 16913465556) (lf 16913465556)))) (node (node (node (lf 22541666230281) (lf 3293449) (lf 6051225685288554807304) (lf 22541666230281)) (node (lf 270365) (lf 963870386754863158) (lf 8707908128071660404772) (lf 270365)) (node (lf 1515697) (lf 7822194198753371848744) (lf 1515697) (lf 1515697)) (node (lf 999920078253801626) (lf 9372063002007264231514) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 113809185431687) (lf 3391797) (lf 693631311247785996) (lf 113809185431687)) (node (lf 8560118009301034107016) (lf 7379409277394614468624) (lf 8781695121958818873412) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 9371729710346070769708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445732885817342951584) (lf 1157507577135939598) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 99516339658901) (lf 3244399) (lf 1062927584633110542) (lf 99516339658901)) (node (lf 3288670225) (lf 7895963151853741735960) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 7822320302841473335342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 1157533966220705818) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407060603027) (lf 783715955829489692) (lf 91269531746326) (lf 120407060603027)) (node (lf 12752224443) (lf 9371783744745506291740) (lf 12752224443) (lf 12752224443)) (node (lf 1745093) (lf 9298077849736501100602) (lf 1745093) (lf 1745093)) (node (lf 136354878636214) (lf 17248927854) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 110512261177481) (lf 3277077) (lf 7453232278088559411208) (lf 110512261177481)) (node (lf 810742502202319010) (lf 954873083104755784) (lf 7305793449980110340134) (lf 810742502202319010)) (node (lf 116561924391109) (lf 7527082322370501181480) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832804045) (lf 725162012505718792) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187857) (lf 3227973) (lf 7453232280287582666764) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 7600833256674315042832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120410416439435) (lf 7822257251347178405932) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 909815644944941070) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1252047979033116695) (lf 3473785) (lf 8707773007988211138574) (lf 1252047979033116695)) (node (lf 1387141674337476628) (lf 9371783742546483036184) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 131406606491791) (lf 9371927869829187059758) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407143362735) (lf 882795695575695396) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 33537051025429) (lf 900809546275553310) (lf 8707601877799440515098) (lf 33537051025429)) (node (lf 12685107381) (lf 8043537107742221467678) (lf 12685107381) (lf 12685107381)) (node (lf 1777879) (lf 9298276008120105762874) (lf 1777879) (lf 1777879)) (node (lf 8389353531) (lf 1157552660871446598) (lf 8389353531) (lf 8389353531)))) (node (node (node (lf 42333143965709) (lf 3490077) (lf 7453367386077380771848) (lf 42333143965709)) (node (lf 127005875364007) (lf 1117009266760155220) (lf 15570108458) (lf 127005875364007)) (node (lf 1035945575865450695) (lf 7896107275837910876200) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6375989279) (lf 1157552656710696968) (lf 6375989279) (lf 6375989279))) (node (node (lf 114908697059465) (lf 3342667) (lf 7305793435686459179020) (lf 114908697059465)) (node (lf 26941189349415) (lf 8043591143241168617488) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 9371864818334892130348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 9933168660) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7896026205551489900678) (lf 734173610343907344) (lf 90169885884436) (lf 7896026205551489900678)) (node (lf 12416639127) (lf 9371657643955939688476) (lf 12416639127) (lf 12416639127)) (node (lf 5436416017) (lf 7822320306140008218676) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 891803996489564198) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8117414157133615939732) (lf 963862690173468712) (lf 130852219371546) (lf 8117414157133615939732)) (node (lf 4228309039) (lf 8043600158137004769310) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 17114718399) (lf 76974940848136) (lf 17114718399) (lf 17114718399)))))))
set_option maxRecDepth 524288 in
private def p41135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x513c4088da908a6170c7854453902236a440a84eb1026205c380848908ba114c782c3590f41114e22993251e09114e229802311c64d1c12d4891902e204ca26873109d61ccc165944f1022291440a828b0f3e1e8436393250b5216fc1ac825d0d9609567b38fcf1e16007c4488254a8a7223c9afc91d11c12246448935f08b5513ea268811102a36c440b8daf148a204c35d86b70dba1b8436f8c6d1b421ccc398879f289e117425d54518eee029c39d832a90db20dc436544f902a204c22384430d8e1e8436d825d056d513640a86c1289720443dd5449902a204ca23c36d0f4151162e7879ea887369c33f8c00a88319540f9543fa71a25627b5c45d0f3d1dae7d28eb705a23daa3b4c76b0d821da2a1ec6b70892110c0cf8027034523e63588449087a080c08a8200915322a447c82c50e261332a1dc07303b150e640b88130e061cc2a1bc6d3090d50d60c294338002013441d8818a6a3012c449883b92ca20ea44dc89b26a211baa18c447086a00dc0188324a85f17c4243542d806a121aa15c11d00e6003aa14c8110d221afaa13c65d038608029fed3f927f950961a6825d05692e46a1283d1079a2e42a12cb8907b62ef2a11c80d0c0219bc350542188561f1c9f488d0a82b162ca0a53e7a7ce07ca9f9c6a910224fca0e0c4350d5208da0dec1c1037a003aa0fc06f0141507608e81d8a8371a849c88973123d50661f48247027206fc0ff53d5a7aa1fea9f6c41327d9505e1a282f6a82b117425e53f784ba0dba0eac30504de4b6c9b541d383aa00240e94ea78b0a1a14a0693f70d7e134430c84648f2b205c2c887949d473a8c753844aa827117432f8524a8231bbc363540f902e1e52a06c6570cb21192a05c4d10ac5502608a8146a80f233c21554058ee21d1a457c8af26a211b29fbc58527ee1afaa01c6130b4550061ef83be97df500405680ab17dd500660c80a91a794ffe30b861d0b454ff615a82bf0d9e0a229ead3d508554fee12e82bea7f3093412782b4a7ef12742b153f588ea003a9f9c5630ad21c1c3b253f180de02725b8c809101a2dc29f7c83712554fb613a8388a7d71f1c9f4c83112b54f9e350887912d62482623cc6d080e311a9f2c96b11654f8e13b8324a7c31c1c36345af8d4216bc49093df92d6243a493c835124e1a829eec6a50ac54f6e23a8038916f194438982e10a0222dc483c929120d4f661c593d788564e449eac8cd12e725d44b953d392d622fa9e8c2bd006e130a9e7c82f12b21f12437c95510dd4f361dd90e6a797045c0a453c987762cba9e3c5cf02914f1636c86c69d373a6c74c844aa7870d341f3825d05e14f0612493a50d6e112a9dfc1f306c221ec9dec95d11814eee36786c6a7731b6c363419b8492066a118c24504614ede298846c9deb3bcc77a844aa76b3e447c7844aa7673dc47b9844aa7631b5495953af88160ef29d6c5bf0b494dfe40f937e915721c44a088aaa7573bdc77c844aa753132c98a82c6a74f092431081a0a74b09240d053a3848a103c11853a1816a4e5c474539fa5b223da9cec6d30d8d4e3e1ee938ea7371b443635399816a225c9cbc95510954e562e185a4a72711b4473881f11ee132a3fdc8090cfa1fea9c8c8090ff54e3e4058655085607cc467938d92d621e29c5c80f0ef24e26215894d129e234a9c3c96b129124564ba8914921325d44845385914a24d64b28934a7074c542665381860a4c6c9bfc8a705894df636887be90c32504430537b902e204c4088e2f0e7e389a9bcc307061e3b329bbc817102620446b48d650e1a35329bac447086a1c1c1935373a69a11b29b8c91d11d54dbe99084cea6db4d741644821904200029b5c30505914da601280d4a6cf2224449536580324d8e99f800126c34c7c437482d905a22ba9afc82d11c54d76456935b8002209e4148826a6b3133c98a82c8a6af133c984846ca6ab20b444d5353913611c49a8c82d11d921264b38848a69f205c40a86f90df61224145846d04de4d36475891d11314d2e4aa88f8a69322a412b882311194d1e4168890a673205c4099338a68b14342325343911222929a0c1dd0032022297ac00125ea096a99fc1dd03654cf6013800ea6770c1c16253398a161cc299bc5d10f714cd61878272a667123c2365331902a204422184350f721eec2f98388a65f205c40a86bb0d6e1b3425e8700a65b0dc43de532b8b7e1e7a444c96511114ca640a8813088610f43d0932506dd4c9e1b787a0908725944215325902a204c2e1879ea6471334990c00111f24c7e4aa8820a63b03e4012806d01ad4c6e96c826ea633008c12b531180da4c4297dd313099d32f640b881325f632f298bd30508ad4c564569313923a23f2988c031001d09b640f889504d94c3e297930d899e4c2e2389309a5c223da983c4cd08b64c1647a930392ca236a980c815102217bc3dc52ff8b7e119297ec2cb05894bee40b88130e221c4c6b14cbd997a1c3465d52f9805a003a97bc00125eb22244b28818a5e71b14978c06d25df009400752ed80da003a975c4f108b54ba613992db05914b9e40a88130f414b9645682c8a5c710f421a83bca5c3259c47352df92aa22a296ec5f10b4d4b6e45392d992ce225296bc52f08e13ca679483071e314b5618382c8a5a73e841838ff2a5a31b643dd52cf888e10d41278324a59b1aec35b84730975) (ReplayFast.packedGroup 6 0x204440b8daf102636cc0488da50e1a114c22484431e1a068c5ac81851e4e046c2f8817c89a709ac40888171b5e204c6d980911b4a1c3410b803b08a61aec2248447001201bc03681c11e8e043c7748c011612081c0558f271b4e11cc0c0413b842e00ec35b86bb097a09ac26286dd1022205c6d788131b6602446d2870d027509ae40888171b5e204c6d980911b4a1c3410b803b08a61aa42248447088610f421a8031006a11e411c93c11e4e36ac600815516b1024610b803b102e205435d86b70122519422e932f0989024610b803b08a62044522881510261aec35b86b10892111c221843d0a6609ac36e84c509860afc15e845d006e36a43d4836d1e1a068c5ac8125030a2eac7938203012207fc22ac119001d09ae22986bb0d62519422e852908a614cc7f886ef051613ac10b803b0912204452286bb0d6e1ac422484430b521174a0a8fd10a46005c22a807111b6237440d881f112620f4135813b1e1a068c5ac81850d8e3c9c269942e8277204440a8db1102636cc52288071fc2003c09e813b1ae62eac1cb869e84d7085c2448453102200c401b847500963ba47c48da7015a09aa299c2170076114c40888171b5e204c6d986bb0d6e1ac4387947119ae513458485330a4614a426284bd00e201ec04d86dd175622446d4864d1fc3085c01d8811102a36c452286b70892110c300860f1b562d6423c81a3026e003a326c813102236cc1ee8655102e36bc2c08343048620546d8880708921932448c813102236cc1ee8655102e36bc2c08343048620546d888070892181c326c7c912b2256c417883110f2215449181f101e61a840d2820f014e070460045339022205c6d788131b661c3c66b9471042e00ec40a8db1100e1adc3588449088610f4226845d1b52181c32685330dba1f244ac882f121e16cc08f81a316b204944484533902620446d9845d102a205c6d7821700761c3c66b84470886516c15f421788a6204440a8db1102e36bc4098db30d761adc22384431fc21b743708c6d042e3a0426282bf0e1e1c3466b8da504ba11743d442179022205c6d788151b623f843708c6d0dba204c6d9880728c2018402f8b59161209043078581042e3694328870d11f201ec07b885310ae21644178833106a240449289510a0213fc3508777089a14cc6d392cd0f7923e640888171b5e204c6d9870d08a6111c21e8eb701020bdc66b42179022205c6d788151b623f843708c6d00be2c240308b5900b2519ca308453148a1aec3588449087a085c294852708ba515ca2e8cd700fa2eac47c820128bf01dc007545d9022205c6d788151b621b8463684531026111c21e82fb28b709743d45457902620446d9881508a6205c6d78447087a3adc38787a919ae097417d42179022205c6d78581102a36c4307824108a6204c6d9807b01ee214c42a8857105e20c4419887910ce234c492818d042e2eac04d8cd70e1e3eda10bc151102620446d988070d52112421a865507ba1a840f8842b042e069411a8c009fc3114c40888151b62205c6d788131b66291435d86b70d6211242218fe10e1e1c3466b8da528e25194a2e85230a5201c403d809901362c245d58243068619541ee945710a620bc43c81f103e6047ca2d86010c1e36ac5ac859b28be4cf40cf54719022205c6d788131b661c346d2870f19ae114c40a8db1148a1adc2248447088610f41cd839d072e519c6368b591ae60974a1281a3274a0bec019811328df024c0075465902a518e409879ea8af01ec04c8b090486515a7f0c453102220546d888171b5e201c7408ff1095612d4a309463129620c44ad94671fc236a430387c89fc3204440a8db108a63a04a338ff1095612d440b8daf28c2518c4a58831113e3f447f084890b525194300860f16b201846368299004651b6237946b88b251a698188e4a8cf0e6c1ce8c6d00c22d62a32c4531d023fc425584b51022205c6d7946128c6252c418895b102a36c440387c8a8c7114c40888171b5e201c35d86b10d521dec3ba85790ae6160439d8da51b4e2c2429480f90ad151861a0834318da017c584545f88a6204440b8daf102636cc52286bb0d6e1ac4224844303464e9425e8e81026e00d4387870d001e335c6d280930a5151762298811102e36bc4098db308ba36943868e81096a3fc2a2dc1a508a6204440a8db1102e36bc4098db3100e1aec3588449087a047c0ff8bab0f921a7c0ee895b0e1e1c344188cd71b4a21542948099161251661a194578b0203daa2ac3430b021deaa27c3d70fdd22465d5809b04051a7e1ee86550f921fbc4ac847792d625a2229c45304a24ca2229c453023e204440b8daf112231b41a088151b620e6ca27870b100e1adc224844328b21f2434f860f0ef62d644a581a3106200ec44f829888a7204440a8db1112231b41cd8813289e36cc403945508a6516423b87c8a89b1aec224844728ad4cbe99786fa88ef201c40988111b6620546d8944f112231b41cd945508a636a440b8daf06825134398870b148a1aec35b869f0c02182c3bd8dab1b42252c22e88310d8e227c23b8299007612f2a2cc811102e36bc1a088151b620e6c409944d0e621ccca27870b100e1aec224844712b6257c4188833129622843bd82990b0200ec584945781320442a2ac6070c9a1f242d893df12b1114e44888171026513439887330596)) (q (ReplayFast.packedGroup 6 0x380437280451cfd193638687131a2914ce40b88150d761adc2238443056a12f436786f8837b06f43268811102e385c4098e1b178a1c3c2998cfe978b19347db4b6b888610f42e7836e964312d4230496da8a60962478c817102a1b3c15486fa90b720dc42d476b888e06f4408864d1026386c40b8e17087a0bec67f870f0ed522ce01f8e7e913b081c772421d9b5e21520dec1bd102a205c10e83118d961bea10ec8151022386440b8e1711e206f6188807b04a2204440a8e191026386c40b8e17100e06f46f7857d0dbe087467f833d84ba4b9a10ec33d0e1e0f6c170877b270e22ca0dec31100f6094440888131c36205c70b821d0076017c59082430686160407b8853105e22cc0de8d8904ba33fc38783db05c106f6408821d00c22dac02f81bd16410f5e016810e843b0c4403d8251102a204470c88131c361aec35b8449088e110c1eb8b21021e01b410e8bc5014619541ee825d1b120e5c458811f02462272458c23f277d087635d84470892043c053831100f60944326881114e2204c70d88171c2e201c35b86b1088610f404a8cff067a1c3c1ed8e511d020b8445888b504ca20e4419836d110225b40d18f0d03fe1fbc5b58185034a1a5c793821d044a30821ebc3110d62112421e80df07ae097405280a100de0db40ff43d79022090c188807b04a2205470c88131c361adc22484431b120f5c1cb81bd16d6068c08f8361118220c443d8dab28822f126d5c815102605043d141bd902a204470c83971026386c1eb831104a21ac4224843d0c1e36ac08f8123178a07fc03781bd105e22fc1ae4db1885623446d7c83112b61f120dec815102238641cb88131c360f5c40b8e170686090c5388807119e256421587c90dba31b40de800f1b8206dc1fd8c209b5720544088e190c1e0e5c4098e1b07ae205c70b85810686090c188807b04a2201c3548449086a0d8445f882f10a6219446780f3031610ac0538151042608e461043118c9a111c21e82f7062131b635d86b7088e110c02c93d08623204440a8e19102e385c18886df1bde1b84647894d1642193453888131c361ac4224843d19fe1c3c75b807d178a080c600c36d04c9253635d8449088e017c0884311929a2eac4088a451b12094440a8e19102e1ac4224843d06da080c5e28c01191e1c0437d86c9073620444098e1b087a1ac42248203178a0f7432a823f0d6e110c6368b21062200ec01f889d83462daa188c8171022385c2c083411026386c4038447086a0a6444e889f105e20c44b4885511a2252c3f780f508561de40538311065a4dda636c8171022385c1a088151c32201c35d8449088e044401d805d05322dac450860f1066257c3e44c01902229146c4894d0c9a204c70d88171c2e1aec224844704ba0acc67f811109a62c825d5c817102a1b3c15086fa948b20544098f04929b10f432684471022205c70b88131c363fc438782f719fd23e630087c88c9b20544088e19102e385c40987390c9a4b9c39886c127861bec478cc8f0dc23ed246dc4571123514c12b464da5ce01ec40988170e720bb43858811102a110c21e87310e0a1e7c3268bc5103705141b747a990f225ac432464d9022204c70d88070d621aa421e8435047e19541ee87ef12de20d443f81f1034a0f0c31f8dc103563852323c833129915e6223843d001e14cc12e806701160bda299c447087a0bca269c1db05961c3c03e80a51d6d114e73c8e75091e39fa135c7c90932257c4a788f084ab0bb4399421780a2003a09dc44708864bbc15e409b902e205412e87008123519440888171b5e20546d880911b421b7c305857d102636cc52288070d6e1ac42248443087a1e8404d8cd7067a1c3c1ed877b1292252c417883112d2256c3f787c90caa191c1ce8bab1b5a2d640a281ff2832068c0cf81c32679026e04d88151026205c04886f90f421b3c380946508a620442238443087a509412e803b05f604ec5ac814306dd04ee03d8811102e36bc40a8db10122368436f860b0afa201c1ce87c912b620c409d824110aa2eac04a8b09068603da09dc07b1022205c6d788151b6202446d086df0c16204c6d988070d3e19343868b090132369204dd4650b52204440b8daf102a36c40488da10dbe182c22988131b661aec3588ff10e1e1c3466b8da5027614a403d809901362c245d5864d07360e741cb8c6d16b235cc12e814304a904ee40888171b5e204c6d98453102a36c40488da10dbe3fc43868da50e1e335ca32860b088610f42e7813b00f6026404d8b09175619343d0839b27ee31b209dc811102e36bc40a8db10122368436f88131b66114c7f8870f19ae111c21e82f681232054409879f0d76085c01d86b704d6130c36e813b089a204440b8daf012236942bc88131b661c3432888070a6601ec2808901120a20bc419894912da1dec21287ee84d704ec22684531022205c6d788131b6602446d2870d1ca215e43288217007620546d88a45100e111c2218435093e09ac7f886e118da0af436d82890a6601ec26985011fc2240441788531242252435087a916120d0ca2880f28f53204435d8449088e043c06280c1288514ce40880911b4a085c01d86bb0892111c299413b902202446d2821700761aec2248447027614ce08888f9161104ee299821700761adc35d84bd09a604ea299c21700761adc35d84bd04d6) (q (ReplayFast.packedGroup 6 0x9c11c8c330052111c1928d65015205b476493790da23bb20b6c817102203340148447086a0094593945300b238042bf83251aca00ac35d93f302da14dc969416d902e204435d93f30ed10336a298811102e2c9c09a8b6f0d76111c221816d019a3804020857f0d3620cc42b82bd08a609dc13d93f30a6d215e40b881510731b2437c48339cb239e440b88110d761aa42b48e850a7238a234dc0050006205c4088a95102a00bc09d81658d961be2066d4531e02204440b8b27264a2054721813516de0e743078241100e1ac42248443087a31b436e8165014e00bc34d8e290aea215c6b280cd186619fc419842106763454a128d9302461f245eb895703fe20e40d2944c9067204440b813516de090403d883290af204440b813516de090403d8335106720cc079469b82ca029ca298c6d0dba204440b813516de2c9c78088151c860e74307824100f6201c06780d1186635942028335106603cc077869b030a088c440883912ae1f22419c811102a205c721839d0c1e201c377d3eb10a905964088817026a2dbc593945302da1adc35d84bd18da1bbc223843502ca14dc9f193f28a6f514c4088817164e2054721813516de183c120807b102639144038e2927ea35943b480ad066a3bb476e80f30a6e14bc42b8ee11066143449281bd0ca21a829fac447086a4f8a0b6c0050006205c4088a95102a1aa42248447088610d401a8031006e08e415e8c330d9a05b437c8e3527ea055471480ab1d7d514e4088817164e0014001813516de090403d8a95194e00fc19f9453178a51fc418885501ee03bc2ba80a71c524fd40b2547f807e204440a88171c860e743078241100e1aec35b886712b606340a8947f1fc2130aa3fc0050006205c4088a950d52112421a93f5006238a472c8239015630caa29c811102e2c9c653833f026a2dbc01f88151c860e74307824100f6201c012802b00d6514c10ec21d01ed514e4088817102a1aec35b86a90af615d40de8e290ac615a428684bb271f1b2437d4fe18dba1f1a780d3251e012326120818f01ee219c4ae885488fb054c1c4809088f31aec35b844708860af42618bc4842718bc71d416d902e204435d8449088e11f401584791c52043c7008b27008202ac72c41659022205c35d84470892043c59386b70d5215d42bf857b1c5238040de85630a1a12f209ac811102a04d40b2816d02de1ef20b2c1350426204440a816502c61ef210fc8371191084e09a815100f6205c4088a95089210f421a800f00da01bc038821303822f5c619938f012205c471a867b1fc2087a43bc30d1f19087e4098811102e39141ee8655047e10f421a81f110ee20e4440821f07f6230a9c7c8131022205c72283dd0caa08fc35886a908024e3c0f888771072220410f8675275f18fc71d538f9022205c21e84351fc3069c461c3bd1bb908664ba88c2826b111c221843d086a04d49e042138d62112421e806f264a07fa09ac07b102e204454a88131c8a205472186b70892110c0cf811f043204d4007805500ae514c0278025194e1c047f88c33164e0e6c7278f231dca0cfc1098207271e3d140fa8bd6826b112422186b7033e204c40a8137026a1e8a10cc44908861adc0cf811f1022205c354843500da08e461982191fc22f5a10cc23d00de01ec4098811102e391440a8e43100e10f432a83dd259a21e441788cf28fe345410c8ca707360ce4215840107f602449d78ddc8433204440a88171c86018402d8e01164e0cec10c547f9026204440b8e450caa08f403d92cd10fe20d44b78879105e214c1ee806d0076201c223843d086a022c0498b27037a15ec07b8335067e35946538325053e0bcca3ec70b0fdd086640b88111026391432a857f100e182c11f89210d4219ec71a88cf10a60f7435b844301ee03cc01d804104322dbc21593a5072205c4048547b873a1f140c7947992c251de494886aa8e70cdc3bd52d3a8e651d424792d31f0d51d67c08f99060e3f92a39cf951fae0c1c7be546380ea518aa38c81710221b541908764a8cf3f7c7f4852f1fe5518e017800ea8a305c49d25445872e513c34e87c8a59b0f740f94e17822e168a610c8151026511470b92cd08a730842298fc509263f3a966d45110221adc35d84bd0b8637ea7f8c81710223fc436f92cc9fe3205c4088ff11c014fee223844327f522ce37088b2a8c3205c4098732a8bb1a841109447123d516e350886712ba248aa2bc83310ad514e35b86a90892110c21a8167274a009411c5451902a16a4a31544d910208824a3c947288f25d44405443831e1ea40f95441853e098a9fbc06f03814f4640a8811088610d41c486d70bf21ee29dfc6f9056d4e1e045800e9843114c24b8c209c2f1adc35d84bd102e20544098701288e14ca326c817102620443268e171c894cbea3285a908b22384414888f1e0b3c1412c52cd8dca329a131c24d04c53fc63708c849fc320544098141027e1e8a740c8131022205472388171c8a1aec35b84c51c0e1b7c0208e7e9ceb05143cf4e51902620443548435089208e461a88151c8e201c35d86b709763b947e78fdf1e46381c10a848d1c331a843e493e91245385e3888d169c2b35a43a08e2e9b5f001c002836d028e01541314dab902e204c223843d05e21ce2326c81710221932610c4911fbd2f1640b88150e0220447218b6f194e) (ReplayFast.packedGroup 6 0x205c35d8447089203340888b27102639141ee8655047e1adc22181f31caa047c02080e783462dba072c811102e1aec2238449019a044459380e3105e240443c88131c8a0f7432a823f0d621aa4072844d08ba06f403f857b03e213f40d284c70c7e084a072cbab1022205c35d8447089203340888b2701c620bc4b48879102639141ee8655102a201c35b86b1097a1b3437d80e500fa01fc68a876b04ba14a46c9870b289d039611f86b70892110c74881f3006a047c0d1811b0be24f440be40e39026204440b8e4507ba08fc06688151c86201c35d86b70892111c432895901c6364c0728b6f0c1e0e740c6818b007604940888e31164e00fc0208ca71c02039c128825d1a2a01f40748fe1098903a619d844d08ba06f42bd88b681cf201c22384431fc20afa072c811102e038c6c9881510261adc224844301ca067c0a1879e81cb25640668811102a205c72188070d76112422380e71c6a18040728b27022204d402d8ca707361f1a072c811102a205c72180e71c6a18040718d9312b2248444188131c8a195411f80cd100e03bc181841f07360e44653809102c205a40c88c330cf61a8411180e901ca3952181c811102e039c71a89591022205440b8e430c0205b20b0c44908861adc0d1803b287a204440a88171c86180449088531026391432a823f152a201c0308e010afe1a84a1180f50cf638ec0538c3302c207040e4c1c9001d03be40b8811088610f4213833f0676329c68a825d06de204440a88171c86201c0c880ef0f91039e408881701c6364c4ac88cf102639141ee823f019a205472188070d761124223816b02e230cc0488391080210ac0738191028604447188b270c0e0cfc19d87c9194e3454077c6dd27f5039e408881701c6364c441823f019a205472186bb0d6e112422384430346039c0778b2700b6043409a8701014e3c2c75981dd043503be066881710220cfc19d8ca727863452073c817102201740308b27067e329a071c8cf110621944098811102e39141ee823f019a205472188070d761124223839701de2dbc18186990c02182c71a8e01105205ac0b88c33012210042158223014e043459380e301cd20a635b844908861086992819e81c7205c40886b70886108419f80e3194e088c0308c3302d64e92073c811102e205472183030c1638043008e350d3221940778b6f072e233c44188131c8a0f7411f80cd100e3a440b5817118660244200842b04460cfc0738ca700c23952181c811102e2054721839712b205b640387c4826b016c02e8ff081df0e5c11f860f0246062a066c813102a1e840778817102a05b406686cf0df5033634d816d0606204440b80ef019a2054721813516de0e74307807b152a204c72286bb0d6e111c221843d086a131425d803b00c61b6c07c828510520dbc130808b012a0cac0078bd70caa0f7441981251c621b1c2cd875d090d20ce12094429053204440a88171c8604d45b7860f0482201c08f947a8607033409a8069178905b69928811102e110c21e836f04ba34540b6830290472054a25469b902a204c995416d9026204440b8e4507b605b461980ef102a390c09a8b6f073a183c12088070d35207e08c86ef80de003a34dc2751aca10141998db08a6f2574433447d86de4b9a0b6c1b7019a204440b8a95001e204440b8a95019a06dc21a86a908920c0c0778387046a11e40d288151c8604d45b7839d0c1e090403d88131c8a201c0b68bd70caa0f740f8943f0f8911e608a800e860703bc408881525a10bfe468842a836f112403693f682db1ac4224843d036e07fa077c811102e03bc0668a9502da09ee08d800e81df03344088817026a2dbc54a80ef02da003c40b881510262044221843507121e7c04881570b3638d20b6c8131022205c72286b10d5210f421a806f00e20f0c31f8ddd0fbe38ea077c0cd01de3c5440b88111e3205b475f827b1aca3ca42ae876884f73c5478c816d1d7e204440b8447088610d4193855d0da6120c3b1870326ea09ec24f84a11e460af47308291194d09ee7908f270d761ac478e852309e206f20b6c8171022111c21a80a7060a0c946b240ef9e2a205c4088447086a03bc75f832502da3c62077cf151e3e04d407782fd04f6029c0668811102a205c721813516de0e74307824100f600ec07c818d164e018c032886705161224418826f10aa226407888290aea23ac236427b886a111c1938f1905fa3c5478f88171022204c722881508f21b2437d934f051614ac1378763112a225c3819375103e208c7938f21114e22a43ef82c881df3c544088815102e390c09a8b6f073a183c12088131c8a201c6b280ef08f21b7478c8f2906060bfc36487650e063c9c3f6942081df029c4088815102e390c09a8b6f073a183c120807b007603e40c68b2710ce0cd4418885501dd03364088817026a2dbc066827b005a00bc05e80bf1aca1da423e8f291e2911f64088817019a04d45b7827b017630cc017802d088610d423e427b9022205440b8e430d761aa42248447088610d408780270052014c02882391fe21c04619847d1e4505b61828d64819b204440b8815088e10d45939453019a00ec012802900b238042bf816d0dba09ec6b28839065909ee4088817102a390c09a8b6f073a183c120807b100e0cd437780f682db204440b8b27019a1aa401284350892)))) (q (q (ReplayFast.packedGroup 6 0x1c1499c873109aa0584195809117561b6c2418285053e1312048c0cd087a10d422383bd00f2205c40982f70e0a1cc426c84d502c20cac0b693d1012204d41348f731f1a0c347644135a5ce1aec2238449021a20449e1813515a5084e1dd82c6826b111c21a843d05ee033403c8705102e204c39884d502c20cac26c82f1077a002c1b693c3026a4f4436d828482c3205c40886d30ec504d6048809b0686160412186b1087a11241008447088610d41958281026a05840b682131e5e077477a4213902620441348ca519561f7c63b416d902620446b48d5f0fbe34e20b0c8111d123a7474f8e95060a0eec69c40cd8016205c40a881310221aec3588449088e10f421a816100e604349928203019a06f407392e70e724f0c39894390d820cac14293d10f7504d604d8815102620445ec8bdb177e2e145e48b9f07220f441fb86e10e824e2a073c811088e10f475b82f701cb039455b808515c5039603f80811725033635880770d7601cc00588171026149ca32941301ca033439940e58d761aa436087030ace120a066c7270dae1b1a04dc811102e112406686b1087a026c5eb93250405026e0668811102e1aec2248447088610f421a809b02a2039c08893c1164e2dbc07281bd00fe39540c293251d1903be39c864d1d6d039635d80cd01de1ac4293870b1022205440b8e43088e10d421e84430136054407393c116de0e7430788131c8a0f7432a880701c9039e07788131022205c72283dd0caa033440a8e43100e1aec358803b084238c40738b6f0c1e0e7409a876b0426149a09ac23f1026204440b8e450caa0f7401d84211c6204d40b681f1019a111c21e80851a2a0bdc40888171026391432a83dd0076108471880e716de2054721860f073a201c109c70b01cb03943f7416d90f220bc4ac8811102e00ec2108e3101ce2dbc40a8e430c1e0e740b640e99e8213d474a40e7826a03bc04d81511026204440b8e4507ba195411f80cd102a390c40386bb0d6e1ac42248447088610f40cf8143023e364c0f7887b10fe20c441a88c112de03a43f782510e160bec07341358136054440b88110d6e1aa42248443086a069411a8c33035238ec09a8212884303bc04d81511022205c35886a9089210d421081a5046a30cc0d493ae8843204440a88171c86204c722809b02a20f7432a86b70892110c1098607047e0e74092818f0f5207ba077c811102e03bc210863d1c75108621a80ef0c4e047403b81db03ae10f41df441f85e21cca1b0c43d086a0efa181c443086a1b641c440ef902e20440778e3b1026204440b8e45087a10d43ef88c281df026c0a88811102e1adc224844301de084e2108b6e81df204440b88151c86183c07788131c8a0f7432a823f026a38c409281ef10f620c448885b0826b204440b84350d52026c0a88449046a30cc0aa85991c6903be4088817086a1aa404d8151089208d461981a71bba10f41e040e5a79e25a2071c6cb0d8d026e4098811102e39141ee8655100e038c417896928fa026c06688171022111c221843d086a0bec68a80e501de3a6c1698e9e81df03944088817019a10f4223809b05f6345416b82db1ead0396408881701c620bc4b488131c8a0f7432a88070fdd026e071882f12d2204c40888171c8a0f7432a880728fa026c07280e3105e243c4098811102e391432a80cd152a205472186bb0d62111c21e80ef0a52113422e8e310c0e16cc0928b6f00c20bdc13040ef837a03bc0de80cd088e10f475b82f70c9903be06688171022111c21e80850269026e071882f12d2243c4098811102e39141ee8655019a205472188070d761ac4700860b013638c43f7870b08c614a40de844f0c9a16cc3d1825d01dd058638586bb0d62111c21e807705ee039e293864d0379026e12880e3105e22fc4098811102e39141ee88151c86026c07780e71b260e5c1ae413585ee3452077c0e5019a205c4088a95102a390c35d8449088e3fc43808f231d66009c0ee80671e8a0434039845481cf038c41789691026204440b8e4507ba195406688070d761ac412e87ef0e1619343b585bf0a51026e07286bb088e11240668811102e204c7228655047e038c4178879259a205472183dd117e09440748d9301ce2c9c086802512d22a5440387ef0e1603bc04d825d0af23fc409e8f0a81df204c40888171c8a0f74071882f12d2195440387ef0e16039401288151c8622fc12880e91b2608fc43c92cd019a2a5435d86b1088e110c21e84351a2a193416b876b0a4e01d4007813d2755039e40b881101be01f40738d1481d30e5c1b040e784ba019c03581432879039640b881101c620bc0738e310d76111c22480cd02222c9c4b48879102639141ee8655100e1adc22187ef0e1603bc08f81a316de048c6c980e901ca131422e81bd00fe193472a825d007e329a074c811102e112422186b7023e068c5b781231b261aec22380cd02222c9c7008bc501d2097403e8d1481df204440b86bb088e11240668111164e204c7228655047e1ac4966807f0ed614a422e8e010b9e204440b86bb088e11240668111164e1adc22181a31cba01045b740e79022205c35d8447089203340888b2712d2243c43c88131c8a0f7432a823f102a390c40386b10c0e1fbc38580e7259a16cc03f844d0a521daa073c81710221adc2248443023e049407340e99022) (q (ReplayFast.packedGroup 6 0x180209dd3250892204c40888151c8e026c3548443086a50f45b9813b0052009c0128239186a06dc70386df1e46054c1c48db2836f04ec015826a827720444099325287a2dcc40a8e470136112435d86b7088e06dc7038c6d098632ac01888b3021e2ca209ad3251026204440a8e470136112435d8447026a50f45b9827b036e04ec703811118da2ca44598caa84f7204c40888151c8e4c9409a943d16e600140018bdb0136112435484350056009c0128239186a09ac70386df1e163c8c772812502aa081c7198e371e8a16640e8426b8d761adc10ec69b097504ee4088813264a04d4a1e8b730006112435d86b7088e04ec0db8e070986181c018810f013d06de4088813264a50f45b9813b089a2054723839d0136201c22486bb088e1b7c1358f0b0082061459483d71e4504ee409881108921aec35b8447098a3a047038b2908a600c408741359022204c99288151c8e2a5c04d84490d761adc22384430d3604d40d184c516e6381c74086df08a62ca47858e7f00f2043c0c2806d04f63c8a09ac69b1022204c5ed823f102a391c04d88070d761adc01d8579073a183c09a86df0dc2381c65584bb00be01e4594807b0686160410e41359026204440a8e470af2183c1ce803b17b608fc9928a97100e112435484351e161f2409289611c6624a4435818d02a204d409d800f023a167411a8f451c8206a461a413b902620440db806f00da30d444e8f44826b0d044098811102a391c2bc860f073a00ec5ed823f100e1f244b0892910d606340a893250d363f3c7858a451b2a2a5c35d86b7088610f403c81351d6612ec7ef811d03d2381c2458e5100e604ec14f836e8683204c40888151c8e15e41ce860f100e1f244af894f11424c9401d8a451b2a026c221843d19560d0414c825106dd15e601d869b102620445ed823f264a2054723809b100e112435d86b708862dcc0cf8579097601740308079165232ac03d83430b021b841cd80f710b217c44948e3712c223e22bcc44908864c9435b881110262dcc0cf803b0d3629146ca8bdb102a391c54b809b100e1aec3588e070afa1b7c3058f0b1f9e008408d879f0b521dac655834107361f244ad895f12ba253c4a588a10ef60a6438585791a2e193416d8e1b1d66148c038933c8ed73c2c408881316e6365454b805b001e2ca43b58f45026a01c40db806d02663fa461a8ee510ba06a4055896511ea133a3b5c813102201bc75993c300fa345a303c81510263daa135c57d0dbe182c13544fd8b9e118a181c3030f790586409881108921ac4354843d086a01d426c8077077a08dc1008de302c22f6a066c117001d032632a92cd09fa1fba03cd325019201e406681190c0d1a662f8817881df205c40980ef0379181e007847d888610f4126847c819b10f435884490406181c0648079102e204c3548449086a047434d8699037a1ce43268eb71fa213cc7f5863d03a2033411c46998d761ac429285290e0a5182303c43d088e0bc403c80c9049a180608e800e83df19541ee87ef03de13f64b7892910fd136e36684c488ab205c40986c10db61b34369873308a9032697180c8827b04f400744559f1a3e1c3b88f88867b0cf45ea8bbf035a2dfa19ec33d182a06a46ec42819e921dc47a241359d663d140ee8f0a819301e440a8813102203240488a590f3e167400740c990220244358843d0892080422a86b70d52110c21a80c9264a031c0cf82351e262d7c60a81550bde3742066c81510261aec358855109c613a4360870509061e7c22e8528819320446ec86a9089210d40d48c15046a031e08d92dc81233ce41dd8f9080f320443588449088e10f421a80cd040201e403a932501220bdc1de84db01920a0427e816d018e04d45ea8bbf16fe06b479c4135887a10d41de84db102205846ec8c1503521a6c7a28135072113f621e8435077a1ac422482010136205c40882fd0ed211543008dcb0e823ae427e8f488c031ac421e8449040210d41de8455102e204417e876901363ce40d58e230e823ae427ec1dd1e211156408881309f9032621e8435077a01d426d80a71026204406480cb02da115427ecbdb17aa1f7c5df44db8d621aa431f4455887a10d41de870b02c208fc4098811100e378c6ec8c150caa0f743f78675080a06a44b88221084f20dc443416190220cf479c409180f201d4358843d08920334100881710261aec04886c102c21ce4210c69b0a49058603a86bb0d6211242238527037a039c326811101723fac75b848309e612847e8409180ea4c94358843d0892080440886bb28c2149c0de80e70c9a108405c80b7173e026c40881611fea1d045e440798d6210f422480cd0402205c40986bb088e10d4086809100f2039c26c84d509b6058419584550e66109a22ac6b1087a1124100809b1026204422a8bdb0e1e2e4a22ac44903821aec223810d0136204c40884550e1e2ca46b48e2f00fa02b47444455813620446838cbf17d6344c3a081a91e91109e223843506561aec224810d10223e9475b8ee91fea0c3457a8b9f00fa32fa073c817102606f439c864d01cd10867a38eb703ba3c321e8d3890ef50e4604d8815102237843708c76867b06ac0d38c308503205c40a86cd0df6120c24f81358d761ac4292833d088e10f46d582fa81230334005881710261aec35b8447087a10d403c82f705e2) (ReplayFast.packedGroup 6 0x3b0c45084c710ba1ac4354843d086a22461e1863f11220eec3178dc491a34e0c16348cf898e1aec358881710261b04210c447087a1082461c8c1115323f448e88ad1151230626386b10d5218fc26684cb116622de45b88bf8e861d0404d48b7902e05b439e87e51a6522ce3178f489153024416348a387763d22450c4c70d82205c40986bb0d62111c21e887b00da108617b84210e6122765768b1d015e2b02440c6bb0d621b0440b88130e66149c3548e891dc23b2477486d50db613d42b38eed1dba14bc440489b815602b45f948919dda14bc36b8edc910f1a6c3178e9510261aec35885251e7613cc441c1bd0fae383242ec69b10b922060de88171026382c39e8cf50e1e383243fc51f0e6121ee36086bb0d5221fa42ec6c10d761aa442e807100da21ec43fc8570da6158a43dc85d00da3b340388f9d0d963e847ca881710221aec35b86a9088e10d47d48567065614d436b8f990976123c43ccd3d1bee1cfc6f8485d8d963e54360881710261aec3588447087a3a7c42e8f9d0a4a13cc3988fa505ee1b5c7d08f95102e204c35d86b71f3212ec247886b9bda33a43878dea90bb1b2c36084490d761ac4223843d00ea01dc0868ecd040221ac42b885d1f5214e436b8f9890d710f403b86bb00ea3a7c3658fa11f2a1b0440b88130d6e10d426a84df0e623e941e184f910d6153c7cc84bb091e37a46f687df1b6921ae35d86a90dae15a242ecf331d9a11240e08fa11f2a1b0435d86b7088e10d442b8fa9065621747b986db1f3212ec247886797de2c5242ec449038210f421a937917e22e6c1e181a71a592166103884b816a000498f884a90af205c4088447086a1da43b186d5064920e61a7810c906f1d1c2658835a626250a0d0c055034113062ca8357021d12fe25f86b5098120ce1f887f49063160ca05482f8b16196435f4779901e1de2414c5930219080e12382028f930d3c17b47a9830205ec01383a903451daea2388628c9b05c41d182968c031a8c35385268af3184c34585850d7d122e381876c88eb1bc4379806687af113c2bb850086830d0457a8337164d0d061a183351ac907ce11f83d900fa07ca188c00126c206ba17dc11727290a6603884e2852f185c0cf427b9fe60c1c7c342158d761ac4223843d05ee149c07341e9913609c20dbc89108b1058617885250e7104d636b930081df1434038809e817b0474377407992a2014e494885880a3204c40888151c8e026c4039325026a1b7403c943d16e609041ce860f0f92256c4ae8855129603bc03d80bd00a22ca41a185810ef203dc39d8041007e381c65580531c5e4fd40f440538d761aa423a856880a3205c40a84490d76111c087805300a21c0205ec0ef00f6204c40888151c8e4c9403c943d16e60e7409a86dd100e183c3e4895b12ba252c42a82410136029c09d8b29017a02fc6b48e2f066e15cc3a0877882770d0c2c080f281df204c40888151c8e4c9403c943d16e60e7409a86dd100e183c3e4895b12ba2154120809b08921adc3588443087a080c5ed80ef16520d0c2c0813b02c2029c018802f01e603d403e807f008200fc68b8e1b1c0e32aca1294150f45058604d8811102601e40778b290686201c40a8e47264a50f45b9839d026a1b7430787c912b625744a585810ef21cec35d86a9088e10d40b081b7006a00cc2b4832d1c2907a63a08d68836f06dc0708ebd030a3afa0dbce8d030a3a420b0c811102601e40778b290276026c2c0843d264a1ac4224820317b62054723943d16e60e7409a86dd100e183c3e48961125221ac4ad895d1246090435484351cb2395472e818d03d205443508239042a30d209dc09b0686201c4098811102a391c9928079287a2dcc1ce81350dba183c3e4895b12ba252c2c087790e76215412084490d761aa42238435007600ac0148027004a03d411c8569065a30d471780af1ad103be22486bb088e0444012810c80f304d436e93251026204440a8e47102e201c22486b1087a01e40db827b04062f6c0778b73073a183c3e4895b12ba21544a5813b129a0c4209dc23f00761b7404d88131022201c223843d1652018c1a1858128aa0acc09d80f681df204c408843d264a1ac4224827b04062f6c11f813500f206dc25a803b0dba20547238a970d761adc221819f00ba01845948cab0f3e0e6c08d800f01de01fc70d8161282503be04d85810686201c35d86b1088e10f407b88591252228c4a8829928aa094438582fb0a5203ba13dc13500f206dc478803b0dba4c944098811102a391c54b809b100e112435b8447088610d403d827b16e6067c02e8061165232ac12183430b020e6c07b811b10b2003c494806d1146254419282970ef24de46b4427b80f601e401d81350dba204c40888151c8e026c4038241073a183c3e4895b12ba215413d9459165109ee40a8079026a06dc40b805f062106de09a8079264a204c40a8817088610f438082b3264d04ee03e870b05f6345a03cc13b1026204440a8e470892110c99286b703462dcc1ce81350dba201c30787c912b625744918241152e026c358843d036e01e413d84731c5e15cc3cf85990b363904007867100de1a840ff864917b509ee09a81b70d9a204440a87b8836f04ec35b86bb02cb1a6c25e413b902a04d440b8164826b04ec21e93250d62112409a820303fe01bc4098811152e))) (q (ReplayFast.packedGroup 6 0xeec18388bf1f0a224410a40e78da21ac4354863f087a10d41e188170d76039c0e08421060e22fc10a856111221154797862f1ba5108640b88131fea22cc6718dd30e1e375a10ac813102237146e587d71b91070640b88a305820eec1838f471e5e1b3c36d889105023cfc2978d0481cf1b4417e86b10d5218fc21e843507860b2c04882c7115a247447e88c10382133c317869b01cd070640b8813102213246ec8dd31bae1d0c3868ff481d31f546eb40e79e8e13c479d40b9888e22040538435042a0cac05c885d0d82205c40986bb0d62039c03780771d5e22847f7830d01d21ccc2938feb26ee0b5c43d40e990ba02e410a80e700ee3fbc440830d05960b14453896711ce220442e80b9042a3fbc18680a71142111c21a832b102e205436586d71fd23f6c29c846d1aa21b7c6a940e7888e22040538435042a0cac42e86c1102e204c22486bb0d621aa421e83c308421ccc3af8071021a08040e0856909aa137c36d80e710ae03a41868091110d070621e844900e2029c22384350786070419588171026134c26c88e1061a22dc0b6887b11d634b2470c6b1087a11241008f49114623e45c48be30352338a269c6b1087a112410080a7088e1aec08684350786070419588171026039c42b830d10f623846a88d5515de134c5cd48e18e7a2bcc0558bf490f732ec39e8cb490af1ac421e84490402228c75c88f919b62e2403f8ad88ebf10f421a83c3088e22040538215065602e442e88a110ad108644080a70d82205c4098447087a1d7c450807109aa10823afc75f087a10d41e18881014e111c10a832b10ba204c43d816d11c222dc6aa87d91a59238640988a3121d22de0b68817116e1cf46ad487b842a220442e830d060a291242bc8e11fdd1d7e360881710261ac43548447087a18fc26c807108431cc417b42159102029c42e86c1102e204c22486bb0d62111c21e84350daa21ec42b875f00e201dc26a84df021a080439882f70786039c0748215060a1084443cd33172e34dc2698ae888432204053887b00ee024210ace9d05ae3e22074c449014e07040748305196632e45f08caf197a06b47a340e9902603a479740b99102029c42e86c1102e204c4088447086a131c05c887b0656256c037821508421ccc4b4888711f20c346ab8d550fae353a443c811110e341a10ac881014e111c22486bb12b601bc0868435098e21ec19580b910ba1b0440b8813087a509c0e684210e6608544b4888711f223ac1868d2c91d70b0447548878d76131c3588527102e33d46828cb50e7e221a4b4c95b00de1aec26386b10d82205c40987330a4e111c44080a7086a21ec195885d0a6a25a444388f9060a32ca210c6b1098e256c03786c1102e204c35d842092b7220405384c710f602e44ad885c948b1b647c649698a6a14c47c686db1fc9256e22380a7086a0cac26386b10d5210f41e1863f12b625a46968dc5061a22ca4b4c4c70d621aa431f8449014e070429a88b3181a02bc698495b90262044451830d0a6a25366ab88eb8fb23552448c6bb0d521b5436d85609103224403a86bb11021aa436888a98dae1582448c8810172217436088171026112435d86b1088e10f421a8ee100e201dc26a84df021a3a241008ec30e620bdc77483c301ce0b5c074c3bb11221f5c67240b98a56131c450806d00e602e4065885d0d82205c40988a90e6603a2467c4f505ae2342074c4c70d6210f42248201042a1aec293881710261aa421a83c30c7e23ac4a688cf01d22c345d78dbd09a636fa074c4c70c5e03a2467c8171026233a4a6c8eb0d76131c358852710260b044a687d91a9523ae26386b10d5218fc40988eb01d218bc44848eb898e1ac4354863f0d76149c475494d898e0eec07448a990ba1b0440b8813088e10f416582f70e6213ac45484ca91431aec354887b0acd220644088a10da201d47f78073087a21742238435078623844a1c6d9064d23867a083bb0d621aa431f881311c21b647c28307121f34c43eb8d3691c3204404d816d0e82372a450c88110ba1b0440b8813088e10d442b832b1dda3b8403880771d1222843998ee905ae3b0c408843d086a0f0c1dd8caf19ce1d0c66e48a180ee3b0c21e80711d12217436088171026111c16582f70e62142c2758ed9003a0eec16388ad123a1b2c36b88e11dca3b74441c48f08ad22064508883110123e675c82d71fe9221e75c84f51fe9220e47c86b1087a01b403986c1102e204c39986bb098e149c42e86a9086a0f0c31f890f128622cc4418887116d220e360881710261ccc35d84c70d62149c4414943837a205c7088dbb1c121cf4451490f898e1ac4354863f087a11241008817102203a41dd862f1b8a374c5db8dd919c61cf40428eb891f301cc03686c1102e204c399885d10221da4443c0b7098e1ac421e84490402085435d852710261aa421a83c30c7e221c47588f90fae1f946df48f9902e204c7088bc31c26134c58f48eb99b61f9467d4887898e1ac4354863f087a112410086bb0a4e205c409888701d20eec31788cf9ba62edc6eb84d3162103a60748f46910f131c35886a90c7e204c44884c9110d224667187d91a21220642e88a1088e131c43d843506563bb4440806f1d861ac4354843d11212206360881710261ccc77484c70d761ac444085271d120c1c16b84f519652286467806d00de) (q (ReplayFast.packedGroup 6 0x8f4110421b847a086a07ac24301e9088e11e822290631a144184833902620ca41cc24b107120a61258828852f092414b4be187c2505a09dc24302752f6e407945497b300d4a174bd78c3250525eac58b28252f1645f937a8223092c088410b8496042a084c24b0211043e125810e83ff091c0ff410d849604320fec24703f9080612382008473091411c4235848a08d23c9c8170f251e4640b87908f1f205c3c7478d902e1e320d1c24903450676124819c833f09240cf4285849e0a12143c24f050d0a2612782888507093c1414261849a098212fc24d04bd09961268264846709141194237848a08da402c81110091fd640987f48983092c260464d84921932411c05910452efe32e9418913f257444f48d788561a849f788d6919b23342154b938856236446b4b85844a03525bfc6d30aba25d6018848691e301b407c80a090af03e406a456b80e6215a2b2c30f061a4922197c56b0d4e1592194c32908620cba1e0c6b10d5210f421a863f07820852299cbab00b2205c40a86fb11e214ca45cc97511712dce970888a96df0d643d14b5f804622da594c8151022026c71686df1bed1126224852f1dc120964128000948b00cc0c04969a8d611b2140c02308b1085610a816d0501253604d881710262532140c81310220a024a6cdc70fb2389a0e0c16d0381239e02c86c6912b0164998484f86e21744269484d9196213a05cd39904e5024648e884c80b31b5c36c80910516016405380b90d821aec3548447087a10d419283bf0da215a443b88e7089225a458e889504dd239e4098811129a34b2451cf991f42123c7ca426b984a02a459240918db209ac36b80590da221dc35486bb014e15a42238435064a02e436088131022024458e84491146355a048c43d086a0efc02c86d110ee1aa435d80a70ad2111c19280911a5a1b2c52248a39aaa1b2c4738f86912b22544b388a716be10f421a83c31652228c1dd85391e7d2d7e7cc85391f512ca643b8447086a029c1928817102234cc69c873d05923ea2135c6d7088e10d402c80a7064a1b4443b83030dba09aa448c81711222ca437286e11be12ca640b88151c4a1b8c6f948e780b2112440a88111fbe3fcc7f487d7099e23dc4b388e7112a11c499a85d126592c9e1488270963b18f42744b158046116a579c817102a313c6a986e11aa12ba604d8e2d0dc23262522cfdf0a723fca181c8150605224640b8815112125a67c085391f19112652289691fc90c0e181844918ae1b7c625487790ee0c141878fa890ef21dc7b94ac1860a4bf255bc471152f4b844534a458a6a14e47ed49698a623fba4adc8151022026c71f86e11949250e35886a9023a18fa49fc8171026026c71c87d91ba524f647c88e8921f205c408887891fb4dcc13948f992aa24fa475d2d911b9238631784ce8607205c40a8302918709cc413c001104e2262460c01b04ad221e2cd879e8843255449f874a80b30164210487b902a204404d8ff1110e1b8c70244498dc21b8c6a143039ac231543728d4081cf18f42d340598dae1b6407386d100b210f421a83bf088e0c9c7df86cb1f6a204c408887b08921b0440b881302da0c0c3ec8d631aba1cf43b88d551f6e134439843038d82205c40a881310221aec35b809b1ace1dc436f83031f6d112669c8d370fae18f469843038606351202cc6d900b10c0e460873080b31b442248447086a0c9c36e843d078602e43618817102a204c4088443012221ec69b8d351a6634e43eb86e10dbe34c46248d2b057a0164007859f02360c0a43dc6d110f5230628584ba88ab22fc40b88111b8e1cfc6e544498db210f421a83c30da2205c40a8811088e0c9c36586d71fe63d1413d8f871fbe0eec16484491a7234cc45383710e7a259c3de88e708a922de23888818002239c4b3881c88933d141dd92e881cf039c210c447088610f421a93b481cf3ecc07386d10d761aa436586d90dae15842108881089122ce40988111aae3554454c7d90fae4d62224c447086a1b4436c83270d761aa436b85610d9604742248fbf1f6a2174450c52f1f5d224664a8c970dbe31ea443c81510223fc465448818db221ee7df83071eed10862238435064e205c40988111dda3b947648edd26f214bc6ab8d551aa21f643b884211dd1217640b88151aa6354436f8d3c90af00b411280dc8ebf23dc3a584d592ce24f2269d35304e511562e88470889302e436186bb0d6e4bbc26144218d82205c40987310e6613ac16593a882db1f943ef805081cf1ac4354843d086a0f0c31f80e702da3e74799862f0da21b5c7d48f9d1026204435d86a91f3215842978281842a388c3ec8e2082db1ac4354863f087a10d41e188130da20a047a083bb0842243c0b64421888e10d44a142818da210f421a83c30d82205c409844705021cc439984eb05960b14456891d11fa132c26688c1116618bc193852f0db63cfa140c6d70da21ac4354863f087a10d41e186bb0ac20a044088447086a1b641938d310fc234e2140c8a307763d1c79f852f08421b2c1404421902e204c3a388371c4e24f4389937e81cf1ac4354863f087a10d41e180e71f3a3ccc31786d11f5222fc21081c11b89108635d86a91151070645f881126f61f6471140e785fa10f421a83c30d82205c40986d10382039c398873309d60b2c46141c18d621aa431f8f411fde) (ReplayFast.packedGroup 6 0x2f146b0852f09121f545944d6189121aec79986a911ce15847ef8d611d71358e21e8435077e25326b0c817102622fc6a4cd490dbe026c3ea8d629a9322fc40b88151022358439e8d6686071aec79986a911ce158435b84bb1d0a243c1818fe91fb6123c7e443039d0a352476e852f06063cfc7e743038d6e1aec25d8f330d52239c2b08e85121e114c181885d25a63d2476c4edd8d6e1aec25d8f330d52239c2b08e85121e114c7ef8fc51eae217427985351e8e4c7476e4ed98d6e1aec25d8f330d52239c2b08e85121e228c358830d1eae3b642478ee49e231aec473881710261ac429287309a931adc35d84bb1e661aa447385611d0a243c4518453102e1ac47888f3f1eae22cc29a8edd263a14940de873d1a913d5e35b86bb09763ccc35488e70ac23a147ef8303121e228c229830d25a63b747a4c29f1e913cfe35b86bb09763ccc35488e70ac23a1448788a308a614bc24788b304f63cfc186829f1dca3d2698e81609e231adc35d84bb1f8a3f3c2978eb990ba2ca43ea8bc49d0b239c7998fd71fde3f947f9848f1d0a3dbc1268f491eae115c00e80211d723c441768c009eaf237c9a584cd00a31f6c3f080509e93205c40984eb09e61ce41768eb89d0b3ccc7eb8fe5091e205440980231d0a4cba782c81510263c12742c0591d09058640b88130d761ac4223843d02c13a16147829305163e346a08e849e8f111c221843d086a3acc755848f1d45341645f88171022341439f8d069e8b008c24788da9e831c14038851309c93cfe02c845325a63506014828486070c0c45f8890921f205c408890f117e350439e8d4491cf10f440b88130e0a1ccc22387310a260bc412688e69e77123c22b8f39a8d211b2799c059102e204438187649e5f24044294f298e061d8a793c70509c93c8e4b787ee9e43195c31f4f1f80ea003a78ec3ed05ed3c661a587909e2b106411b4f138c32184423f4ed99daa3b6435f4881910211b2780c4890df93bb629784ca9dd313c422d84cd1d8716a475fc6270b493af69ae82c69d6f07740448eaf908a20826e5c2b3095638cc130848306a2372a74dc11b23a13a562d485a29d231b243634e8d8b52168269ac2cb1a693a2600c88268363209443881b09d030f9c1a2844a9cff1b4c2414e61a6ba0b1272ec58d281d396627a84f121e5395627a84f121b939461a887909c8b1b3c7224e47a28212448084e4585420a12721c49719b539061d382bc9c7f1e541aa835104c138ee3b3835701ad0ac61588e3986c6098a71bc58f107138d616b80869c670acc25586fc9c6336d447f4e2f802e411a714c4b508c5389e22d8e258b521692711c017104130d64108dd9269630d2710ce21002e004c8c04e21a09a00848114e1ba5ee095a705ce0b013d385625184829c2714c46124e118b421744231848908dd3096612846c9c1b00848bf4e0b87da0bca704c1ad0169381e2df84629c0b16a4700cd4b08b530d62448c349be7189c6f8c5d10b4d37a624484609bc70a3c8024de181f602726eec2d7219537666a584569ba3004c4124dcb8b0e1e4238bc7e90e2d37263b886e8812302444564dc7890e121429584891b7f4c5c2654dbd86920c9a6dac82d058936ce25084629b57126c2414ca7851a329a6cac30d0589364e2c184609ad300549ad4d658c4e133a6afc30504e5357648589209ab74d0c1624d53a60a132a6a8c023002a416a6a5d3030001350e00c935a9a7b189c2664d39860a0b1269bc49308dd34d614582609a6714c498584ca9a57510414f8369050a0a1c209844a82bb0614009815d10c2209268bc013105534561b1829d04c5344e2c7810e9a23188c0a543198daa0c6414d828499cf14742324ce580264d6a66dc4f1002e115a65ec0e1010d32ee1698ca899730d643d24cb5892211ba61acc35090532ae7ad88d699530a4c653c01504ad312e6258256994b0a2c1424c99908e22b264bc321050931ee144828705fa0a2c63d4c9585fa0b1263dd3490589315e0708011104221140434c55858a312e14582fd05091c563f4876f0e29312616b84f50e3530d629584ca986701cc08c92f8984b132c24484eb08c12fd640e92e108dd2fae12686c6963b01bc08a81f503ad25ae2508967805601924b2c4f509952576298847092ab191c490494f8b9e11924a0c40327b124de11f93e6819308fc06448b187aa22c234fc80b0d3d24be1d093ec88931cec22441ef847e07ba496c80d288924a602c934e923b01dc58e41a1875a06821ebc64b07ad23ce407947291b308fc966447980de11e23e3c80d0f8d07c611f81f083d708fc0f541ed847e07b2078c24301e11f1640687c481ef090c07b40f3848603ca3bac80f0ee91dce40787728ef7203c3bd418f8482063a0c5c24103150636120818c8fdf202c3f74777901e1dda45ec8d91179232e49488f29057232c4154875919621d2420c8cb108121ce48e8872908f2474423483f923a20fa485c94f121524164a789049177253c45d48b5929e22d248cc95d123124464ae891091df257447748c592ba2312480c96b120121c64a0887090bf250442f492b92aa24da422c955108924964b3892e907b259c41e492392ca24b2350c92b0d41248649286a0923f248c35048d592421a82469c91f0d4110ae46a842a9033234c215400190320002415c82b0001207640e80008443))))) (q (q (q (ReplayFast.packedGroup 6 0x204c2238443087a10d419383250e062174a1c80d10e6614ac06580c509d60b2c30588a31f423e649d981bd0a3e124c74f8e6b08c6019c032800f051604dc1378e891df1058609e848900b2205c40a86f8827b1a6c03080590d761adc45088a9286219441c8813d0a5621742438483098a058400788151026221a0b0c061088e10d419588e700da02dc0b0829f2892181c3268062827b01844738447086a0954195813d00e6032c1e0413d91ce05b44508fe91f4209ec46f806111521944a188fcf102a204c3d0879f0b5204f4785802108b10956473816d11423fa47d0827b11be22347e78817102a204c3818f1104aa3d9c011845708b213ac2d4873905962dbc12d427b80c20bf440b881325be4d2c162827b099522a60b688a11152239c295885d28cd22a60b688a11f42239c7f4806105fa205c40988a911671ccc39882cb09d6182a454c6b70d76228425d816d1f42239c7f4806105fa204c40886a90e0615846fb88a91be9228603082fd00b2205c40a88130d761adc22384350df61be414588a10a6612f419382b30e062174a1c87330a5613ac16588b310fe3d444948f62916714cc7e289291ef9228640a881700b21bec030839104ea512a44bc4572606229243fc02311b5208e13a87ba82db018402c881510262044223843d086a208c3dc879f08fa1c0c1938275077e16640b64877a6aa24ca42ec059102e2044794447d80b24c9423e86c6900f1c0c363460b9c62132a0b6c60b02d90e460308059102e20442238435064e0c9438183908ca3016440b8811088e10d4362824f259e0c9c1c8c55d0ec505b61c8816d12b5182e40b88151026182c0b687d71bb6377c3708c748c17204c49f860b0dc2328c3ec8c728c1720544098e3d0fb23752303c059088e10d41958327005e0a1a12ac8171026095223bc20701691156187826e8893280c504873f13dd107e51b873d14610fe623987b882e705cc11a427b859609ea1edc47711a90c2e5ed807902750c0697d88ac80c304d403041cd92e64e42030c06103990706413827080c3018440b8059102a1be44738813088e10f418083db096a07045d582f10e722f5ca3241c180c2205c02c88150df2239c18083db096a0c2c37d828b09121aec79986a90ac2107c1fc844903820c1c2368e6b1d3e23b4008882a8383111c221843d086a4ecc74e8e67002211b447288e910764b7c9a5804b0996133c040862703820b1a224c3f91e66018440b8059102a1be424486fb05160c2c18088e707b612d420f86bb0d5215842238443087a10d449488b327650fe67998061102e016440a86f909121bec145830b0602239c1ed84b5083e1aec354856107f1107e45f852f1f323e0473c8eab002209bc44c8897107e4c4c96f804b058a0b24040816d09990fe67cc947511650f6e40a881700b21bec37c86bb0d6e12f415981608603205440b805900c21bec14586f911ce1aec79986a90ac20f6c1fc82b3263a12d420f937904de0c044498fc51ec622240118f04883f018440b8059102a1be437d83db07f21aec79986a911ce158498e830b088e110c21e84351f024ecc2978ec9061a22ca1fcc81710261aec35b8447088612f415a851f05da1ce21edc061175614cc28f846516d64b9a1a0c84111d90c2e4738fb286072a5c1624301902a205c02c86fb088e110c1338929056a4c74224406180b20c0c0de86c700c2239c7998fef1f3a1aec3548561087a10d418087270616341416083bf08a90c2e47380611e663fbc7f486bb0d52158440b88130616243c6a4885c86170c0c303830191ce0c0c0308f9d06023ccc7f78fdb0d76016440b88151026204435b87390596118424484c3061635047c28307058a229c970933708dd0c2e40b88130e724f0c97343019e66239c18180611fde3e747ed8fe90d761aa42b086b70a3e1184261931d1dc2112418688ca837b205c40986c510fe06f213dc4eb0e7109ae1c3828880c301840e6cf331f7d01864508060837b205c4098447087a0934362841e81370a7c6a040618c161aec35b8f330d52239c2b083db121e130c02c88151022026c7d080611a8221dc7668025037a2ba2030c90f00b22044354843518da017c03081bd039a029c43b826b05120e1c11c41cd902e20441a08bc5007610f421a8ecd263a035c403807307f20f0c22a41bd978a205c21e84350e7e1f5c53a894d039a387a04dc60b0d763ccc35488e70ac22f1435b83db121e130c1818059102a204404d8d4104f61f54574409b861a0c0418586bb1e661aa44738561178a00ec226870b1022017c03087d501362c94403858100f6147c07a81bd10a619444808500900f205440888070d6210f404d8e2d164a2db4121858101ea0e74307885500a614dc215818f07ba047c1018bc88c171aec79986a911ce15841ed890f0c16232e5798c6d102635544088d57145210f421a87d90fae34b46a781cd8786250c0e6800e8c171aec79986a911ce158430543db91ce1aec79986a90ac212246b0852f07b62174305c8b31f410f6e6b0852f0606113435d8f330d52239c2b080591ace3e8413d830d1dca00bc1428d631f420c041858e4f178a1c2c40a8811100e1adc221857d0e7e23cc716895112a625244a5860b119611dc9f48499125a00ec6c68c2127f6068c6838b6d07b60e745c94d678d763ccc35488e70ac2) (q (ReplayFast.packedGroup 6 0x4e6a7b7cf97092239a27b5c441088a0afc01482b69ecf14dc17f4f638d0210241104f5789d637627a8c38702ed3d26981888908b2049c12c490f824a048c4874f478d963cfe3e586fe9e6720f440e4e77892e123c73b4f2987460a1a793c3a7073e0a1a06dc2ed04c9036606c800301b53c4632e82029e1b12ac015848285f3018c034859310710bd617a843905f13c2e03480630c26164c21e4f058a724cca77cc3430b021de2277c57b0c96247a276c4ed09de247a779c39d0f893b9634a82389dc3009c0c04edd8a1a118276cc6190c221212766c5e9090d3b2635186af0acd3ae617582e5078d3ace17182e9078d3aae3828bea9d4f0d2c5b68dbb1649325e01786d5192d3a7e36786fc9d3b13d4266431980660e04144416d8daa00a414f813d01360c64131831f02da0142744c5891d0b1a142b44e81830a04ba73cc6cf050d39ae28982ed0141399e14f80290d9e3914131813d1c9f0a1c209839f00a138f6474846c82db00a40b683a904c505b6031882902d938d626284849c3f387c718ce310a6a14e49534e31a56614c49564e2d883a1a5411b4e2b8cb61fd270fd14b228614bc8a24e038c3e186c2314dff8d0610f4309861108c537de23284e708c2186434286570b0a10f263ac68318e937d63b887189bdb13cc22b4d5389e6354c22d4deb8cce080a6efc6630405376e24b845690eb21d447f4b25806e2c926ddc5910f25359e14f8d4e9ac700bc36a83210511358620188d69aaf4aa424892a09aab197c21e4d4f84c20f9c1314d4985420982696c037090d34ae34888049a0f21044714d058922115a678c1850099328e59486ea99331a1434585a699070aa46a04c758c2614ca636c535099d3086284849d0879305620a81750d1e08e25f4c6930d2a1db25f1c0df01ad2f261a683e1078d2e2e125824900522e2a5e2cf2d03ba3bca5d5c1dd1cb52e2e14f8062970b1b5c5ec4b6f877e073a5b6c5870eb20d2c3c94b6b891e1ba42368b29a6e224c2592c6db09052bce347823295d3009c40f4ab18c222a5e345843c940f103c34481cb046906de01181b692db01b407c88f1013e256e1f681fe92a7046c2f985a285bf0fdc1c5940683e319549c693e503e20eec16f41ed80fe07b24a6c50b1e4d25261f7872f0fe9250e31183b1034524fe49f807f010a2b6a49fcb8b01022ac2496c6130c4205f2494c623033d07e60fc814691470b5c71a8c99058905fe1f587f482f705ec002817e912b1b0c37d482f8a3e118240ac77d0d922044409c41b0ec52046364877d0ecd1afe32c865f0b4916f635681fb0b7a05340a483a927491a6e3be8734854f0a9c1be828680a30144740457980a234aa299c051105d11f6028857888970144753443d80a21afa1e3c05108950f161e2842d078d10d69a3931882c313ac29584e4826b228c617406183522ef202cc88904ad01460b0806100b220544098811087a10d402887b91f6e04d444a847d0d361e7c29987070b320efc7da8fbf0ee224fa487c96d08b123ce3748d350e31239e2868b209197281c501870f13d9056e430815a90f72f0c60f81a71b75205e5ba8be903562f8a35dc0f900c91ade0f8813b088f515c43e4161826a05820b2c3bb059105860b08267112905860b28160888701b4126800e82c305847da41659f66016440b88150d761adc2238443087a10d437d86f911964ecc43d82b302c9236e297939290f701847c4881700b2205437c84890df60a2c22384431ea20ad416984b510f63df2465c69b0a6522fe145826e9167329c00a92f6915301cc5c248a39bae069c5e948a18c5e0eec9ac489185ae182a443c2d310f713c443f485d8046115a41bc92712c21f12411c037050d1f5603781f501451ac60fa811502991aa649587188ca30bf46a0464d804a50aa303c2c900464d722fcc029001d114e10382c9012202d21e0cc0b17fa055c59743918fae30521b0c041119106f6298939282c31a6c0308161037a20544098fd1264a1e7c78685a9043b00846a5845882c306f436e8061102e204c35d86b70d62058434d85230976087438887131bfd087640b88131bd61c3c6f641618dba1aec35b821d037a205440987a106c2205c1c881610faa37fa0b0c1bd102a204c3d08061088e10f437083c119e2058464143c1902a204c3d08061088e10f438683c119d2058463c43c180c21aec358869b0a450e4640a88130faa380a1b0c0611022111c21e887b02c233ca13dc5d108dd095601b8484842b00d42fc8484837b04d436e848900b2205440887bb0f72225434d93252652114c326816d80520a7c034416184ba0bca030c8e702c201840b68fe881a3515c44240cb851e09ba030c1350196034442e816111ce01840b69466827b0a7c130406180c20bf440b8813037a22cc0de80cb00c2034417e813d05960b144569313099e189c1b08214827b06f406580d100c20bf402c8817102a204c408873909d6182c26588ff105a0b241d9813d04f60b4412a882304c104f60308447086a21741958161027a239c28f821508a6250c979427b82c204f42448eb30fc62ca212ac161027a12240308059102a20447b38823112106f606580d110ba058409e848900c20bf440a881311463e8423084eb16523ea441b86df0faa38aa068c8e70d761aa42b085630e0651c2065c161027a122403082fd102e) (ReplayFast.packedGroup 6 0x35e43d7833d0d021e643cd81351b9a195430481250fde03244b7807d00fe249c671887b0b021cb46e941df985a03a4211842507b2078c1ea81df07ba338c6bc8dd70e56374c15f824b162216041248b5d119218243078dcd0f362e5215fcce301d21c946bc824b162209245ae8a510882111401d803f008231cc6db825d28220afa1edc7ef0af60f6a1e8c3430b020f424aac6ab0866373c40249138e524b4a0a7c58112aa2f6a075c245048e30b40748c2b10da06a44ee8bfd067a19cc404824b157a19243f5823b04921e5c3cc814f18122fdc3048125072a03aa436cc2d18561fac074824b048a08ec1238249138a2abc5bb8bfd0cea0cf440492d30f2e1e640a78bb31742190c3048395024e03ae3178f090b621c14618891327be3a2c43688d501d6063a615c0e9185a091412381ab035a26e45fe87e506792f3e1228247179e069c6154d978d7a11143e58dcf0f252ff63558433100a1eac4034b95985a2e546ea4135985a09141238134972b09141238b94974f30b412282471b2e2ff40d48ba69ecf01c42734f458bde169a748c7031d213c962ab8fbe9de7092c122800b000e03523a9c6bd088a10cc3a987930d9e0c9a70cc3430eed373e381939a9b631c14618c0710a26139a074c0e9185b091412381d31e69302e123824b01de1ae435e82491f32009435d8063056612ea223c44701ed2f4e159826097a34c8426543b787320eda5e6c7cb0df12ea63e586fa96fb0a3c7a24b2d860a182a4abc535061a182a1c8c3910fbe1f6461843918722303248fc92712c23bca33dc86d10b619ea48ac8d527be16c2108c39d0c1e1f1a105c20b0b020d0c46b842b03c2079402994770276081c0c5420b86860844107820b0856014ca3b8b2c91a7091460682470812100419e87af1b2d20dea3b80530c1a20da316c399067e00fc21583b700a618b241bc0410afe19ee0c7862d83ba03da1dbc03f067e3d9c0c740ed8c1e3bca074c245048e092407483b70f5e1eb40bd80ed0c5a2cc433d81a7179a2ea40ac8f1a8cf70914124817b17fe30a40ab8f1a8c5b091412486b308761fd4125823b048e1af42228c0d1622375c5db8b5d1b9e365c405865507ba180c33d838f08021f2ca078dd30686160446b40ed8d5610cc40286b308761fd4122823b049218ac31688370fd6018440580ed0352255c1e08c0b0c061fb648f89190bb103b64058245049205ec125823b048e2ddc5578ba7176a054c1c784010c061764792891b122a1fb443688cd11a603b40c64837848a091c5be43b781d21acc21d87f5048a091c1db883716fb06b40d587df16f920de3558433100a092c1238ab5106e255c0d48aaf0b0215d45dc8755176120de3f5860f073a1acc21d87f500c2202c316862b047620da5ddc24b048a2af41a18c0e956b09141238c1103522eea030c245048e01824abc24b048a2af42c08575181e1d5460347eb848a091c1248b2b03522cba1dbc6b308761fd4125824504761af422282490fd6503c55a83b7181a2c446eb8b5d1baa374c40583dd073a183c1a1895710b621b45c9820d04122cb609d81dd03150ede125824504760edc1dc8b31034e30b46178ac31b6230aa55ac24b0476091c1248bb717a62f4455a8b2d179e0edc1dc8db190160e7430783431b61255e4b187c48fd71aac21980e9100a1acc21d87f5048a091c36e92e7076e0ee43f58957172b2f440d38c2c92af2cc4125823b048e20341ce860f0f8e255c4af89630432191c5c992ef1c324bcc0d3867f0cf6082c55a8bc7179a0ddc19a87610f6e2e52979c73b049609145618ef9066a30ac3ab8bf2a5df1cec125824525de069c5618ef90aea30ac3aa8c22a5df1cec1258247156a3be42ba8bcf0eaa2f1a3f5c3bb0d6610ec3fa8245048e4ba45e987eb1f454ba60d38655185d2cc6122824704922cc40d38b2c9c3320341ce860f1c314b9e39d824b048a08ec1238249181a2c446eb8bb716ba37544058655073a183c3e3895f12c2191c77c8dd30eaa371433f8575124d4b8e35e84450de6503a074c245048e0cf4359843b0fea4b7496980e8a5bb091412387e50fb204d2969c245048e1f5c030c061182504de09b819ea5a3045c08d800505521b3c14380690dfe0e8c494495b8cba256a967c2d104ad38d67f48e34a59b0c343a34ff58036008c2804ff38cba08027f8c069021d17162e285cb08793fbe28584e69cff50dc63a8e7e9fd70e1c6b14fe9890a16142434fe587ce0dba7f0c8390b1216543b44fdf87de0d141784fdb89ce160c2744ca98cb2149a445c497052632a4374892511151d463a885870f25341600b8d049faf14d49b74fd185ea28426ffc65908c6162c6ff40e7823a039a7e7c79f07561e9a7e4c50d09c5136e35286a7090e136c24044df89ba134426f8df69563160c35f85a7156216927e2c5b508c53efe38384e89f6f253434284e69f6b1af435985231f5d3ece16d88c09f5f092c123809e8d33091412480350d313ea61258245088a10cc06c80d5005e0c9a7a8c245049200cc08c8f509f4b122414586fe9f434dc42364f9d849609149b44f9984960914018855101a93e5631e8ec09ed700ac35c824b0d7a092425d8f6b00d53e4624480649f1b17bc2434f898bde11fa7c3d36704ad3e16146887e9f031f7438d4f7d848a092408d86989eef1f2c3d04f73800e))) (q (ReplayFast.packedGroup 6 0x1c42a1850709c923662f085a291a70bf413748c9956213a245ac02b0956121244dc511087921ee1a5832490db076c16580a290cb13ac42dc4891bb120de4048940876f090c1db45798d9a372a1fbc0290af107861fb81e0826b0e3409a44ef848613ba419c0231e9105b65c5816c85bf0f2c16f4819893630821eecdf709c903261ee80c887731b241dc426b868609aa0efc33703bd205e00d92ce902b142c7db4811849a3f423f7c11326791fae0088cbc83db194c0f641ef901607ba3bcc5811c311d4e3658bcc8ea31b2c5d441378c3a04da15dc7051fdd0ae615d843f057112c62588fc48e4b01c47e4471f80e239aa37dc70310210a9e36582a68d431c0c40a469f85ae0b1234ec6cd1c65068612481a08d2f195446c420b8066082a33dc0351ef919d603a8f988c5b1b34786462b883a3b9212ac6db04a9180e5c58e668aeb0ec4494453b8cca2522280c669106511ce1268c00885313ac2724425802e125c22c4423875a067a204c58902190f6e1f786610fe90f4612793b887731df437d4391891e217215fc539061e134a13cc431087e0e22135c58101e601e470c420b8db209aa0f8c34506490796176826083c30f2c1c5881883bf1d043bc41ada2b2458c297915c829f10fc21c836e826b101c301815704d203ae0c683790432218a074c6871009018636b8d2c807b09141238c2d00c20cf409a803d035a06ac07489b912a9018609a87e5007b03ac4068135185a03a4385824b048a08ec12387eb0c1e0e740ef81a90c922af44ee8955067a19cc01e80410afe07940f08927084a0cec4b787ef102e1cac030403d826a09141238c2d01d2077c0d489dd12aa0cf4339824b157a192407587eb0c1e203411d803d0af6247a01ec135185a077c0d482451806091c07489dd12aa0cf4339864901d61fac1ce860f101a1c2c35c86bd088a301401e814f089a078438f872900c21a7c36e84bb273a1e4a0f0c24504962af411d8c0f177616040f0414f848a091c61680e9026a077c0d489dd12aa0cf41258abd0c9203ac3f5839d0c1e110421d84450866053c604845d0c5e4b4c7e387230e5e30c440b807d1d45053e092818f0b664f7c432403d848a3014601824b157a183c40686b90d7a00ec01f803d17ba37640a780ed098a256422e93df181204942d941df985a04d43158135185a09141238b7704962abc3f580e9138a255419e84090cea03ac1ce860f101a08ec0ef80ed12c2258c4938b930af616045d78bb90e5a1ca45c841df848e092c5578c2d026a1fac0ef8041175a00fc5c0824516ee03a41a1833b066a2ee45c48b970dea1c840f841df848a091c61680e9138a255419e813516ee19d41258aaf01d61fac1ce860f101a1c2c11d820b04f22ee40ef842506762e24396872b175e0f6c03041df848e08ec3f5824b155e09145bb867504f22ee40ef857b12262eba13cc3430b02077a105cc2d0c5604d20f8c247026a30b40d489c50882111401d82bd04f21b1a0efc1df0d42216c07a414f848a092c55e823b0dba1bd40a741e5808215fc0f0c67b0d41053e0a78c0e81d704d461681e1035209140d58c1113ba03a4123895501d64b4c19e41e1826a30b443681e083c7007470041e1848a091c55a81ad16f5077e103820f28b6063209ac247026a2edc616824513a203a44aa87e3067904d661681df03c2078c1dc813483c7092c1228c2d03be069c56180e9048e203c4058bcf185e1ca43958c1f014a01fc72541e18496091461681df034e2b0c1a18bcf01d2091c19d88170e420cd45f989e70ea61b1a09ac245185a077c0d38b31048e04d430186090c1e30a46138b950f5a0cf43cb92dc826b091461681df034e2cc41238135071e0e741ca8bff172a2fec3d7833d0f324b7209ac24b048a30b40ef81a715860f3c59880e90e161ae411d82470d7a2064a03842b116a2414323938d28ee20dc60d81e30c5a079409a88d725d2194c0f0864f10f6063c6138729007611745e784c50dba0f4209acc2d03be069c1228bdf1836092c56180e90e161af4222869703e21ddc5e786f50f26082c09a83910eaa1d5c44d8c228417092c1228c2d03be069c56183cf166203a438582470e561ca440b8c1f00fa0b840f985011fea243a0f8c0a7048a30b40ef81a70d56091c35e84330e7614ec611856908e630a433c88050679079611d81df079e501c0f188190c8e515c1258245185a069c56180e90e161aac123843301e601f403f881710f61cbc3968135179e38641c8873b1009078e1258245185a077c0d38ac3079e03a438582470af6160443d8bcf0e521cb409a881700fa07c20efcc2d01d2092c122823b048e1af4222824914a230345ae8b1103be078c15f8b95101a183c4aa833d0812082c6e984230dba1e4c38181e51b8a1d4436341e5847630b41228c0d04962c441248b5d057e2e54406860f03c6077c12380e914a2255419e84090416374c340870b0aea02ac0f2833b19c61cac09a8655124e3c8a0f2c81911ae515c0f280f288472034385869f0f8e375c4b1872b17260cec67142bf985a234c0f181df04962c441248b5d048a303452880e90e1608ec1238955067a202415f8dd30686082c5c9869d0c1225c46e687ef0f2e375a15fc0e914a2365a0f1c1df04962c441248b5d048a303461680e90e1608ec1238429071e0e741ca8ba7172a) (q (ReplayFast.packedGroup 6 0x44449c2919c97ef00145fb9184a36b00145fb91b4a40b00145fb91b29b8f17bc45a44db8dae4f3c26d469d801a4f8226dc4db0dae1a74010875d874a1b5c002800d0bde1b1c243875d1b8e1d6c727c7cb0f71371e36b800517ee481a3aec0051b8e481234ec4db0042046c3858005001211342f793fb0eba121c95991cb244a14ac2ae942124fa45149c292568c5b18b43a7869c8b57391415082631c9e098226dc6d7279e508a253c579089a001426d811d001a0f1436385ef094e121c7f484dd0b4200f42d553f7a65e13c49fb5423874a509ca1140519e4e0142a13c6d700421c2c9fd80050012113495794272842495aa13c8bf24f950861509420a84b1efc3dc937f090d508e36b8021000a2fdc912542184c609846a78287050a3c9c1a282f708263ed475949498e0e2522a0cc00d0d8d1d7600686c70042001422685ef27f6121424392b3244a4ce42958b7f0eba1d6c8a2927d0f724e1430f9257013638d2a0ac185092e50ca6e3c4f11b8d50461ac87a6874b50441d25413a5be388aa08c6d7279f04749dac005001a1b1c1e285ef090a121c7f4854d09ba168401e86190b550e961d29367022e45fc36b811722d213c408e917725ca409c0a894112352466431783bb119e4f3c8568207276a4432a08c7710bde13c40028485090e122429584cb11ee23d4492893511e50e9636b93fb244a1b5c1d248bf860e308c40e82cb25b20fde45f8260874b4cbc99c8fb1001a1b1c01086dd000a11342f78485090e14ac93e940b25662dfc3ad91450f821ee49c283a50c3e495c1fb8e34a8170034363870b0e761c221fbc13d01360d141fb53fb89e200849cc53f7800a1b5c61a52d5a6ba4b529fac5ef00c14fce14793d096f70b4c6ca476188361d84695437b86f62dea80fc117203d4fbe08e9114a70b0c1442c52e5802e125c6ec4c01a6b60c349724719a70a1c6228cc51918014fb616982c4a7d70c3442c455b8ab6152421e53e78bea156c24353e3800a2fda9ecc497052637229e8c82708a916ae2dd843c892b12542d58458a79f133443a81b4a78310c41794c9585963252065c82701954ee6354845aa76b2dfc2ae85f518354ebe1868e60a75320143dd53a190e206d29ccc005186912a62f184a909094e562098324a7130c3416453838f7e4dfe20b8d2a894f129c9bdc5e309094de62498185052201329bbc6ad0d6a148c4b65375822e467a9b4c29104dd4d9e08b91a2a6c3046c8dd534f8236473a791c4f11e454cf608d91cca673046c8e553378a624dba999c1172349386e1478e1aa663047408d91b6a2d3046c08b9168a61b14c4986532f823a47e2477c4eb11e1126624c88ef12054cb63528238a40f04749035205823a48128bcc11d22f1459e08b811b22cd08469f48210a65723fc7765329908e223a993c82b11da3c128bcc11722f1406e00e901aa64b460486650a9803a42a298fc2d701114c6616b82c6a5eb006c16892f4a617046c85c53058d2608d2980c11d21814bf61478816a303006c00c91809f0f0a3c7c380ca9f6f3edc3e050a9804242a2979c4eb1c0146be27c8e00a16b42d400e8019235d42d6880802121694bbe031882900d14ba61a8940ea5cf13e444152d3822e4b4a96ed3a108d936de0048db709d14b4e910801f233d4b3e29c830f10b138360118e0c88a714e41868452a2bb1f343dc5159907a0132786c4911e192ee63f48bb8a037123c6ec4ff585a6223c4568c5598aa4c621c8c48f11da238c236816107213fbe1698fd1a6b622b469c4fc985a634e27e2c539116d3d9e3e186ea8a2300242888f670cba028a7dbc7f70e953e6607c80629efb03e404e4f49853e325a791c48f1e453ce61ac82589e4700846ec4f0d9e723412772c48f20a53a8e14580629cff489c148920a9cd7124400b88809ccf125c149887e9c9701940318489051621fa6e5c0f9000a372a719c49108d9386624988809bef10b42188dd585e6300a6e9c49317e9372e35d84238846019a6e2cc0500c536de0028d97801231ca354c6a911bd34b61698d1387763af265ec48f1e720e4265dc49112d131ce07c8c1b0d120352618d2f71975222e3b882d3111530be00a801f2051306e0028009183530b63b8871918574d6c49c4c29928a5012613c01f09260a4c6784c23860e3982610c28b192d307e6a58424983703e498e80d5083208d2214c52b08523762608c48f11124c0c49193190722303e38886e89813123c6a5839109d613942958880980b066c0cf862100cd300e04e80a10cce07fa600c52108792ffe3428f2097fb07d40a44bfb89e2406a5fbc4f118692fce1a8835701412f7e04e8d1301452f761f382f297b70ea430b93a4979f13c46ec4bbf89222fd25ddc247049602725dcc25b111b1c6c495888c97672efc0514ba98a322e9e08280a09743123c4404b97892237625cac40b078d226e283889a89b715342f484da972712940324b9184722dba54bc4e91fb62a5a5c0c029050d2dee152828696bb1a241194b31805202f2561c09f07da028255ac4190471051e1248247028d2ac626885a092e30f84052496f91c6116a4b1c41b1009109e213896285df0bbc17383c692b310948ac4955855201a24a4c54f09d239fc272494187764b52494c49108b1179601a84a70bca121248fc6570cbe139a489c48f08dd21064208932921f) (ReplayFast.packedGroup 6 0x39a49d98f6f1f091bee22682cb0d561af421987a91c9600ac0128f6b03e2158c37d94cb1fc63b6c4ab8f96a9971104122843b088a10cc12494cb1f4e4ecc7658f170a6a0c3c6998b4d02aa2fc2a65cfe71dd63b1ca64c3070a5e182a7f3c53112ae182c1828f8a8b9b0b2c7b28f9b0b9a008c7258029004a3e0c7e88ede9c97092c1248e4a8b9b3d942e683d11cf6113435c86bd097a3f64248887f05160a4c74f8fe68f53092c12480271c95173673d8f650882111415a8f831f0a122424b84911fce1ea47ec45c78b8e173421e54c7869a0af278fc0251e3d0a5e1d68296a98b123ca3647a98d9a1bf20bdc7a90c3a05eaa61c07501b9530630d85a2a97f14e43a5431785460c5c6a054bd9c56525c3fa54bb8b8605320a1c61d028552e623284baa96f09743d354b588621bc42c894b38f26373ca0754b187764772a57c6110cc210f2a56c06f00e218fa119c41502fa08ca9ebc67d10120d0c39e93d6a6fb4df4402490d875204fc0cf435f87160d7a45ec02702ed14fe0a08296862b14fc18a88bd121922ee18a88bb12f24e42a55c4690a7d3da6038800e9d6b10dc1df4e979d2e3da41688eb4a953093c1c454a787da0bc2a52c34d05e1070e1a782f0837f070c0df800e9d2f0b4c16b8e9693bb2774007547f812e51faa51c5010f4d528640287b8a93f0fac3cf4f1d869a3c72a4ec6db0135526e25084fca9330fa410154978b761692a28c3a328a152560118ba0a92710141105491803220725cac39f1729523e183826e863f0c7c18c47198e320b12a46c38700660a1aa28c61728a1522e25686fca913195c343843c8287050c0cf526f806605da930d26f24c213e486f54878bd6169aa39c91f28e5137ea4284df1e421192a42c65909a218faa41c5d126194c16069930501ad51f61e5947c840319a410054818cc607faa3fc667040151f61c988cc9067008441d828d10660132a3dc00528a6168a13bc7cb0db200bc13e82770f761d443ab841b06960caa099c185002604caa3ac5bf0b45232636088c909cd51ce3088a96a8e3195c3088683087951ae2c48482a8d31e7c1f5836ea8a7514c2315467801a168a387ca6f10221c3c5364d119a221e92a32c4f30999518e1279244a8c31bfc37c835527f1206e3d0879f0f7e0fa41cf881aa8b70efc20781d0a8b300342d2545598ea142423e84e8a8a7119463a85a4a89f0e8415a544d8d0a10f2a25c6c3074e0eac37f4d5588c611843088d54a8930b6c507528ba5160c3c92354459462282c3878a348bf3093c2fc544385a643c2a1fc305061e4a0a9f3c6d717d520de1b682628cf319e441b43f98da60fe28b9c07722e54de60099378a5cf007497353c5849e4f1204dc029013533c60098cf0972700ac5c9495580522552605c071181537fe6ff84648b7b045c2de40c9901603221bdc02706f50a2636c8288a30300c49f344a98dae12a2598c01d230115ce1278b3083bf15cc0ef48158e0a205235dc0250d75179636685e4921f1c1c48748b58d9a22d210ac6d7042950f607c802500cd50e60fa81ce816b02d431383b3040a0762098c85f026150ce2a794369ca316447284b818d9e0aa45c05431a5ee329aa17c2b304c5509e127946292eb15444ba47478e8e3c023bec77d0df150161d387a4927b501449e846c976700245d94f01a5c24b642368f0104dd5096103830f25b9508e2d487a69cf30a8473c54218e0a4a02a08c6110f7d0c761318265053a3aca144c383063a0a227cccc051f31502e91490cb1e8248929fdc7cb09c61e463a986ff0b1a1e429fbc7530dfe1e461aa8790a7c7007441545ab8d9e16aa9f0c7cb0f3d4e6e383939aa79f0acc0f2531ba636207279fc28b1e7d4ed6357896c976736c428982ed1766036a9ccc589270b0d4c08751738e0a45ca9c1c7cb22dd4cd63be86fc9e030a2c780520780d201941a982b6a40b16a4a0847478ede1d1a8dac2cb0e6946be4139334a33b209c6af519389e6438a8c4c2ed0a3223c28c2c207036945e600482ed03ca017c05051738a82153421e850f0c6a139a8b8cf670f4945be36b9424874b1b5c1d25167873e1e821d2c11d276a0e92888c34f17b90e9688883a524fa4cbc0118d2ca2231b5c27883a500464e62817c3bb26d5408634688049d1b3a3422c4f99800a3e620afc15f1049407e3e986f89e4f081c9d088249c434e0c3dc4bb986b22ee265cc01d26b521863e18cb882bf21840af4dc78f961eea6b3c7c10eb6121a04dcb8b013523ce3b888f29a0f1f2c3d243f9801a038c3a7875b0ea61f2c1fc4c358042125c14884251a0e33c25fbc01d235d1d7618382c50d3b34d4137462d8c5e13322bcc30709b74d740b244a78f9609941edc7a507b61e821d2c6d70e160e9434e80052222136c253811722fd026e6b3809b053e04f41438263068a104c79383c6874b136c08e8117074a2fdc8b991790af21cec3169021002e1d722bcc3a509b645e408e811722e61c2c00285792042005c9fb4bf789b6045c08d83a50e1600145fb916722de45c42788c35203e18b42bc4c35800a005c61a4bf789b6045c385940b17ee005c888902f1b8e18b408b90268c5b003431686c69b8f045c2268dc71c4140be00291890af240ba888c4db074a4cca5fbd40b09b6045c1d2870b000a00242269205236a2fdca1093e3232617bc2438b7f0a56)))) (q (q (ReplayFast.packedGroup 6 0x10cc34c85ef0712359a090c6d1027a3d4409085ef00c2168c3ad879b0f71048622286bd0542503c35985270d721aac12582470ac6130c23082bf0242157413a8565127e3ab47478ea90a622d8a2b2c24b048a2c4c60b80ab1bc9048612582471d0e3b9c49f886a81272bbc04980031ced024e22284330d561af460c85610aca0cac09086d909562e2c12686b91c8a130c3c986c71cee20140498461057e157476f8eeb17de21e22b2c12104960914017856501a9306609085ef00c21bec2558121006e1b6412686ab0d7a50ac5b78e8b0acd2d8e1228249183236740a98b62981739ec0c28f08857f0afc4338fc097e31b547414b4d85421b3c141412182422bbe73b84ab049a10ec22286fb00de373c17b47278012051a090ce77001212ac0a381208acb01cc37d430389d6234215fc8671f96124c73841e98882092c222824905160af47c881e8824339dc73282cb00061c9c0048245049204840bc82bf0ba23e0c7b88f8b1efe257460583028243092c12286ab0d7a15842228433064e036400187271d4639a40908565060a0c347c545658006092c1228249058a2d345778bf1114e4b842368471091201040aa80651cbd04862228433064e091c1248fe30aca3c1c5cd8b4d02424eba751cea31fb22fbc7f14ea38a6214e47f64e69888a10cc19386ab0d7a1584122824704923e6c7d38f971e2e3bdc2988c0b17362d345f8812102aa22da15fc245049205dc0bc83710ba239a47d382bf1f2d39a669c8d5fa5b6357a393c24b048a1aac35e8561088a10cc19380d91cd23b1a049c43b088a024c39382f69cd33bac7348eca9d171aac21d86b3088a3a0c17b94ad1ab539de5b786fa96f309141238b9b01522de2136c26d114d399637d8e651f7639dc2554e838e062faa73bc6d3049a10ec2228b6f00de201c17b4e659cca1bec5b780731da12dbe1228247087610cc08e8b6e9cd33aec18382c5114e4b64456824b04923394a478ea31cad399635586bd0e76029c2b38b850dae110421983891cb720142f787c09b5f189c6364c0b888210ec2228433061a0c3c9d947a98496091c004809e895712ac222843b05e2092c12387a9013d2fbe29785351db50c0618082c4965b0c147c347a980de1bee35586b30c7e356a255c47b088a10ec17982f10a3e024c39384eb05961ae412586bd04921bec73884ab0052019403182a907a212ea255cfc71f2612ac00380251ed600ac76a8fc11d223f9a255c44104961114124806500c6122415b84ab1f8206f49c98ed50a563e7237dc47b088a10ec17982f10a3e3d7400a847b059613ac21d844505e60bc428f8fc71f2620ac9ad88ff115a1bea291c53908e111ee22686bd0d660f0c292847b09a2356a23dc47b0a460f0c16584eb049609143d4800901aa04745548ecb1cae3b04a09821295533a8462b8e6c8f53148c21d844507860bdc39386b30d7a113429282f1028e1ea4165891d17dd1cbe0228aa888f7148c222843b07860bdc396872f0e4e13ac23d4957803a37622aec24b048a157223dc44508760bc422686b90d7a255c3a984bd08f62faa4abc44508760bc4596826306da255c2d487a91c012fbe5f78f8e92af00144ab8bea965b110422293c50579148e22683c30876111417b872f0e4e0bc427585230b9a2cb4702824b0492302ca5b806a981700ac35c86bd09762fac376879e965b0f0c21d844505ee0bc439386bd089a1ae4125824900ca018c15993e70975255e3cf87b10b451736010801d1d15148e222843b12ae0bc21e1c44d059613ac12384330126148c1768fb50b9a09345968c0b03e2356c1e181171b5e003a1e1c44d1f6a18f4219843b0786302c12686b904961af41248e65001e0194031811b056612ec1d28e5b1f453996219843b0786189c2208445004e396c7d193ab1e623b2c78b802126b63c9c49c8f809cb7313c0108e4ba6b622b472582131e59392e1098fd11f29313e2208245087611142198ebb1dea3bbc77883050776081c5f64b2d8a46024c5968c4f1ab700f421d8433077d313e17682cb089a3ed431e8f8f0f522fbe6898f34965b148c4abc117028f0db40a345cd8a46024c22682ed1f6a17349e248679cee39f42488fdc8f53005c0108e5a8b9b10ec21984d7077e00f22aecbef0aba2bac0578abe8abb092c12288668a47148c275843b088a0bcc28987270e5a1732291c44d0d7a1acc26385230e4e4f142ae46fb899a0b1c305c627076600f22aec6b30d7a113426385250126148c396872f0e4e0bb416584eb0866255c2ae81f10c1614ac37d8f4d1eaa2cb476246fb8596008c26588f511124c0c12d920508b5182e36887668abb1acc35e844d098e1494049852305da0b2c275824b048a15747ce80d901aa0bf4018860b1eaa3994a0982c48c17008c73087a88abb13ac35e86b3089a131c291852505da024c4ab82cb0a56157462782fd0c163d5437d87a8989f157429584eb049609140698025189e39947b084912725313e29584eb00462f424abc4c70d56092c12286bd088a10cc193895701a60364018856092af131c1658441088a255c37d82b5189d255e7aa8f6d12ae3b12627c6ab0d7a131c2b3844508660c9c220843b1ab63e9c73493b31d9614d4187828d189d356e6ad89571d063e2c65393431a71356e7758e571d8e0c1c6ad8ca68f53110421d84450866) (q (ReplayFast.packedGroup 6 0xf441588ed08820e2435c800b0e0e02c4123824b01de091435e844501a63a841968767129a1394a0784eb15764ff433a8e4b15523b2a35ccbad048a091c12489c31336054c4dc467584962f1403e8981130e09a44c2432d88ce14ac4188de908d906be37d81e9088210cc2ae83890876111419681af00ea0ef41938fa9007a137433a432d8d5610cc36b8e5a835f02c4123824b01de1114219832d03d222f4066843b077a3b447508f35035e07746278ef68ceb02c4125824501b201d465380d309a2001c55984608abb02c412786d90d8e092c123843b088a10cc1de803d0df603bc38284d70e0e137417b8b7706563a842ae8ed08b9b167423240cd819a11ee0588247049603bc04993f108f5136678485351e1d11ee058824b048e03bc37d42bda6263bb20a3c24d0da21b1c3838120819b3a840588019117a3bf2058cd5b1732356c26c8bbb0e0a02c436686c7019a136405886cd1ab6051c21d8433000e0ef424184d1007903366ad81471776144c058886710ca3eaa058cd5b028e2eec28984d91f560334758801d0162357c244872681633eac5d6847b1ab6136433a80cd1dc6051c5dd85131d6200744109397040e1ae412582450d7a09242628e7d01c22afc54c80b1008a14ac55c8b250579033623d8d5b028e2eec28984d90cea3eac27592e5019a12243938e531cae00740d78bab09b2033424485cd0e4f092c12489668b9b3eac0a384eb25ca356c5dd8513048e0924729801d1c0216a49e540cd89b2173401580cc8b9b3eac0a384eb25ca356c5dd851312ae394a066cd5b1776051c2898fab09d603342e68dd8819b356c0a38bbb0a263eac2758dd90046007474c8727049a033223dc4d90496092423d8e63005601947d58d5b028e2eec289885b1d2511ee6ad84d90cea3b040a38bbb0a263a4c2758c571b3a3bc46ad81471776144c7498fab08f611cc79582d11e61367626c8fab175a051c27592e51e861b346ad86751d822eec2898e9301c21c141258249030a25ec3634bbb9ab6051c7d5847b0d7a1acc5dd44d99ab6051c7d5847b0d7a1acc26c8bbb8a5201c45dd486b830a374442f812e89b313647d6485b803a219226ccf3509b221ac6ad81470a26219c7d584eb049609246ce800710b521ae6ad8f3509b21c1435c84410d7a111425e86cb01c61f2c4354d9d9ab6359e38280e290cf051c7d5847b0046007400b8e9917a6394a26ccd5b028e144c7d5847b09b2008c00e85cd08e63a6226cc1471f5613ac41588e3110637647d5882110de051c27588671c0216a435e86b90976359c6ad8147175a169431384d909a23e74771918507763e7a6b3c24b049200140324d5f9f563d5c0a34d5b8df61acc35e81470a4a091c1258fab08f64fc2653c24b048a00940694c1d822e17e20d7cbad104a21c40d7460b82b209ca0d7c207035e182c0d84c198c5e4c8a60bc62f1e4d2ed627984cd27c623fa5bbc0751f512cae057936c961713cc5e84aef8496091412480af015a2a623d4c703273906c610381b08b3f16a49834147887610cc1df803d0c4e1aac12282470d66167c0a381cf15de52b40498ea10f523eac7d884f326451ea600e801b00323d742398f02828f051c37d8fab1d4201c458541478b3e10ec21983bf007a189c7d58f8f1e6a00741dd935b26c622b477e8213028e0b447ac459f8f523a8408b843b08660efc01e859f023a2eb4122824704923bf47c78f3503ba0eec5958b7702aa2ed25d6c1e91e352e6e1828a0a97330474577485b90b601925c5c2d105892c2e5858fae96f31b5c7c64b758126098245ec11711792d8e03e8b9a95df09141238aee961711ec5dd4aef8c7a01dc0e8476b8912118a10dc76b04352b7e4478ca6857b110412584450492259c15e4abb8496092425a806495671ae435e80e309852ab6799804a927f202446b42c38be6169a136c2d1051a09b416141e983d2356a44ecf3d1e0e0774754455d84960914123855d113a19ec659807d173119ee05480ad18391596010882a8957357c9b543c3804609620f4c627048a09240f481190c7a3ec449f8b6f1da2000c0bc85d10cf64c347d641e9887610cc1de8f8f03d23a8433d8fad02363cd435c824b048e1af41dd83c31f5600742b28e6d097a12445858bad00fa344a1e1cf350c4e22f49b28efc83d319ec7d6811b0c4e12ac7ac83c3117a2ab477e80131cda2e2c0f48f7487873eac5598093078601c47d74ab38cf63eb408d8627048a09245dd800300e201b40bc8fb129063b42255c67b1f5a1594736801504a2189c5568fab09223d5c1258247014a027c03884aa955b092c12380ef01263ec45dd933700da3b422b2c11b048a09242b2493f80e62dba45ec24704924f1a448c50b08c121e612793ba83d3092c1228249004e22f40bc806306e2174415981e890d74fe437f4699893e118a2b2c5f3004e05e2090c1211ced0afe27a83051121048612686b308761b4474187f50d7a024c12582470df64fc4363807304c2099400480030d560914222843304920efc01e8121064a0afc2b1869902f2159234cc5990f3e1eb497187688acb110421983890da2168c3cd87be8abb092c122855d0aca1a640428abb015e2b5234cc24b048a091c55680af155515961228247010202ac03f8b748abb157403f8b788abb092c1238adf010a2aca15fc6d10882) (ReplayFast.packedGroup 6 0x22c25e2cc9b0c96322a5ddc24d027e0dba4a4c00d00160f14206894890f721ec3b14b93801a2e4a5d6c6190b452eae25182469733170c2d14b958b6e168a5c9c6192805151e2a3824696ef147c2324b75801a168c34185a496df003400386c30bd2121c34285a696c70b4400d8e608def1bdc15c4b2b860a0c1c1354b25849a093c15c80c90016016c1d68197056e091c1a685830141266e095812713352bbe2c4809e957f09341d4946895770034003800b14a206a44ee4ab38d86162c2c686f89557280c50286df13ed2aa61a693f8846708cc11b4a8d87ca0efa540c24d296121ce005824d05ea0f844394a718eaa34aa4e9c5cb08c9274638582db09ea2042488c62f07762942481c02325d521ce04f834f05e51cae456887303651afe12683e105e11abe1d6800b0146027c1a6805b27f1032600680c90cb619842d2466b87de0934395835105e519a600586c50e6e028c87d46678ce219062b784c90a7907ee1278345064d032606485bb0f4d032600686bf0c82032433481fb14361f74506465da54613cc9584635877643020fdc6690d8a03243208737001619740518aab0cd6119433389d314de295c04290fb0d4618d49e681fa8d47093435182d321d213c487646a3a19a13c486841fb849a07ec85e46678cd2199c3ee8a488ccf1c4c55586410cba002c06480a30d8a1cdc335866908ca199c35189c48ccf43ec54c86350cce0eec94046a3810a43ea34bca490fb229c2334c6410cba2aac335863307891976555865d28b1199e12681fb23bd190632d8aa88b6705a40b587be83f707ec16d82d123e107ee86382d3217d04ee03e807f1421032612680c90cca19a43f88aba81932aac064800d1d7d0326064813b0cce19644e8413b849a0f9c555879f07560dbc08f8aef0c82003400586c508ca04ec0fd8ab3013e05244e689c90e161cc434b85b3138d032612683e715561e7c1d5836f023e2bbc320800d00161b140ed814901922a345408659281a29bc09d8ab3013e1c2c398869714ca16ce302844f07ae16cc48889028d2f1abc356805d0de2131209dc6c5049a2afc17a40c983b62bbc1f386a3001a002c12680c90d2e1c2c43e82f517ba515c5598431069e0d141a88659132a28bc544813b077e029c05481d7046e279a577c3e700f6093417a82f106a21fc43628731001a1afa55fc73106a20bc255dc2f51567002c126809f2222028a555c65715530034a4b4a99849a2a64168929509e64a2254cd23309e648f254bc24d029d2066003881893870d0c07a49b98752066a2e0c1170b8200f20e4c033049e0e1c2f981810392169a4b5c6db00c23fa44b3c685048d255e34286570b6a11f4123824b1b2506c600c81dd0361024e0bc81810c3a024a4aac02d044a05e24a4c1d107c60efa2f2c6cd006a2f6406385f10bca1a144338fe90c66091a464c113032205e2152c2a3054a091245ec66907e207fa44ec4ad08c1226e34584610b061c9a433c5a317fe169a432c5bf0079216e9a482c690331b0c252946b172500f601e85a2902b4d4c13747eb94b61b1a396c017197500f601e945280a300f40284727807a35522e3c03d0b8d1bee01e94ae8d7b00f4a3946b9807a2a5a359c03d28f51aae01e88c889bf00f426f45c5807a52222d5c03d28e1157601e8b9482f700f40bd455b807a515218ec03d063914ce01e91888a3300f428c452d807a16aa26cc03d22e511f601e855a88f700f444d444b807a2522177c03d05dd111601e85c4888300f4759443d807a3ae2219c03d1e150f7601e8c74878f00f46ff4309807a2f2217fc03d10310b5601e83dc859b00f429942c5807a11f2125c03d0895092601e9428848f00f421e4245807a0f1a11dc48f26ad058e24d850308c104de5c0895502c60e8c09b41d380ea3c920c4c80908060bfa0c3c26104c61184231872d0f361c020a3c8f925be14e418692cd058a1dbc8da412180ea2052066c03d0dae195c2f78fe9289a121a058c17901270e8c0d1403d88f602c412382490aba00249e3803d0aba01cc03b80931d4203340588bad0496092426c81211f363b7c0a38fd912d639ec60580e1153a2074168883d1eca011c1458b74828f00f42ae807700e613640908edf1f361acc22086bd0a4e002c75080cd0d56091c222843308ce20842b193971b9e0cac7f68ea3061a4ebc5b180b28243048401e855d00e63b2c066882b11fe1acc22086bd00ee149c00584eb099614d42988fa70f523e5a090c0cd007a1574039882b11fe4d6c45680b1088201dc0498ea109d6092c122824704921334265862703a60ecc16382c905aa0b4416681871d8a09945ba83590516051c72b896b17de04847754147819a207441e882510be3a845d68185028e01f402341878ce202c45d6824b048a08ec12382490a5a14c418480af015a2bbc5558187030a062432488d71c9a25ac72444d98d66110435e803d0aba01dc2938073001613ac0668f091d7620ac47f84cb0a6213643d48f068ceb4ca43f5455d96de00f2220d2ff016110ee41588ff1656133a1dec24f100d07a629884ca835f14bc4704147819a3a045d640ef90e206ca01ec0b103d211041258247086615741c486fb01de22f40d786d1028e1c1c3638f730d7200f444e832d8bde50ca01ec44508660cb4192803c865b155c779403d83d2033421d8433077a))) (q (ReplayFast.packedGroup 6 0x94ca3e8e971ea501fe404807f171e338c6648c431a0608fc1fe867d039a51f203fc67300fe1ed43f28ad919ba333461c8caf015a100c13488ba80ff19cc40487e519c22b646618b8919be17f42bd83cf00fe04ac49b40e581ca1ed42d042c1858243b2458c39304a604ac03e88b0973f04ac1c98bc88583441c16990d081cb0a0c1df8c65014a2e7c6cc8da51b5a335c6d38d290582039426490ec973f02945cf8c8f188a31dc62c80e50582439a5cfc0a50c9e2e7c6e08cff1a9a0b041299216973f0e2c0728b9f04d2436a5cfccbf173e3564129812b116131960528c651b1236446b98d211b1a039413484c921bd32767ae86450c9632727aecc8d0c8632227acc6650e461fd27abc6130b1617ac9f08665048d3d5630986150ef93d4628182469e9b41ac226904928c6093c83782b9097e0a3c7a1c48f13ed2536342868901b914a638285288243048403a84450a8a253279fc7bf0f7610448104f3d8bd216e4123495b813e256c0504f358b16149a766c6d71d993ad62178eb49e6316142c980d49e5b123c77189129e5715142724f2780ea138a792c63705993c6e31c948680933ccc0244f1582fa250c3df45599ece1efa2a3c5590a8d3c2e3658f3e975b353c17b4341868238ca5ccc5dd048d023e004847306da170c047814c84772e6400b8f0b0006002400e852d049e11347ff9077017a2eb40388f15208641cc83a862f04752e6601180171e1639dc038905100de40fc036900b00123c1c78d904f17321744317930c9e373c2c0048f1b1e0d2eb636d85ef04aa2eb471a4f1b8bde2e6276aced517313c2e7858f17802e008c8254289805e0a2278ac24f202200bc976423b8a6208ea579caf30b4d3c3e5a6840b082a073a15dc2bb0832073a785cf07022e3c2c019836d0b861e941d8814a9e173c1c08b824f001d24f629c893c9e1314bc27893929e0f005c01090269e07163c39a44c18e0613026f0c06d1bc113067a0851305da1c7c2ab84c10e693bf677e8021003a005c7fb4efd9dfa40a400890ae9dfb006400990009df314e49f5475f8ebe31b277bc6b527b90236154808c92af1a2478a455d8dae17bc2d384478b460fee2438fe90d0a195c76c824686730ce41e9842a81a303cc06883fa86770cec32a844687bf0f7c2ae47278d0a160c12346998d161c9a24fc49f0d9a17bc242847f000a1a644ab85a69d73186ca084e4f8d96393a2fcc48925a104de2498cf0816f11744b6408d8d9e350401484b51c522c8409b80670b1e17e405b808d1d713bd6216843906493bce27c82d70e351dae132826106b20a2c0998cf10b521daa778c5a50b4618c4777c5df048d3bae6ca827f8a7222ba13ec347056a10bc192405184fa09fc02848238db6208a2e3c37d070611021bfc7cf06fe1efa1c0c46108c6160c2e3431986320e0420c926e9dcf12dc032440f83a2103c0eb4ee58c4e4c1a771c5d11d2a1162713c6271c4d167e2d186270b3d3b7e01a84829db713c40de43c3851e0f0a0b0d37126be11b40b084569dab2f6c0a44ed18c2e0522765c0ff01a93b1e2438fe904913a8620e8ea09d8b05a411c444783e601f42234e8f86aa1bcca594cfd83724e8a1bcc38d04d20de22bec57f178115c62b88e8e880b15fc2be8add06ae33f2111c3ad0569044e08992f883bf077c057840504453b06020838f0c1a063275fc6b50c2a09542b44ebb885a10e41954eb986920432759c6850acd3ac63988fdf0e69251e7b189471df13ab677c8079138536ee2e18e168deb0d5437a8dba9d53181422785ae846f08dc574862a872f0e5c3e34bcba73620123e9c7d3048d0fee1fd8220978302a419a80f48c9f193c5e58bc10c862f0a5e5c6450c962f2a327c64f0ca619247074ea382a60e3c0c647ed8cde1fb21d8c3b10c464e92207c40f04713a8634a823480af015c9d34e998cbe3a4e2c5824692e30f8c4b84e8f8cee52aa4e1c58113853a2e7478e8b25220b6c8754e8fa472433c16b921a9d170b4c1689104872b185c1234361824e15fc1ca83609d0f094c740d4071cff4f9417042bb87be1034122405188260142125c94d0576092c4484e7d8b6a091a624c2d718920b1e3ef82c69cf714bc18393588d6716fc3594e77802e00747fd4e718d924cd26c9c61f0b0a091a605cc0b1b2625ea736ca2914ea1cfc53d4bd997b2269a111c947044539a600380630b2601a2732c6c30f021bf2731d27505264852730c6c50d861e043b34e5f9302001c03189fb133e27cc006800b02ee275406a81530156402272dc4910926475272bc5890b0a394e4c08e4d808227da725c9f91406260400586c5014227b439a80810e22401a724c24f049a40f4818828f206537fe14991c29bd316643d34de594ba164c4c74d9d9cfe0a3414992589b27010c4d44d5fa2f60a448c346978d2e29ba6adc28f20a12f761268bdc9aaf41c424790729aab0a3c82d848f20b9329e147902498eb413c772904c97bb2f748254c4f93f627dc23489fe981700fc022898a86bf0f2c1af4a5f8c12183452f4bdd849e2f725ffcd5717df124c24b929c97bb41641479076947f27cc0228a3c93cb00547c349db942611a450a49cf939e28fc0a989e4939f05540ab89da9397474c8ec84972075271e4e389cf08d2272a4e6c127024627325ecc99f04d2268a1e7c3cf07b20f546614bc984a6) (q (ReplayFast.packedGroup 6 0x31842ff880904860e2c1e988d70cf232743a18685192104b62278157039a04b20c4c189188d07364048f7b1f863f347ea8c4518b22b4c187849301023b5c73988f11d49062620183ff18b1055e11e82431fa62ae45628ad30e861a4c566412d889e181432585770cda23549ef85ac824f19b463c8c891596317c6268c8f18d2322c61e8605048615fc1c583d307fe202446b8679193a1d0c3428c8681b319b412f84390662049c096838d02ae06244048403039a33a456e8cf9080a32cc302824304d2079c3218cfb0d121a1406c867b19ea11a489541e7924e231c1ba41cd88062024336864b039a2b6c6778cb1048615ec2fe941b124e1d0c4638ceb06f21a4c0ac8be4839b192c1c686050aee113c0e68ea9124e04d446b811f03ce231c03d8575040605441bc8b86839b090c7bc826915a906261c68d0f197e33cc67f8ae3199617f41ff82690aee113c3258243039a3dec2d7835b11ad055e336818902ae37bc6a681f31b11055e1c68219089e08fc1298d2116020ffc1348f7b02ad08fe2278577039a3d7c7ad8269026a020457a42198c960e3458d8d831bfa3514121857b07a6094c2fe83ff04d23d3c46b4189871a19b4404840303120864325823f15d62be458c826907a6094c2fe920d1e96235ca0384f71cfd08fe325838d0c0a15dc227823f15ca09a40e68f79026a0b6446b423f87a6094c655421996262bec57681f384a609a40e64189880620241c6866d0486055c0f9857f0086062468d8269039a08fc1ec82d9079a0b3c5d180f71aea214445c821906260de405380a902a233f45fc423f8afe1814121866d0856235c02986430afa361c3448bf88313090c1c683d304a606249de835c83e70e346bd8d3b07a6094c13481892422483444f92e50529055e121864b0af6020409a81570bfa36041e98e8682af02042bd82431242249ca2b8905067203cc27f8d19014e02b4263832f1af904d63258605026904b60968af71ae633046b68d711ad6090c404864b0aee02042fe8135924224141eb412d872604d466a8cd1199e335c56b8cad0bfa192c2bb80431012090c20384ef1242506c75488d7113e515c096835b052a46bc07a413587260f4c1298157101204d46928d2315ce192c2bb844f0c0a090c46b87f92469055e5848da11b4a15fc021808107ae3cbc07b41359012101c09a8b03160a18143258577089e32aa09ac4071012090c466940712e64f949c882dd05c20c1c04081cd1b35049e0938da919a6368c6938b071ade20241e982530102101c12183931d01049e12f838d026a049c6638d851b1e347457e85770102100c134804301ee214410c8374824f04d41c6866d02ae34246868cf7196e2b842ff8809080615dc13482430086049c0f983cb06ea337c4638053124e019c5e08645004e2f9c5038d0a83e7100c404866d11ae19e432287431a161a14680415787a6094c0e682691ab2055c57841cda41a4844247920e82af100c404838d0486010c0c49407113e4f9414a82e104d202046a34135871a33b46fd8de7162e35fc1e98809080602041218e8681d701ac0f980eb039a055c093813516c9055e6698d9f1ade094c63a4135824e37ec6fc81351a7d049e63a8d5520c209a465b82531a3903ae11f83cf07aa00fc0758c751aaa41848408269089e32cc1298d1a81d700fc30480eb1a3232c46a2812707a6202420183b681d70e641ff826901d6416c830905d02ae1b9c594891287ab0e6412083d515b62bac57c8b1b16320f4c1ff8157031223141bc43d5808a31d46aa9061210209a42278aec879f0f3c56b8af71606094c0228c74879f182401f83cf1ad6333c6918da1024e0f4c2038809076d0f3e63a8d552102113c6b6825319a108fe11f8b47169e2d545518b4316ae2d4c5ac84070726192c2bb824307a617f449f423f847e2a745508a9f154a2a9c1298269089e483211fc38d048608fc5a88b4916ce2da45a28b6107fe17f440483d30c960d862bd88d6847f010c63a8d5520c24204134844f169507ce0f9823f16662d0459b8b35167e2cec59c8a9b07a62024201838b0bfa192c2bb824311ad08fe30483cf047e30dc6348c5b18ce02041b043cf8c1209045638acb15a62b24093864b0aee113c40485ae847f0e3c3048241079e15fc11f8157194231045e28c631012100c1e988d6879f0e3c30482411876317463c8c8507a6192c2bd88091ac108fe2bf80411d82218c434821928ae03dc11f8c450102323a11fc38f08060dda0f9cc3f193631ac64f8b3d18fa2b3c630815704820e3c76083d30a6e06220e6c1cd0e5e2c5a0e6c043007e2d92095c28d051e41ba072c0a51cc64192052c28d051e425a03fc7990f2e52cc74786c708620cc421c835106960d5c38e8f5904be1e342808e2b0e761d349cd874f01ca202403f80a5196633145c68c3d19ea101c11f83d507264f52052c64f02560efc3f280a48257193c5e18d87191a383c4588b1e814b35d46378db9175e22c4586407f814a193c12f83bf00fe04ac0e684c90fca2c3c6bb8dc317620f3c63841cd8582021404087e5155d04ae339812b07fa101c698412b90121fec4bb81cd271a2edc6bc8dcd162204ac0f9467396462f1c6c58c931c3a0f3e0408b9e839b25e4a2b89730ade19cc0e68b8315a20f3c62946738ade2e9457f8d1f079f021405680f2839b) (ReplayFast.packedGroup 6 0x1fb2091c99b02462692551cc0b130239344cf4aa1849e09345ff8d9d13ed2a7e18289ee939b16dc12347118e2227e24cdc99b139a26b254ecffd1bc63fea096c785069604b254dc4150f81029607280a5242a0a449204a93849a10b49e04085849a435c87882d3221501f603e80851421298e29888809473001c2c280650d8a1cd400580a1049e093415c897d181628e44de4a158d86001c7f486a7040a093c00586c5049a1cec3b287630a96150c17e84190a56160c2c28589064a07c411c80a10e6a0d1c37e80670f8205a44be8c0b137a285451cd053200a274484a4a1598161b1439a8461049e093450a85af14c125f600385850b12019c4be899e942b002c05086c5049a1b0c371898b0fd6283c74592dd12ed1cfe5338a610e7e2892503c24f083236f24f3c9e715221b8c53149e78dc21b9453049c98d861ee24dec24f049a423c6ad905e814b093c1269055014a41924bec5831cae392a388ca030e2227b2042c07d010a26f2389d15f22a613cc851407d92fa01f4389497d92fa02044e449c7865e387c53a496789220a349344713810a2632386c7130e1904ee127824d21c643541469006810b04ec04289828433285410c8a128f13093417a878914f11ade09d86b686770cec4c6490b849e09341a9805b05690866507867704311e2e12689bd138e3a2a3c4c24d150a286c4858a6486ff1b0c1bf412d801616542c3800701ae16342c884610d8a13943618fe917e60d443c483550f1624fc46a89e7025a283c3f58a5d12ce2892096c24f0d8a0934021863b039a35540968f4d01ca422484a9061211e0b6c27c94c893cf09344ff89ed13f6242c4fb4993849e0d2c193497f81ae18aa4bcc07b04d525de040871104d525ce003824f049a25ca2b8c9fb0ae227da4b9c3ad00ca0ae2386ca190e1a286a060c5950181259e04080ad0d46428a49fc24d1326260c4c7898b121711a474548bb8f021b0c9c786f9068e161473040c18d8a1b0c2c4864501821d9a322c24f0d8a1b0c2c488bb0ecd14f6a2b890b0c8e03cc29e84f50ef1190632086451ab924de2a5800700161b1436180d70b2a1d9a080c54b000e002c18d810101ad249e3c0824f049a1b0c9c786f9096e0ad2490c007049e002c1268347056a3b2c1924905920a2764056897e920b02bc055898491af060c4cf46f38f9e093c12686f288eb16543e78007049e093446a847503cd1bce37981e691ab001c2ca859100cd2336003800b01a6162406e46498c9219144e448c79036073a462c6c50b06161c39848bb86920c9245cc49113ed22c63d28199157d227e003824f00160c9c194834901a92246003824f049a481a435c24f1c92224443545778aee273c4ce4891851a37fa0aac9d902aa268a435c24f049a39248dc829123791e3630c87a48327064c30e878c825704ac8248291243921a636186ff0b222252417c24f049a1fec182830d1cc51fee127824d0ff60a441499116901b0c1418692748ff7093c1269121051a44ba3f2c7fb049e1f9489347fb849e0c14186925c8ff3518ca1f91348fcb0c1c8a547b3849a0fa473a836e8f631b0c3df47ab82821e9a3a1c0070d86121430f87428f1b2afc3d247438192001c3618fe912ce121a397c24f0a861514194407f8f9601fa395c28d22651bde127824d0ded1c4e388871315251c762c480668e2b39b420fc41f0e861d0454a467ba2ca429427c91548cf3152c12346738d8a093427c86a3025a010c4c141a7957606ac0d389e6867729bc508833b1391193e407880d152118ee126824f039a18ec149828d24c518ee127824d0b5e4202304c0c903e516be6aa8c7483bf19fc0ef45ad883a03722bed00d20320a3c805423f981639220abc157047e357a2bdc0a922c515de10285d1139e05644d341278d02049a10cc2430bfe086227fc6590d06091a27dc61f097513de02284ef83124204147905a831751e40c54405a7c21c543a944038dae3e221ffc38306fa09121ecc005002e12444158bf511c63b8a1eac03116f10f3e84d82d722450f2e29a8e0918d90ede2f7854d0a821b5c1238d930c3612140028ef08287084c1dd872a80d72c8471484b517a650bc159809900d60ea40a143af861a24f21ccc82f0a3e45e210bc071049a07945d982170e3d0e4e3138fd686f31244297888086eb0db40a64361804a01b407c930486bb123c6e4435b802621aa19cc0370db60a12189c63b0e49061e15984b5030d0b860fa93f085bb18f403b84e30a9a15042d285a7081e1844331824685b3523c96d933a828f14e438288910a1612240a38e3c859f4d6c7fa4295914e135412fc7e10e95094e0048864847f0a341499194824b192c09242198afe2352092c577089e13ea03fc07f01b3036406486150f2e2dd412341238246049451c41838306394c72f41f38f9a091a0f3c355056d03663cb946680ff036403f41cd831231d424b8491246d06268269231052248320abd02d194e408a096cffb200a4004147848f1ffa0f4480141278aee192c75440eb875e099415b40d98f861dbc3d587b10da21b6436b87b30f261e34198835106960d5c1aa870b0e521e6412f87cd0f2e1fc4a5c8465048e19b407580d9024e06240968c3b18ba31f46428c6718fe2b241c583d30c9620242fe824306c104b60c481270cda15dc0968c3f193631ac64f8c51159e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2e1689347105a3152090c50b0242119242ec2d109e621745c54bb99a0e2ee49f0485d803622b4452884726be2224043885d0086095a5b9c10d02220094034491f923e1864123496b806e25aa12cc25916e634da3a6c2930926328c69b4145828a377a2acc5d10ab117162d185a70d96038c72780e90f9616dc3a685c5096e1be2620c031285530fe29c8ab7271130f6a3a93ad18771744313930c987316943139464986f0b44a184c2d904220ac9a58c1f91c63ba25fcc2db288519be30e866e97ab185c27f45298cbe2f5422e852909d12fce2c784fe97df27bc00742218cfe088204cc0991c6d2cce4cf938716652f9e03980dc84eb0e8413a470389d630b233ac4f905b619d47d9469b8e061a6a5f2c06f28712f26182931a8607027404f82cb0605230e29a830d26b1057e0af882b11da11c405788c28e330b5c38c4bc789ea077400c931e978b3f6c273850f048d2f0e2aa8246978312247034bb78b6e177c2d04bb18bde4e0a5d7c005173600242418ecd05fe091ca0684e2974b0eec8c24ba38522523a059cb970335024604880b2973f005400d8ffe973712749bd4b97875a3ca25c7cb2300cd2e3629589b6970f312c9f64b8386e23eda573cb8315ce44a25c1d28b060a0c349334b799daa05325b8c631048d2da627892eb08ae2d9e2d48489080903a63e58e4f0f7e105c0744b658f064e3a5b0c6190b8905ce20a81728c031964300863e96b318d48734b5788721bc4a594275868e09d415a4349868a0d246014a45870e29124b5c6571db225aa5aac7cb0d961d4437f859109792d4e76387c08fdb13cc97242598526005412c42bb88620aea11bc41d046d17f62fe87ec96a3090c9eb45c98b92344251cc58514712bd61978af492fb161c4be42dd823a0b72072c25101c92d3e30f8ebe9697005c5cb475f8a6a1d7a493cbef1aad22ee45d89268bcb046c2f2496b806e25aa0e4c11503912d2600e8d5289bf1a1426f416d9e9205b2587c11f161d2d1e3648f54968b10547624955804639da08cc11912a9232601388c88efb1b243be4b438d0a521224ac02109292d061f28e2a8e4f19643934b3f8c323a6259ec6cf19050c7e36a831e96771b5c8c044a9805612a259bc017183d0a0e3e5879f07d6341a13bc6cb050e09dc1414b358f7e1a343dd4b29823205e239bc51f05da1cdc06d4b2385ea0d34705405f8b26017c9c243399d4e0ce2586c3050a6209bc9cf84ca8e6f098423284610f3a1ce439b87030de929a61228441055a0982024c021030a0122521d35104dd27862c9810a936f0014004832101b926ae342811d2909267620c841302ed049e586899d135226b45b889b7024e26aa4b3c38f073a290a0e6c24f049a18ec4b381cc815729a44f080ab13192c7e4eb8a130156260a160c6c5001613941268e8b0d460b042988a689637068c5dd8b1982821e9258bca9902750f3e1e78b1305a6428a56ac24f049a27b45078ad50ff616ba48bc00b014227bc5058a27122e261257fcafb049e0c1493b927124da0b4c2988a1295f72694127824d15f5274617e87f913a22bfc5898a110e2613d427c914e96270b4416d913e93a345948b089d113352c46921923d0a5e48e2587c01f00424c92586c23d04822672584c19104052c1e3088ed0914713e445143d394160f4c50f4b05800e019c46a8b0381fe191251cc5890b06161c51c4b01849e03141944aff849e269484e8307213d2bf6127824d068e0ad4217832695f7487c182921495f30b6c168929a8867282c4c28081144d0e5603384330b120e5257bc5951e052b9e57391548ff3093c12687f9224920364d2880d25312bd670f87e514512bc62d5879e95db269405289fb015e2752575c24f049a1b0c15c8aa90f9e1be2573c307226d2b96127912b060e44e2571ca610e822972570c24f201e0c1c8064aaba0de0c1480c49e793ce2aaa56eca2514661b944f747f9a2320c1c88b47e58fca1fe256dce1f1bc919e606a855f0cf12b5e127912f22c60c1c89e49e3849e002c00380d5065209340528ad70ff62b54805828f20191ece3d987a08af715ec0038067112a002c0698ad713c627bc501874113f5278e4f38ad4920b24144f1898f015228a256bc905134a28a2395c72b20390296127824d01492b563fd90188af71b0c37e800700ce093c126857b13ce0394920457b8d861bf4003800b01a627544c089ef155615ea566c2f5159a1cc2569ca970f492b461238617021a042c1a98432959f2b2c3d24acd849a0fbc0e1490181e20c2c4298a6114fa29b448083d695971b0ca25946092e71be44b94a39800e0194127824d0d861be42cb82b912fa279c51c460f933e281430780ec959317cc7504ac7849e001c032824d0d861be415c89f7133e2604555804120ed2a76127824d15392b161f287a095771b0c3dd4a1d8c1e19063388640866f0cdc1a189849383284c50c873d1439266e12682f5049e4294878808517364392091c99b0246270248bc0810d4604ea337c1410339190e1278419064d176630887a48b6300345ca418b951629fc3218a830cde16c2076c39d031603b22d8c5d90b624f7c48b4355849e093436193f905720d5437c4ab9892627da557c61d0c461e92553c243048225ea552c00700160d3c1a280d68637001c00586c50d860c6c71d49a5861e0c34a3147ed8c86) (ReplayFast.packedGroup 6 0x1d84162830b944e28ac2278a2482f308f40648687034e0034003800b0d8a1b0c2d183fb191213b42728761061618a42308a250bfe315424783bb23f605e49ff866d848e161c3a94179945a0034003815502f246da314c00b0d8a161448f45ff8016069c362823d0d0e13b42728761000e1b0c00685a307f6322412792450a561fdc5408461144a3154247802324fe20ac40e89451e021dbc3aa8749250513b600386c3047a00342d183fb19122a040d3824d09a22cfc2d8844b08f6132c4148b5905ea0b6c4ed44cb849a112c23d882916b20bd4a24448d945228b42348a24847b08f40d3430b883a38b42ab8d2a847b003400586c50d79069e1e281a7061608f424684cb23ee244493d44cb801a3d12246c0c90d0a18fa11ec30b01924a9c5b7863f04790c2e0d3852b0192003443385d10d160b1431f8c1b0b4a1844123858308c20c2c5af929e8617069c064800d10ce0b14345863f0b4a1844123858308c2161c2c485a91836174429583c50bfe11c447288e926064b7c9a588e123d647d426784cb0046531448187e709e62624529936b0615069e1e2800d000e1b0c2768c1b0b4a069c11e85ff091a292c528862f099247dc5248b6f167e120a246c00d0b4e169430880c9000e1b0c644848d16de2eac24145ff878a093c8f0891128c5123600685a70b4a18440648007049e09343618c890bae2dbc241828f048e129415c87e7140108f60068f45254d069e00684ed0b4a16a42d385d11956306c01183c5034e08f42468911298a4aba246d4c524fd08f6a6291fa834f003427685a70b4a18441e280c9000e002c0d387e714e608f429785310fc62a3c564868d048e17fc48891ff091a44522ffc00700164a0c89a848d8f023cc43a9423da3f20eec93e41a789da32ac1e28a4b078a294400685a50b52169c2e88c1b0046001c00587e10fb6296452b8ac90f6e1a3437d89dd147615b4200946d091a08f48fc81a705f622f44e2423d847a19c429886290c5e3cdca2e44ed99220f1406486270c7e1a1c34486830d4e1a945b78b7509da47e493e92a70776292c5278469148e393c25d44ed878a13b454387e3149d175e93f83bb23f513b62d4866d0d4e32ac64883c5001a001c005824d0d861ee4727879709f629e4532880b0fba2774523823d08d217fc91185d700462464276930694cb0f1452b8a6508d2322253cca4b14f61f6453c4cab99220f1406486c50d8631548fa929f24f2292c488863f0d0e1a0c35386a516de293c94e852f08d24a94523876309761bc43dc4a81849a2a0490b4c91992200349d64c918192003431f868328e925b628f896c98370f1412691dd242e24449124ab18a5e4dba35ec5a50d7a169a423c11d022e046c6e5943d0d761ab435282970c3a25b45588c1a8357124c9b99368811313d416b88c10036223c42d8847262602240d584cc877b1b541de4829a5020eec8fe4409a7fe0672084c10910521024648449d8dae1ee45b0849c84030fc41004ca79c7e1182650cef10c6e169264fc4130ed1323e038895a98cf10444024bc38a8a2f0a24dc49b061e0c34925449ba25a0c1c89d445f88be126a630c59501ad0b7603b863d09c6031c16e447f8d4e11fa125c07104951b062dc854f048e139c63380090b4d138638384e509ce150c2a7449d8dae169c3dc80051d8d117e2da849d08bd126e24d816309c21534630449b98fe1b0423285b50b72118424d8c8f048e169c2a68005090d02c60588180993b0bcc56182f49937405c82f830520d916762ce84629927423c0c291b28cbf197c73e417f8f4a05fc3cf48a9805a22a2648c02b0901323e2da854e991b1dc41838718991714ec3fa83eb04c9322693d83bb23ed321e1f382f6990b07740a14bcb8d2a2f2a628c5bf0b410d5e72e835718a1033e06180cf00c9320e36b83b71c411c062c584ba86a30d443804c7f8bd217746348c7f0936118263fc5e90bba31a479e846489c3058c2a784e089df04742774551a91e0c1c96d816485bb154416e4c7d98ea091a63cc5bf25fe31d4749846298ef093412782b898eb16e46734c7185a64e025ccc2d310b517d62fa8b9898df12bc1234c6ba5fe3cd4703455b84a64bfc2ad8e0698d314247a8454188961c145e2854109c9136603b850f0e0a01dc26c84e491570eec0b288ab2309143e382850f0a0a13fc35c45418a82153a633c6830d161382632c0751e55318e17e8b3c98c3274c12345158a2a317e257846098bb254c2f985a91dca169a62dceed26124b5a60fc8ff183d167e2f7859f1e8925ae36d85a312d6169a625c6d91e8a17bc4b585a289df01dc31e86aa831313bc0c48c4b0526498a62cd10f0026404a609c2fd02c9225e00e84f9112d2ef627c86a98d52115a23fc6a50d06131423f4b71802e23ac6ed41a998262ef40d48dd68a9f18dc5b8444b8a1e1414123432d8a9e1c1c22584e500060cb2225c44b0a9e1b4c2f7943308fe000c2c58fbf0c6e2cfc7784c55a4f20eec8fa4c53a2f6006c8554c519cba4ba421c8c02912f225c34f444b801200142254c4d989a006c008904c989b433400a900098970a340c44c47a4f245041829252988b0a443744b13a0ce40441829058879f0f3c84f8b13223117de76f942d0bee3a4a61bd27f20ce4da4922431d802a30da14ec2d705a6433214dc29b053a0c74621c3690489)) (q (ReplayFast.packedGroup 6 0x109a1cec39d0192093c3ec9254884f1a2c06486c30c2e0ec49d28247085e152c9d4439d81921f642a287db014e1a2c01e81a5000e09342a48a23144a072c4d180cf00d2019435d860d0c0e27641a986bf0c2a282c5198e8b073a3ad444886dd168e319c2138a368397029c345803d034a03240038617048e181c2c385830b1208ac0e581b91462019c4c283bf145e26fc32483ad06120f2435b45498d160324003824f049a031403280670c2e0eb41a3866d056d15163ed86c30a8a1a642a585490b121f843b08afd0f760ec455190728fc31b0c5118a25130a3cfc83983b10082268a34cc0c90d16091c30886170c2a1a642a287db0d8617d43dd8761144628945108f3f0fc21d5437c89ca8a8b51443da89190d8615142c3854910f51f6e12786c307661f6c42e82790f6a240c48889190a8a161c43dc58914721be45758aa310f5246634580c91ddd244612782790f6a240c3db80a7007a06940068007049a033c0348065287624bc1d082b70b1216ac51989a3146e276436e8a5f073a109e7b184270f8d240e34580c9000e093c12686c30c2e51441d1824701fe161c9df806690bb1f6c345852b0192217430b82471786152c2c385830b121184003927b254e4ab448180670516523c44c87e725f5240e36183b1274a41cc37c83ad154121763ed868b007a0324003824d1206091c5e185870b061624230806520e649ec911929d254e2a8c42e8aeb283e43d2481c7db2392001c127824d0c2a18443f08a21147a269c06284cb00ca261c5b682b9008221ee4f390888fc31f8406280c31346054c4ec47e1800e01948398aa3159e31da3edc0c90fb315242fa47958b26399239eca0314121cf44fd47598b6e18923a4c6c313921d547104743800e002c2c38c608e5f17ac12345ad800e002c40289630b591ca62d882468dbf001c00580dd0826227a346c6fd014919c630a8aba8c53177c303c0c9000e002c06e88cd0d16091a2ebc00700161b1463285450b1e035a2d8c6c30f9a1efa2bbc9cf0aee26ba2a1c4d10f81143e1cf87a489ff188c3dc44fb801a326224dc24f09364582276c00d000e093c36286c30652267443d44e18f6e05da268c24f09a105560aa8a2c89a309e49ca446996ba2bca11ec715120a40720abc24f049a055c816902b1e8640a20d3c7cb18ed01fe2db8ca0807b0324006800b0d8a1b0c0d3823d007a0bf403f84690fca134427287670eda16343438b95048d134601e84690fca01fc11e81a7001a002c5a18b9509c111a603f80c9034e11a42d88bc288d301fc006823d019200f417e84690b46069c36280070016139406b858f139911a6003800b129901fe01e82fd047a069c0068007049e002c362824d0d861a0c2cc807f09a213b406e80d71592163c5f9876d17aa178411a842d085e51fc583836f08d113b60d3823d00fe134401e859905fa003436286c30fca1d9c2c68ca080ff069c11e8599001a00f403f8ca088d3048c8cc918d060e46a21eec6c30df2001c127824d00ca0ae40bcc9e7154641da03fc00b0d8a139463285430fc900f611e81a7078a002c362824d007a01fc341817909ca0f7430a850f08f613b21eec03d078a08f403f800b034e1b140bc84e507ba291c341824d14aa13ec28784ff08f6163455982f514a6283436f8469244d13ee2ef807e82f30f1401e823d00fe16640068a230bae069a03fc3c5007a288c11e81a70192003403f81790d0a1cbc20fd4c1048d05e61e2803d02f2296411e807f0e86069c00586c5049a1b0c2728a4b083e162c31484fb0de2294c3b1873d254a4a0c303922a8c530934286850b09db0bd45068469242e3774914446988a24a0416d90e688a30b4c16890fa883f00f41e28a4b0016069c36284e5149e08f403f8743049a291c23491f724f6488c0b288ad26be107c2318a4d253a11449b6441f89d616a430d8b15253a140c2a74179847a01fc3a183c5007a293c51181a7001a002c362824d0d0e1d842728a4b0b462cfc30d8a47089611ec2348e8b05ea283203fc3c5007a293c511823d034e0034003800b0d8a1b0c52a89c90d0e1d844b1875709ca121c5258a530b462cfc52386f908d21b7c954403d8d8605e401e841f0c521ee400581a70d8a139427686a50d4e001c36184870ce20d2c394807f000e1b0c24383c50d1a29e2394c6f10976142c3ca468d99121a343ec8a6515091a36543846914cd19c611e800b034e1b1427284ed0d121b0c3b1889f08261f02314c1790fc628da20fc03d02f200342d1841f146e1f6451a8797007a05e44e4441f847a069c342800d0192168c39789cc807b08f40d380c9001a166401e8c55083e2d0c162830b0baf1cbc65044cb800e1b0c37c86ff0eb22bf45808064883f08f40648683001a166401e8c5502f22a040d3800700161b1436184e507ba120c64484cb0eda28a451b8a250fb2123c51a85d70a76282c2ff8615048e112c23d858d1052107c5fc45ff8d861be43948790899708f400581a70d8a13941ee8a810d0600342cc803d18aa05e465086c3000e120c644800b0d8a1394127824d0d6a141c282858d0b1e132c5ac82f510521d8c247849105b628644c183291382029c7564179950208f40d3800d000e002c36286c30d0e05e42cc803d18aa17fc27283dd0906322465085df0f5a132c559848f0bad17fe06485991686) (q (ReplayFast.packedGroup 6 0x1142d184fb0d86032437c85871399030e06980cf008a055406187cf021e52a420988cc8187011400685a301a6078406280c901850556022800d0b46034c0f080c5049e033c01e80c904560e243e780c381862732069c6c3008a032406985890f8216c4124410f8192003427d841e81a7033c0038045007a032400586c3021e034c115822d0f7e1f04695893703e5043e02286c30ec21f02067c0450d86033c3b08542819f001c03480cf15461b0c022810f0b0e05540c686ff034e15dc81b41a781921a4c3e9418d82aa001c03480cf008a072c551800700d2093c11f903520662a7c8044155821e161c00386c3008a121406481e1018a091c2b4875522b9043e0038069019e2a8c3618045090a093c37e83dd20ee1f3c0c6810f0b0611840d381cb29521054589815483971b0c3e0862b0aed069e551800700d208fc81d8f43207106363618691018a07843e0410f800e01a406786c307ba011424280c90d8a091c2b487650f5e16c2067c0450192093c2c4810f086210e413c83bf0e52031601e800d00161a1434981d8808b00f4064800d000e1a2c02280c5019e091c30a86170c2201a40c68ad1021e2ff4569418d849e0114062800701921a2c06782470c2e01a436186150dfe2a8c1ee8b6d20ee2c4c56e40cf818a011444d868b007a0034003800b049a1b0c35a85870b0616240c686fd00ce033c55181cb013e069c17a88c507de0bc42188b90839703142c4868b1136011435a85870b06033c551800700ce1b0c37e856d007a0034005824d039601ec0fa8ac3283e0b2c10d81ed118a2a4c1798239077e2a5c6f481d884d313c484a421b849e0934809908120b641a48268c2f165907b6551800700ce1b0c37e8bdd154627dc4cf8a0313f226043068343089e03dc4fe88550f3a1e5c9f489f113ce0e5c50241cb818a1624345889b008a1ad42c3818d019e2a8c00380670d861bf401e80c9001a002c12681a705ea529c1f688c50862080c11c83bf03b216640a5879917ba2b1a0d3c52b049e09344be8189137a2a744aa8b0a819f001c033803d001a002c9d283b117b610bc75a8239039e19bc3d240c5808a1a2c01e80c9001a093c00586c5049a1b0c0628617075a091c2c38583019e054c37c82b7086210e41a68239077e1cd40e78501121a1e8a0a9c3ad274a00ec2c18587033e00f41268153121a07dc0fa94a50d8a1cd4a51418d819200f400586c50c7a1ae20bcc6c50e6a1c3438741538b06161c2b6811f075a242c00686af029a1e649e188c5067601f438690fa819f1a2c01e800d001614fc2cc840e818b1a2c0648007018a091c2c3858900ca31dc3618bcc808328944d180411309031630886150d6a0314022868b049e093436185e30f7615a43aa86f90572501444840c5808a1a2c01e80c9001a093c005824d0d86305413c87b503c20e840ec81cf056e1be42c385f50b5615a43be85010f3d0116127824d018a0bf402282790f6a240c0a983a1056a033c3144153849e01143da82791206031417e868b007a032400680070016093406182470c2217641cf94a9085a08ac1b780d317fa2dca061c6c30dfe001c03485870b1205e2022c68b0192001c0228395018a0bf434580c901861d0c77740c3808a063434580c90d86030c12386150c2e1be444840c3808a00ec0c680c505fa00f40648007049e1b14126856d0d6a152c2c18589119a0194115819f1a56047c06182b705f610e41a681bb11e21cd403e87f506761c3487790e3060e442a061c6c31b8d0116062889b0d1614ac0648427008a18543d6824708fa152c2c38589034e093c12686c30dfa2a8c83b80c302a6411c82d905d1aa22e820a9c6c30dfa41dc17e826920e627dc224848f2109030e51e89f30dc62902022c18d018a0bf436187bb06aa1bfc02280c313ce41da061c7430eaa1e4c2188a70808b1b0c0c683550dfe109c06282fd1136032455181cb0b12030c2fa81ed008a27dc4ea81531cb6272a022c04510d6054c4ef41ed8d861bfc12789a9136a2f644cf86e524c6124493441cb947e269a0c6c7cf0d8610bc06282fd0d1603243dd8d2b126e3bba062c6c3018a28940c681cb084e268c10d81ed18ee0a5c21787cf0df229c43dd41ed944a1a2c064800d000e093c00586c317de07b40228615048e161c51886fd0dc6418214bc007049e09349fe8353130a010482c421b849e093413c87b5289e07b6512800d000e093c00586c317de1bfc56e804520c1078675a840b2951072e0628a25014e00f40d28007049e00ec0e580cf00d2268c4ec860d03c22884488840b07420e220f0c40102a6086c75141cb80760314053868b007a069406480070c2e072c1238a231222161c2c18589144228c4513898500ce203c1a189c304860a5c4299457023e4e340f081ed143e04fc4df418d873a1a2c2e8852b0192001c40a828b072a1744295839d102a0a2c26980c5144a1a2c06486c3084e268c0c685890186091c4ec861502a61bfc435418d808a1834120838d014e00f4003800b01a62614115857f067e03d442a80530a6e06341b990671cde10ac1e483b5077e288a062c39d0d16174429580c9000e1b0c3b080c50996134c40a83710516019c2138c0b0f76185412385870a8b1bf45ee44cb818a093c2a4842709962a8c82c44cb849e093463b834709961f3c15a4427a8a2) (ReplayFast.packedGroup 6 0xfa46f440978192017c31180eb0d16091c2c485830f9e00f4003800b049a025c05481f501422e3c0d140a9812e140402f87cf177603243d58202812f017c064862301d61a2c12385830b0e01140b5889b049e1b1412686c30e6a04ac05482031d620bc40c888cd08620d3437e87ad042a1d940618ae7024a04d47a68097060a0c1c07641358d861b143b2849709224b1c0e68448824b1b0c36287650dfa27dc39f80a481531b14064805f0c4603ac34582470b0e160c39a82cb02561c2c006803d008a05ac005810b03b2189c2c4856d11361f3c2958007049e093403d81f505ce068c01d8067056e1b74054898b1322265c4c68605045a113c09282fd060249e2054c24301521d8409a83430ef601e603c80f6826b29f454a8a6113d229b44048681026902a6480822d13d202a4518410b8192017c31180eb0d16091c2c3804502d600f400586c50d860f8c0e283bf0d7225242088765119a085419740eb80be188c06480eb048e0316062810b07c6065a075c0450326064402f803d0192001c127800b049a160c2c4806703da08fc2808b23283e526410184391eee03aa11fc00d0256168a116c3370ef62544029890701ee262c4c883d7131907b600381930b12019c2c1858700161b14126809f03da231439a83ef294907b60228193032207b400585830b12027c00380670b0e017c064824f049a0bd403e821b0fea10e43cb828301d5086e12682f502f219a20f6c00b0b06162404f858700be1f3c12687991fca23140d341938d86001c242819328cd065e022803d001a002c0cb419380be250c3118045007a0324006800b0282064c123819784521a140e841938b52017c295800b049a1a9c2c385830b120e0404f812b05ea01f40c9879702f1064e126900721aa44048828015197504ae02f87971189042e022803d001a001c11480c50302102c1df40ed849e2b9c052812b203a125c4fb40c388c60034003800b144a2fbc185863a812f1b0c37e824f1a56025c052927524da2ae48324097849e11244d2882f201901a618383050cf5017e02280c30bce1d240618045032601a402f83dc80d3030c02285e70d86001c02f848501da030c35a8045007a003400587bf070a065c77b819300d23fc4594810b08720d3c1df81ed1062025c0eb41ed807a002c36284e70376028a0cbc045007a00349ff81188257029484b92bf11724b1a076c6c300be1be40618045001a001c127824d0572065c44883a10bce05f2061c05f008a00f406486c3018608a412385870b1216cc1ee40c380be011401e80c9001a001c00580c31d6a03140ec82470b0e16241ee83a3075206042cc87a48187017c01e80c9001a001c00586c3018603140e782470b0e162437c80ed00ce0f740d181f7000e017c06480c3018a091c2c4800b001a00f40e786c30b0e1be40768067163503b602f80450192093c1268355056e224421c8b251611030e02f804501920034003824f049a1b0c061868b048e161c2c185890df203b40bb812b056e062e2188439077d04ae36186f9000e279c03381a3025605c609f8b188257002c04f812b07c2054e35f8431077d04ae005809f049e1b14126807d0e6a401487090d322120a3438840ed8d861be40038171081601941df8c7707c60f844b889e7154601f480240c3808a0034003818108160efca008ac480bf032436182c50b0a017c12487b880bf00f402280c9058a188408c80c302a217ec30c80071652003449683a100be089c36187b914e203b4127824d025612e456982b68257186456993f881db193c553803d001a047c0a481bb02a603b44d789b3136226b4095897a82a7193c5418a7f15222a2c4cc812b8b0217f2061c045007a032416280070c422ca4113800d125a18642fd8151049a1b0c3c6839f0f723884538873b293e09141b78331023e052440d81bb0c1e1404385818b07361f14076895f1366191c3708774808b032406186c3008a0b140f080c51b261ee420b94a90b0a091c30c850e821f093409594628187032402282c50d861f043df86911b2501160a980450d861f04061810f075a054c3618045049e093413c87b9056e1bcc3a94125824a113c24c410f82a6030c02280c9000e072c08781e1074603140f6410f82a6043a0e5c6c309fd054e0618045007a0034005869102a6072c216842f083a10440e78bbb155e0114061869102a6072c21780c9000e07b6123871d2749072e40281cb26fa0e8ca5441cb8192188c1d88b05048d054e34880c3008a032412783ad02a6092431181cb07124df20e5c6c3082e1efa0a9c1cb01860eb4361803d001a093c005824d0d6a161c0cf81ed0862107415b81cf0df205040a941ed81860eb435a819f03961d843488045007a0034127800b07124df440289370472054c0a081ce8397030c1d6890b0d22011401e80c90d8a0784208830926fa29c41df86230aea0f8c1f2824705c21ccc2c181a780fa06360bc90fa821f1b0c02287c0819f0b4400d8ebc8187030c36180cf021e06342c3858912e50636022800d0b4613ec0aac0c91399043e067800d008a169c01e863d09f6030c3618007090a0d5444880650df216242b087550f71033e06780c3000e0114064800b0d8a1f3c379810f0b06162403293f9155210e439a80a101a71fd40bc9078819f030c01d8c770f96030c01d8c77001a)))) (q (q (ReplayFast.packedGroup 6 0x1b8c085c1ad02164b2429892c6821714e429a92c0812f002c02286c509ca017c01e8007049e09342c888d50b2a11840f380d50f021e1c1948b23120a507c04b40d98d86001c0228483049a042a058c5f30152017c35a8045001a001c36286c3090e060405883a301b2164408687630f5e22ec2e084be821b017c2c8858b0b26002c0038f310d4e093c12686c3021a088c37b84312941043602280070d86121c00586c509ca093c1948905018604344f1872b112a1ebc38a410d808a241402f856d007a0694006800700162fbc4fc8981140627ec4ea89ff066a1d0433b853d110a524a06cc00d0152001c0c080d90746011400386c3090e017c127800b0d8a093409685950b1a088c06a84e508c24e54482810d018604644f78985091a289402190148233011400386c3090e093c573849b0222313c3958ae10a5e124452e411195ca456a086c24f272a017c2c684610b2a011400586c5049a1b0c730877f0eda105c1228ac305ea042e1e78ad481b30034054800703020e8c1b8805f0d6a02c402286c3007a093c00586c5049a03643b18767070a1ebc13a88bb13ce042c9ca818b02e2073a085c6c3008a1b143b382fd00be00f4006824f0016093408088a9048a163c07e81f71d62073c0e88be116820ecc0bc923f212a442494b826d24e5036600680a9000e06041d1805f008a1a9c12786df06520e14402871522960114361890512161bf457680a513dd02a602f86b502d602a406c843f1b76068a079c53126b103660548045000e1b0c0b58487007a089c0b4822500be1a9c2b681a5001a093c00586c5049a088c19287c10f7e0dfc4028943048a03043b3811f079207dc2c8877f0b1a13f42728ac306d60bd449f814d0f1601f448b83350f2e07ac3c4887d271a202c0f7865528ae086416080f281531b0c0b5803d044e05a411281910f820114361805f0d4e00f4064824f0d8a4df4402847501821d9c77a832503e20d1c582858b283e1cd410187f5034d025e1e789d11415017e06c809700be0324054810a81b3025c064861d01b1042e12386230f3d03b601e800d274a067475a8be481d7062c022840d0c86227a04bc0c9012e03660548246812f1f3404b40c3808a093489287f9223e44742978a28815300f40068f1a812f017c12780970152105406191670711030e02f879f012e00f411481548153017c06486c30f3e02a475c8246812b09341f680950385025e02f803d001a002c04b81d103b23ad43d9409780be2bc402f803d000e2ca4361800d001609343d881e1118d017e06c805f0186025c0648247001a2e4c2ef93ff0eb1025e34a8687012d030e06c86c30f76030c02f80d90d8603ac28787b90d1e1bea075c6c3295205d43dc40c380be036406480c3048e272437d87a501d60e7c2f394a881d719c44e440c380be025c06c86c30185025e01e800d001607440ec83f1077d017e06c803d0192003400586c3012e017c12380eb007a0034005868708220762075c0a908160764061c6830f7102a63618b3480bf16dc2fd809700be032421687f5086210bc06c8045007a0034003824f049a1e941b78bfd17261894054810d00ca0ad45658aa30186106c3db89050afa235a061c24d049e10bc218800700ca0ad402286c31576104c24587930af502a602f803d001a10b4217824d01b21e941b78bfd023e025c21883f5008a0694003800b014e03545f381110826106c191803b11221b742ff812712ce063c4319477288e25843e38a77044227aa04bc41d0d86105406c87ba80bf032401e805f083a08bc12386170395017e06480d9007a0034005805f012e091c054863903b102a6361840b1669025e30e88b080bf00f4064800d0016017c12386170c3a1e9455f813f039610440e7405f886210bc01e800d000e002c35293a50346017c3d28141039e0744341840b0301017e01e800d000e002c09f81cf03a20f7c3418180808b03240618197008a042c1234045808a02a404b803d0186017c12680eb0f3250243e780c9000e093c36285870b061624076873500ca01f43fa87970872048c15a8aa31fed01160548097007a030c02f80eb0f3250240cb80450192001c361866b0a7611843cb81230216091c2c4806515d61bf4551821502ad042e3e6805e81d7030c0cb80a9012e017c3e78045007a03240068007049e093436180eb0216231412386150c36121408c8b2902fa118c0a48569044e1ebc7f282ef03e21f440918fe1112231dc55181568217030c0cb80a9012e017c022803d01920034003824f0d8a093436182f5152603b41238615090a04640be856903e21ebc3e892e90ec903b6061800b0b062bba075c0ed118a03aa076c0c3032e182402f40eb818600f42c385830b12507c0d340c5a00e420c27990908187030c2f98044818702a404b805f008a00f4064800700161b1459482290376030c7ed81f28187017c0548097008a00f40038b29001a05f43d7822902321b0c2428563065e161c50a40a980be032416280c51b25025e02f8623008a00f4064800d00161b14075868b02d6091c2c385830b12025c04f81cf0152231439a83e502a502a6005804501d605ac01e800d012e07440e780c900be188c34582470b0616244398b4100fa002c064868b048e160c2c4809f0b0e086a04bc0eb008a05ac01e800d0016042c0ec809707e2) (q (ReplayFast.packedGroup 6 0x73c28080ed82f22c5c34b408580be1b14126824f057201742c9800b008a163c272810d01fa02a457b84610255017602f86a7008a001c127800b0d8a093417e805d126e1d0c2d680d701fa175c38a85930b1e03fc054846115ee03b408c82b90109046602e805f00160bf4022800701ae1d0c09140ed80ba017c00582fd008a001c06b80ff0b261d0c49b86a70b5a1c54361828b0d19017617e805f008a017473087e481b3017c361859506a61be43e793f88147017c02280070d86385204bc04100be1ad49d283b1075a21a202ec2fd008a1b14361805d012a1d9c3f2409580be001c127824d0b22165446a8065075a079a02ec2fd00ba1f94126824f0572010402f86b5008a1b1436187670efe1e143b685910b2a16343158aa308c224149d280ed01b210dc178405d849e2c4a02dc48f14c5010602f8045007a001c127824d0d86016c02085910b2a1634241846100ca22a402e878105722a8c04b8095014604644fb898113f602b480a848f20250466051800700be01042ca805b0b220194022803d1152002c362858d09ca0934127805d0f020ae45518097012a326c3bf84610d86120c0c485af14ba262c52d80ad17f5028e04b809500be01042ca805b0b220934127800700ca01743c082b91546011401e88a91556418204bc05d008a00f402f80410b2a22a402d875709d9025602f80410b2a016c2c8824d049e001c032805d0f020ae4551877f00160114362858d09ca11843618483134627bc5138a2509ee26f42d7826880bb011401e805f00821654454800b0d8a163427286c3000e1644241824f0231010602d805f0ada011401e800d000e093c00586c5049a025c02e80410b26163c2728123025a15ac38a80a305960254054810505720294092810d166626ec4fc8a0313f6282430682410ca6203c33e84072835028e022809700ba04b438a803d0ad60104091800b0d8a017c2c784e50d86001c2c98483049e093457b81270146041428082b9014a232c086916515fe4a6a096c041012e016c022800d000e093c1948a070dbe05da093c05f00821b1457b805b012e048c00580450b1e13942c98461024e39a4095c0a5010b27e44f6871115320212093c05f00821b1457b81230192093c1268353056e10dc3e783a70fea1e82091c05f0d86164c5e640a980be163c362824d1599010604b805d00b6017c022803d049e002c36288a906521c5402080790152162c25184e515e902a600386c300ca2bac37e4079849e0ca4022800d000e002c126807900ca0ae40528aa3130227ec5f780ad203901e61278329001a001c005824d00f20ae405287e517dd01e600580450d8a017c2c584e5091215b4127824d007639a440c834d16460adc385843705e2271c56d807b068601e43bb4041808a025c127803d11520ca402e871500b6017c00386c5049a02a4020812318ee01942c5941f0e6a266c03e850102f24594921927725964a6c57c801b1659048e003812300ca41ea091c05f008a002c36284890b16128c25684b709ca1cd48469085203a424c76d90988163017c003824f049a10bc21893f91dce0ada02ec05f0d4e201420e805c8083093c04b8045007a22a419487152296011404b824f007a22a41948715049a02a401d82b90516016c02f8041016204463e58ab281632bec127832900be011401e800b0d8a13942cb941f0e6a128c256899b15fe2b9c33a929a8083093c194805f007a1b1402089850b160384a0f8735133502a604b824f008a00f4454832900b6017c35386c5049a02a4551803f0b16507c39a83cf120a089c4028715010a2be40708afb130902a602d805f1cd2025c1278045007a22a419480a9044e017411e40a9849e0ca402f86a7008a201438a907a812f016c02f8045007a03240068007049e002c36286c30ec61d9c17e841b170a017404b82250182139477a832503e2165c1a3941f0e6a122473487f502f202a42f9817c807f26844c1803f13d902a602f824d06e21ebc43480a920220f3c3fd89ec8153093c12680a921164b1491c926b1d162792054c24f0152496c126827311fa224c2988889247a441c97e92948153093c1269095221249cc91f801501c20a345214097808a017c36286c30ec6016c00680070b16163c2f9817d0f5e0f7202ec05b007a003400384e11651016e02f8045000e1b1436180a90162065402d858b0b1a163c033805d0ec61d9c20d892080bb01740228007001602a402f805b0b1e035435a86c3019217dc2c6858b02a21a9c127824d0652241404b847b0a0a0bd41e78a1313ae282c5078a1903be2b9c2478110812f017c02d858f01520114003800b01aa093c19486b50d8603242fb8af480bb017c02d858b1c0d016e058805f18be02a40588195012e002c02286c509ca064402f8007049e016c798805d094a02bc08cc32915e9030e2f98ee0815f011401e800d049e002c36286c30ec61d9c77a841b077e07c40ec81cf283e3c4202dc00b008a1b14272805f0d86165c07f805b015e1d8c3b3841b160902be36186fd008a093c0868ae7015e29d452e89fb0dc6203456b40af821a1b0c37e8007008a120c08580c313ee275424780af0221030e12783290d86001c02284830232277c57180af22660a3c0614119891e1b8c08880af13d1043612783290d861bf40038045090628a45188a2513de) (ReplayFast.packedGroup 6 0x214518809500161b14272807d007e017c00386c30b26041407f80a915ee120c4cd90fb0ee2042a04ac0850016011436284e500fa00fc02e805f049e12dc5908597020a03fc0548af721f60ca450586a3144d021600580450d8a139403e803f00ba017c12685910b2a235404a87810f0e02142308b23144e0284040ca0b0d4643ea03ec05d00be093403d8081015e01f42ca87810f0e021417a8432815f00fc02f8081096e16343a940ab80ba26141218337007e00ec02f86a70ada0114756938b120a0e2c5a28a20812f1b0c022805f0b1a1b143b3858f00ba2614518803f007601043538239100a241438a8eac810300fc020805f0d4e0114003824f00161b1412686c3012a01f42c5858f00ca019c1d682b708620d1c06b8767047220144828715229501f6040807b007e017402f8045049e1b1412686c3144e3ac403e810701fe025a051c813065101f603d824d05ea011401e8007001601f42808a6f014603540dc81bb14921f7c53540a390220174513804100be1a9c022824d156a02ac1e7408180f600fc02f8045000e002c362824d0d8613ac272808101520bd42cb8eb1094a035c3b38af4810313ac040800b008a1b14272807b007e017c01e80070e6a028c2cb807d095e140454c8a1b015e03540dc81bb141a1f7c50b40af80ba282c00580450d8a13ac272804100be1a9c3898ab5163d028e36284eb0e6a0204005804509ca00fc02e805f049e1b0c2c9810701fe118454c8a0b012f0ca44098324810301ec01f804100be1a9c01e80c9001a002c126870b05ea05e43fa850107ca10b403e81cf01fe08e201fc05f008a093c00586c5049a020401f85910b2a16343c0877f0f0a139423080a50142025c05180af09ea13e49439261245e313495e829d1c3502be051809700be00fc2ca858d01021e143bf80a5049a093c3c082b913f2284416b810e8147017c01f85950016163404087850efe0294050824d049e1e0415c85910d8a1b0c051898d13f21fac0218a9c8147025c02f803f0b2a002c2c680810f0a1dfc05280a1049a093c3c082b90b22118402286c509ca1b0c00384830d46283c4f686730c75025e02f803f0b2a002c2c680810f0a1dfc05280a1008a1b14272824d049e1e0415c859108c21b0c0038483015d00fe040873b00be15b4022803d000e093c00586c5049a1b0c3b3803f18ee09f41a386dd012e029c9fc84370f9e0e9c55986f90b263cc455380a300f6507c04f8b2303761c2c05880c10ee609ac4a5897b04222662060c64f00be15b402289b314ea2a4450e8a88816329b4135898c8147017c3628ab30192093475887f51eed00fe02286c50d8602043b187670836017c003800b049a00fc06085930b1e19143ca848309ca118407e80a91d62028c0bc80af815e27dc4fc89ed018a2a6474584912201028e01e800d0016140454681ce807f010401f80970762017c35a93a51d6a0ea41d1819d023e028c057c24f049a36745ee40a38c9e280c4c089f313ea27c4121834305be4f4c1af403f808a1b1436180810ec61d9c20d804100be1a9c12780a3156a13440f8803f0162267c0c1858b1c9500fe01e86c3008a1b143b3804100be1a9c55a800b0ec6106c1278ef503e203241268aa3007e162c27280af283e1cd41e787f50b8202ac0bc8a9921f502c612780450d8a1b0c04087630ece106c05181f11dea017c01e80c90162162ca0f873501a5028e05180d90ea2093c1268d9c81b3028c3a88bdc81631b0c2a240a380be020408080a7008a1b1436187630ece1cec2b68a0313020d0c0518ead01ea2144029890912a21ddc38580b10b16279c2b887ad13fd02c60528e4a81472604501805f0d8a0934551858b13f225dc01f80a50e1625e4758408180be1a9c022803d0192001c127800b0d8a1b0c0408097023202c437e948b0b26162c27280a3065203ac4b180d50456190c0fd8439283e1cd43fa81790d2e031401f8a99221604ec39e40a380160114362805f0102046436180b10dfa162c27285930146001c07640b18232020404b86dd00be2bf4058859301b102c602e8a310082017c3538045007a0694003800b0162261406b8239100a27644828715128e28da08cc0810146017c022800700161b142ca858d010a1394076c0d715e90296005824d1939020602e805f008a001c127800b0d8a093436182b9010216442ca858d090611842728085145226144f78a2501ae010c2d7810a810b017c2ca8045007a001c127800b0652264c11580d48103093412782b900ba010402f86b50d4e011401e800d000e002c0428081014a2fbc4c089fb14060ca4075896301aa08ac4fa8a090c8607ec1fe843f04f227b49d289f3079a267c1c78b508103093412782b900ba017c3538045001a001c005808117de258c39e4081810a093412782b90082017c35a804513c6043c0868643087e4e94040858b15462f72040c045049e04341948643154a017c3538963138210e4075803d0192001c00586c5049a1b0c272941f0e6a03b43fa8dab02f21a5c09d808105a22c444c7410d80820114003800b12fe1c52076c00b008a1b14272805d00be1a9c01e80c9283e1cd448b864301d6258c21c89c10fea03b2042c24d049e0ae402e805f0d4e011401e800d00161b142c9858f09ca118408685ad01fa02a457b80850e2a1cf44e08a0701d6))) (q (ReplayFast.packedGroup 6 0x23a42d2934b1ac906568fc819523ed078e25b807c832704348fc81e323d647740c98023022220ac0ef88ed0a5e0de423685f92085064e8fb81c3032647f20f1c10d189647748fb91eb23f2008c08881df03c314bc0e541dfa3fa054c8ff41cda5c238ca0e5c8b71be64dba0cac5ef27ea065412a41c59be6133a06bc5f301ad070e1d28c4a837f007c9ad410d821a47820c7c5ef031e00149c14197926a2da2086c1bf032e04348fc82530d6616fc4a991f723ba381c2448085038612bc97f800f09d606f48fd828f038a072c6288601135631cc9f741cb8ba217ac237824711ca19944918f670f3d07163598253001e4bfc2df895302561704093851b0a3e1c8c02e87a70f3e3f3c2f5836f0aea3144216843913561a2415b832701ba4bba0e1c0851c0e130c2c592fe837f02a408641ad81aa253c2e782831eb24f820cbc10d01aa16fc14193e11eb21192086d1f5035a47e408691dd23fa065c278802323ee376424791fa832f0e940cb41bb85b6223446041ad821a06b20dcc82b265506b68fc91dd23d604448fe41a7892233c20d1c491106506760108c2c821b4774086819d23f204140d191f7024647fa0d1d1ef2412040c901419da3f217bc0cb8005090e12140cac52b091206520cbc5ef1e8a219c2d183fb1e4200ac23f410da3ba064c093802323f247ac8fb810d23fd064e0c98005024e2ec20cac02310564dbc47186271d19064e0a9818f8bde03a47a24007800e2f2a0c6c0070f51062e0038c408313001c5ab4113800e044a0c1c0070c990606003823682fb001c9cd4179800e51ba0bbc0070ddd05d60038f1e82e3001ca5a416b800e06fa0b4c00728bd055e003931082ab001c9784153800e3a420a6c0070fdd05260038ae8817b001c05e4141800e50aa09fc007186504ee003881e826b001c23c412d800e4bb2007c007001d04ae00386c6824f001c6e741258a5e3cea091c52f2929046627883a50b3d0446169810f804613c47028bb881b317cc06c410d8a5e0c1c40e810789aa1d1a082c007100d040e183852f02061f8c3f3874b106a133a081c52f060e39ec14a82c8820313c40f440ff89e6406a063c0350be2031c08d844681ef0b4c21a8c1e81eb13cc0f140f1904e523a076c539061e2052075c88f1f65038e36c809a81b3046c06840d78db2046c4a983870b4e1f043438f2081ab001c07140d398a2381c97f8e4f0d0e0b32058c2a70161034600385c48193124414040c58db2026c1508b550d6614b2060c74d10c20962058c28306de341a057c5a928d902ae97092d908de3e9413840a98bde02963598c5125fe2e6c3938486814710944759368812f11f42404095806e14b2042c6ad0d4a18fc5db4081800e359a03ec2851e321d4203cc30f1279019e2478eda80cb001c7b4405f89e2167a02ec4b318dd014e2df92ff08c613ac24488da808b00845d0404189f2406a01fc013286900f62118064801b187430c80648017040c01482a300c5001e0058079000e00fc02f800d0b16163c033858d00fa017402086a7008a1b14361803d08620d1c11c8a310ece2614060890504d500f602f86a7001a1ad401e851900a6001c01f858b0b1e019403383ad0b1a0174022824f0d8a093415b824505e21b7455983f50d421ccc19487991462030450f83d3015500f60298079000e00fc02f800d0b16163c03280410d6a019c1d6819f00fa00f412690fb05c20d341794079800e00fc02f800d0b16163c033858d00ba0324385800b00a61fd403c8347069a511203cc0c90e16002c02987f5000e00fc02f800d0b16163c0328067075a163402e8045049e1b1412686c3048a0bcc051944480a7001c01f805f001a162c2c7806500ce0eb4127824d085a10e477a82b70dba025a005c007007e017c006858b0b1e019403383ad008a093c005824d01ae0d1c08882b6801b00fc020805f008a03240068007049e002c126808500a602042cb8079096e1c2c04a831b014a02840bc87f507d6140421b82b71cd252ec6024095810201e438586c3008a021436280530ece1d8c20d80c9049e002c77a81f10fea02840bc40818d86011404286c500a61d9c3b1841b007e2c0c02f40798d86011404286c500a61d9c3b1841b0e76002c272807d007e017c01e800d000e093c1268597091212dc257807905960d140f880a5014e035475882ef0162027c3e781bb0b4a16a4040898f132e26644ca84c9253e4abca0586e1036d020601e8045000e002c12786c3010a1b1402987670ec6106c03c81f101aa09341a280a51d62027c0dd873b00fa029c058803f0076017c2b680f104d6214453a8a891212199a03cc08500161b1403e80a10e6a43ea029c08500fa00fc02f80450192001c127800b0d8a014c19480ff01aa106432181fb0872028439a87f50319014e04a808500fa00fc01d805d0082017c35a856d008a00f4003800b146202a44c280d7066e03dc0298951010202bc04f81f5018201e43bb819f0e1610fc05240c180ba28c419b8985008a28a403e805f0d4e15b401e81a50e2a043463389d9120a288c33f80d0815f02a4040807d00ba261402f856d007e00ec0428a31066e03dc02989510d4e0114362824d05ea1c2c398877907de1c5417884311009020602f803f010a01142cb84af0016017451386c509ca01f40508735010102a6022805d1452) (q (ReplayFast.packedGroup 6 0x2e6906801b21b9017e02f840105be00ac2ae811701724504010910c817317bc36b84c705be00ac243812b1fd20e9c3e080c700be10042ae852b087e52741b8811d088e494c8e391f5040e311c05c4447a93a1b5c2f7802b090e14ac2ae811d022e00848c6917723320c14450443f822e383496942df8802017c16f84359e0e41c4009919e88673c1c81c801322d510be78390690026466a172c2e520b6004486e43e396622c3c1f190ae8857008c010917c884f3c5c910801520e104666a88118884b428400c910c87932e9492243b5a1b6006400e918d2936494a1d8d059002e494a172c017003a08ec7fe41199c5e4832065c62f1155029608b800e80bf032c08c914b00be029445f913484e72264456875c82331b5c0528e830792032c8a081192291042613194c704c9032e02f810907621b5c2f780c701964742084c3b100be099c26380a5076a1b5c054815126b620ac44c88ad0212109c21292a48213099c2f78dbb0dae09cca1f837104de1efc145857503ca098c130879b05960b942d18d39021200140318c36884f046441592b9084b0c3c0c64273a87e09ca1d8c0a500be0ec41e4927908473f4469a8bc8883b098c78e82648763017c05286d31d064d6c08c889925020c1434e8fd0819720ac29a830f235e25145c140a580be099c26386d70bde031c6dd80a5076a032c8899141228e107400293ef0762121a20ed10d0bde168c06685a9186a4042065c423084a032c20e922a884b4adc20ec30f0839108e36b85ef014a04142118425244204649144425851e1b5c2f780a5084a2f2493c44258dae04145e481192501108e950811925690ed636b80c70bde0ed40c7441f8dae031c2f783b5876a393a20ec82b03190ed62f7825f025650dc7f483a684bf04ac2f788b5000a3d142d1865704be4f6c2a3874f203d097e7a285ef0b46195c2018f1309462d8424e87c10de209e49ca8768831b14d447f894504be31b202fc18d00be131c1c984c7189604741da821a874f1a443ad85668727312c08e80370db617bc7f48255013602a404284c4831b449c36b818d0152494a0c6c119248a496c0c6819524b9017e02f80950726127c92943938726131c2f291be872704649228151224e0e9c92d91e1024e047492e83931e89106e2788dbe882f13cc316405f8dba017a20ac2d3111e22b45c344118b6a1b02206c32d190503a636580e8881715bc32044078dae2d4a200c6d70151031604a80c487fb00745de43fb8b1614a21fcc6d7175d0d2621c8348857710bc15d423784a208da1fac11517f90fc62818464800f107400343ef9e0e31621f6c66519150fae3828bc4831316440c443e58d4a2d3a0c0c69503010f8e01190a887c314244e943dd842e13020a2c3e902890f5e36c948c87a7045c5bc43cd802e0de202fc05f248a312c9fa83f9031d0f2636980a8831f1b340c743398dea0ce2108c11d0421017e02f811b0be225ac26385e524b10846319949680bf131c02f8211074e0ed69fa83b18a560eb6317936e874f449c8df83a38776305a02fc11d00be1cec36b85ef18963d14074925880bf0474625925924ba127c0a9925300be496a025c291092e390c0259368873f004c825439da91e21dc6e4400d800a00321b2c117045d015e1b2805687374ddc6e583978e024ed425d439581f237142178437260a32546014047830a011a1c7d0f302aa41c21c5c12720f10e26093928084d709ac8574381a1ea0554839437fa1f2055483b4373a1f60d7e09390fc86ab4aac1a7c127255907b629581ec801b00346e5434d823647221a3c023003e46b21a2cf471ca21d421a1c28b16a90cfe16988b320e108669b8935f196a0864064430b8a5e0c2ca47411380da044a19dc82b11fe13cca328ec31c010cde00d801f2159032ea1f80ca866b1dbc96642c58d960b12198c4eb1a7a3842197c491002a20ac5fa88e3064b174474a80c886370bec61d8dba86174d3471940938126168a184c5d11a650c0622a80ed113217449898daf0b4d0bc636b80c685cf13cc4b740cd80563d142f784a9019a168a16fc5ef1b750b2661692aa858b1f2c727884f0f750b0647492df1b29041e29c830f020d0ae697b8fb2856f460c010922c85470a2c3b78750853b47dc19691fe852f308c95242959846452a13ec305109509d6011801b21e509c62498c4484db1b5c095400d81f20032135c155205109a600f919a84b336c42898c8e849f36dc0aa424d81aa43e2025c6e91656012a124d2fd00364bda121c539156e4cea120d07b02a641e211fc2d3165908f602e8460846f008c969422f804a003a116c55b18a108a600a828d27a1089e01380648447006c1688b2c844347fc36a91e08437043436b91f723f21b448ff91dd0422048c02991f4843317442d48e16842308448fd41b9a5fe13ac0dc42158a3e4bfa108c6cb021907aea3a81eb275907ee2488e33106623920fbc2fb03d636ea0f8c49103cd04360f891f923ba04348fb8e070b8212248bb92ff003e13ac4108bf52696174426681f38c4e31420f8c0a9021907be24481ed89d64e4a0f5c5d10c4e4c3a0f4c02f025906567eb87e71801043608691f4832714bc65e410d832604348fc91dd032a47ec8f581e9000a008c5d0935b0a5e3fd48ff812723f907a60118c2d174247f4297810523fd079e4b4846d0b52) (ReplayFast.packedGroup 6 0x432c115c50d25fd087e03a821f0d66029210fd17f003220740c592e1209616fc23192ff1c2212cc792420f8e0a01d45e1844b09c9063e29c942483170a44249882b11024c6c4998741188906265e184e2816b31b429a830d016a4e2209cc2d100364eba04ec00901f20bb406d88f1013a14841f4813903fd02a63b88718812f00746f6400b8632002c12240378046007486440319caa464a015c02b0dae17bc4ba803102562dfc3848097090a2cec1ea8e210c3e00dc2ae8117031e02a471a820f0a6649f492b929f256609b445f4097805600c436b85ef090a2cec1ea8b7f1c42364c0c589750256157408b81890e1100de01585ef16fe063c01580310dae17bc2428b7f07aa00dc710861f015238d201bc6d7005600c4095855d022e00240c583d50a5617bc4ba848516fe2cec254809708fa388438485bb031216842998627006e133c47f882d11ee4b649b7821f0453007400c919e843f43f43ae90e6806f1b5c01580310256062c2f7897516fe1c2459d84a907aa12142ae811708fa38840c485330b761684313820f0012025c24483b521b600dc92941898f9e16ec3f885a10f4e2d0c1b78fe503121ce2107c02b07aa12a423e86d7006204ac2ae8117031617bc4ba848516fe0a2418b949d0672083c21b87090fe616ec2d087a716863f9439c420f87fe0a94411420d83ba0d6a0ecc62f0776233a0d4c2d30425058e00e8036828b2dc459340e7814a0f8a04bc02b006212841178db30b7216d42cd8096818f13c431640ad803a0cea04ac2cb0ed50186155826080bf08ac0ec403789e64c5ca3240359d5e2f1a015c2f1012a017c88a802b012a0cb48a586d70bde00ac02f8037078a0cb401a8329012a449c889913512820eec18388a717da34bc96c860a806b00ac01a8c7f00c2117a04ac02b02c6025405686d7018e017c8db40ad80560cb401a8329012a119c0d283c50dae17bc0638037237e47148e8943f12820eec6978bed0956229c107820d25b2176c22a891b071a087c1bb409580560cb40a8805f0dae00d404a91f523c250fc1c183a502561c148fe409582a2017c36b85ef006e00ac196803506520f14103809501ce3d142ae85a30c6218dc00185a9081a100c78982cd0a82153c2c980ad10522fdc5ac8dbb12b5039e0a8805f0dae17bc01b83c500560cb40028117074a45bc243812b076e15d438284dd105230342d083c10cc619849bf833d0fae06a2056cbed180e02b455e409586520f145738c5517d900de7168a9b046100d62f786d700560cb401a80370a5a4fd412a916f1fd252741f284c480bf00ac073802b00ee047416e863d006a17742f484d908f6103c2d28145083900ae015805f228900ae2008229005600d404a841e8453063c01540cd802e22fa015c05f00561b5c06391ca805708a4369825f006a017c94f85ef1d064abc93e92b1060a0e9401580cd0b46468c83a85a9186908a602f825f253e4abc93e943f0056468c0108bc909b60a449978228805717bc08b8e170aba16a401580a320e908a6114855c84db008400e90b284bf017c92b83930069058e63f845f0a12058c20683f9080611746504035880200d2030c25500c2153417f41c387764e220d8c705025500d601a86d3018e017c01a832d228a06c492b9225253e008c36981c3023a17bc2ae85a30056097c2d49075255e028c182927c845300ac83a41c3865a017c92b9145043649f418284da8363017c01a832d253e0cb40e18127256100d6177831103624a9492e82291d3600d48e8422984520e941f992b88453452c233822907a20a72114cf450c4e4a0ca1f88aa83630c4417781b122820b7c89386d704520e940958705229108a67a2863d226a15e488a41b186220bbc02f8229241606c48dd9361006906c6187922104da002408b811d074a45fc70691dd24522164382852b281613a431381b084db09b41e891dc84db0c3c7a286271156485a114c31105de0f241a38023045204741d2826d07e647f2136c30f09b65084136422980460c3c11483d107071b5c2f7855d1e8a168c01586310b52410c20680a308063c4c8fd84a30a9d08a618784db045215740159066868f0d1c08e823707050d1e187822920e200ac032834724f10f2692983c905e246fa1e4c3c9074a0fcc92d43c980460f241e891e0879320944388f450c4e0f221f9c70504d90f4631e8f4486230bbc1e8922118960e94188922887a30f449528c4b074a0c4495c43d198960f448a083a5062245221e8c237023a0e0c1d28237023a0f4418693af18022d8c165882916b21c147a085110bde10321e8d42107a10e0e93c8c5518010d1e5b190f286231c141e842ef80be0bbc94f925725664514912802327e6063c95742ef80be489462580370db6046c08b82ef00be17bc0c7916f27ea09547f483d1067215d41f28ec909123acc3848e350a4a16843cb85a90e720b2c17c828b036e4a7a177cc4b00be4ce401b80bd078a312c08d811704361b6c02f85ef04aa01847f484891d92159c75986a5031e45bc20383d10b4238d42ba879b0f9e1e5c1c187090b52002c12282ef07e6076c9128347228a081c415831111c60a0462a4035806a1572215d1750042478a134c42b04d10e9e1d3801300323ffa1d3d027002242b21cfc39f204e00548bf439f803e0e7a134c26924310b7e88d80232281))))) (q (q (q (ReplayFast.packedGroup 6 0xbc00741f7805e0b6c38586d9250649e427c81e324fe1dc424786a883d3006c0f09282814b01d493e4087805e02940f4844503ee325c145812d010d03de8d39079092250d2043c275010e43cc07b812721f5021e36c82e70db2021c20f41f7888a07a4052802f04d604b413a84470db207dc95282e785ce2e2c2d488ff187109ae19d807b02aa09ac0f092a5065e41ea19dc2750676111e0f090fc867709d40f0833b254911160f480a5005e05dc910812d219610fc00e8c2c887f0ef491441e9814a1b6401781e9087e0c8464b81050516170403983c907f30cdc1fc43c9a1f60f248d34087882a2e6427a931303761f7c2664073a19648a427a82d722fe006416e80011d7a14ac42194b1010e01cc5f1443f814a07a40bb84c70622086c0f58317a1fa0a961dd80ce814b0a940b99225192e0a2c36c802f03d2041487b92b100363ecc206888f043606fc03980a523450a960bb82a5284e0eec06781e921ed0a96a138311043509ae011801f002a09aa11ac847062e03e411a82a51586135c5db87008317062c18880d6886f18f40574421907a011a20fc3bd254510665ff846c882306bc941440d8776114442d40978922025a1bbc3772475101e2588c7c82e705cca1340fb81f6300a201d3e30721003600680b78b9602da200c2d30e350b9e0118b8b05cd0ffe36c82ce87f34d6c20a43f389e22d2a1f8cdb10a26189c0e343e58e0a4f121f1c62f0c5a0f5e27581c687ab007c0dc43d1a6b62d8c44782fd194a3eca1c1c6d90219081647784cc82b7358c1b8815b040a2e349b741c780120eec109886d036505ce01783210daa358c0e985570e0e530c0e38be902e50a96152838282b706140ad8dd0879306fc4478816878303e46e243b785a232121dac3bb03f90ece2cc80e883c70aa40f18f46874b123c248908e87270da43d343778e760dda1c6c02900c90d1e08d8346870f047443242ff82360bfa1c1c063172e09121bbc17706df00ac91143398c5e519443a933e8663339c9f082830fe90cb699081ae845b16fc19892fe8317046c1bb4129845a0f841f8818b0252167218cc51711390c3e08e82c38c7a1af2094c637048e187c0bf40ef91f604a407742a789d64d020d6c48f1e1105de0bb81ad2456488490b811b023a045c0028009237645fc8ee8e0d0af252c4229882b24164db440e935b223623fc49982fd107a22b40d792250db20a24a0c8285260a1c1414580df24520d740239319244e412c865823581f2001415482a71f3105de9158177242d08ce2db8b54841716dc46c417784660ce411a820b0466131c0d6911b061a48848dd80cb04360b0c0148177219600740f042c384760cb2105c233046a082c1618627061e0c343af87e31185082e11a8233035a0dbc2f9820b07ae291420c831886df488411d81e0846b08cc0d6836f02aa14bc11a81ca86df48841e6904a8673040c905432d8a5e07c4825423583ee0f8a119d22504660cb40d6823506de0ce416f91bb2962114c8ee433980ee18f416f8339003a0ecc0eb8e0d03ea432a1b7c175084d08d611a836f0c7a446c6f88fc486730ce42d3436fa962300488d423584660cb41b781752096477424894b125aa136c5fa888124160bf42e8852b005e530c2d382890c6e08d21b7c32d09de18f41b78155219604ac2d287050b522fdc914436f8c7a0cb4825827f892202be2d380af0b4908ce13f9225035a0ddc1c18427044e08cc1f1427fa44a09fc1c1838706dd08ce0c880270be60b0c464863704650e1e1c183478be6082c1618957148909fe0ba827f244902be2e880ae84ff0cb41a383770706412c8ee911b2416124413f8940870718f4161437780ea00b4007436fa41652c496a4347a84e0d1ca58904b2236124429c88af27110d1e0198168867b521c23d43398ba230fa196c1ad24410c6675d82a48627124410f41ad835a48aa188c02f028106b60d6805324490c3e081911685ff1b6401983870be63c520f9c01926ca07cc5fa42f18ba23142177c68f0d12314216ec4f500322f420fed31900224d720d6c1fd0e0a4f140d641f38ba207ca166c50d284e17342308c75268a1c9430c8bc283fb1704115922905ea485c86582d7219645fc90b818f07c20f14a5891dd03fa07745c441ad835a48aa155c2d71d7906b690582cd01020b3490b9229035a0c1c8bf82ab2962030c9b690cb11ce0e7a155c3070186432c76e9345091212b4222829d0556446a166c467098e028a155c539061e11b416288e90fee108214ec555062509b63e58f3e84bf0c1c06142558a164bfa118d0cf02aa413a051c0a302fa489203fc70700e2243c35e807f0a9d087e29c88808187350c456869e81474894061920b09de488c913922b043e446c90b811d00ee18f49d69221091e0c1c051904b02aa432c44b92290e0a1af2051ce250145087e913821f2442123c03c812b0e0a48a20d5c52b0531063e31e811d2759030e91280c32445062e2df83f1194103c6008818a8187482c913922b23ba03c488d8539061e06ac825821f2442123c0c788fd25ba4d848dd8371040a030a10fc539244e0c3c0d5904b043e48a4382850b0a2a1044232421f978201e2078d1dd2456489c10f922101e2045c706823081e3488412a90cb02aa109c825829101e2485a12ac01d04634d6c4568941242d087e9159227043e) (q (ReplayFast.packedGroup 6 0x10a058c00b00860474a3a85bf0d6617040c785d120ea030405892ae8393049c09c41c3823a30f209cc7cb0f3e0a0ca5e410589224dc49af832508d503260e482fe816b14c408e81ca80b318f408e8e250191010e02184270b820e7a021c2a700b2445400583832086099c41588ed008647d403e822103d247fa021d043222a010c1bd91fe8087300409c804305cd0166153800b00b2404405a914510424b7c082914116960f34278914b077a4522082c2cd0daa04140d49148816b0164153809190424b7c10982d307ca452202cc2a700160164233882b26b623b447f88ad016a070c04881a907920ef471888e1256502d641588ff08ce16fc35985c10386381c04280b106d6130c05a86a718f1070e00a907480b3002c153882b26b623b4456831700b21b640d881a9067602440e192b90e0e21e202cd35b115a41c410982d300b241e218bc22b03220dec18b43d18a62124420d43c9802a4ac21b5c015255d02d624980b514c643da19dc3c52546114487d82f5105212440708cd913c22b620e1c07111da119c0e18f410a5610620e1d2a325724ad43838c088123300403e8c5480b34d6c456870505960b447ff80710a26302483b869b038641ea021c2d31b2a3bac04888a500860162173cb59049620a2048c539061a02446ca42a7a3d60a9c89a42cd8372452a153c00b054e49f4164c82b11fe0052153c00b20ce0a9c93c8491043e0dec94142a786f6064494140b5892602d2149c70701a907a63839419065d06465e0821e816b0a4c0f4407d8a7238ca00ac53111c1002e1b7802b24f6450c1e492a705ce0b3408b800b0ae601bc09a90730d6600549ad882b103a4a7445688ff109202d416492ac801700ac1e492a7228647dc317800b20e60054153400b805632248a1927b07924a9c8fb862f11864ab436a82e7059a045c19d929d00460e8c8e4800b032201f219dc5c1059b0b9c01583c9254e450c93d91a1003e0b3408e806f26b620ac40e88ad11fe212405a92ad070e4a74164c3bd05910b368d0801f254e49ec8fb83a305990b9e015927b21ea0b441e492a722860cec1b5811d05ce41cc62b84f507f10b9e36a802910ca0b9c94e43c98056450c1fe811707920194038838d006641cc8e480151ad20f5441288ad255a21c438383d10c7a07d448e8553081d0f4693d91f71912084c8c282d30c4e0f421fec02b228649ec8d0801f079201c49ad88ad07aa4ab438383fd04260c3c8fb43fd85a60fe61de92aa87ab49ec9ad88ad061a300464493ed0c7a0f466d892aa879300ac87a833b06f71b5411b436ba4f643d464480ce867749ec8a1813925590b3606b91c8854f49ec8fb8c89104a10ec9d040578b9e13f4358805707e90a8e2e183d284d7177c5aa42378e0e04aa09dc033027508d65b190f483f34a945bd92a283ef00a40f141e981c22ab20adc023003643fa075c02b24f5022695792b325624a7c9ec9074810f008c00f91aa80fb0dac0fc400b83220dec00540738db20b9a023c289005e021c0048117023a046c023921700e601f41908c97260a47148cc90e70516037c00f8361103a1084833407d80fa021c08e84c70436011c90b811723324a0c317801f156101f6023807d02e649f203ec04724fa1b64043804700e6439c08d91c5242e506408b8009051200ac017870528420b3411a92792506419c044828b052649fc36c807d0d6a2d52044c491233233c441e883f11ba24c4064835d0b5202c493f4073808e485c043811700e6325c093919905164a046a180ea80e7011c90b801b010e047403984c7043620ac47f841080e7011c90b86d9010e506408e811700e649f400d942103ee09aa039d27d003650848cc91eb05b6208442282a725fd011e36c80870236047408b8009051200bc03980890642325c09393050516037c0ad81e906c20e7c9ad881d082a20f48e791a7008e41e20f4c3f921f5056e08e817304360c8408d8117051246ec8bf9225219618bc1b0839f02b6412a044c0730db2021ca0c811d02ee0224263821b0e1207a411b82a310564d6c41088ff115a21bc1f142a3865a43f20f4c11d098e086c0bb811703d231d428f896d073e4d6c41088ad10de085631781c683d343f41ea90ac811305dc03986d9010e506408e8089046e0854052811b0db250640f4811d022e0024144802f103a20f4151870504364d9c26d82fd050a4c141b0828b01be011c83a42a3805e47f495184db05fa0a141b0828b01ed085611b86d9005e039e16982cf18aa3af2044c11d022e022405282cd042a1c22052d0f70e0a43ea044c70b05a61c2416690ad16b2007c75e4073810e047408b8009005e01ec04480e7014a0c8464b8173024e0a2c10d82a3081a01ca151c40d2449029636c9419023a05dc05282a3098e0a9410d42a3819e20a41dd8705265d022603d8087023a045c01782a3098e086c19d8321192e049c145807301120f2219dc07b02ee006c0dc8316857318bc1db42a380f6021c08e82a3192e05cc093828b26ce489410d801f08190a8e043811d005e05dc05280cf10520eec12a932e83d3472c382934e814b05dc00d86d907a1021e04380a503d2485c00d8c9705161b6408282b92501029604380a503d300bc15140a5814a021c0f49216854704b4873426b85b649e483384f90922399c1fe887f054649fa052c087014a) (ReplayFast.packedGroup 6 0xbae24893e31cd62fd45a588e30a56174427584f908b216a42d1800909ca033416040979e0e0bac6a5809685d705f4941849101e2087c7358bf5169649fc89a852b0ba213ac0748f2685bf047421b42cd81d2169a160c7050e0e4ae2100d1fb010247f20b5c48f05bd052e16082ff02d6052c10041a180e2141c5d3414b861e052a031c2611a9e1f24031416b859a0db417d82ff01b638aa0a5c1170b860db441b82fb05821724175814b034205aa17fc5c306da1e9a04bd06721ce025c93e42eb88e60bec16082ff05d63fca192c5f312a61e6c3de43178e0a02920f8c01703e10c3e08b85c306da0bec6dd82c1029605bc0b542ff86da107416042f18a6214d495d42e98596344a173c081094d0b7e248906e859f07d4037945b16390b361b382e904c90b1e1dd862f11a10a9e08b80ac84734d7c98982a6817f08e45d980651e8202fc38f42c384e614bc7d042bd857a09ca160c1170b860dd2154c37f228d0a9e00e84f31c4e5192094c01d0251012e00b804a820344d4080928085071104130423987ba3d0438f8e891b6107be0f78f04846f007445f4221a6aa20b43ae41f9a6aa20b456083f683ef47ac13991fe83df4d3422a41eb842644520f4cc491d39079e139852f26e24c4c61241e3864e4c120e6d2a920e62e8c95641c386e206e636882910926156469b40b9804a0f02018c44d006100de01b80b8808f011c00541b7804a0e520cbc11b18b905a62c683568037006c88d4129a7c6010a00dc01b06dd039e12a8128803705dc0b487070036039c094c5bf025106462df833082d305a400d92250a62485c18288a10386086a0b4c00b241504d629880448037006c90b40e7824e05da00dc02b003602c60bb8376803700ac911800b0da2006c11b92248037049c90592212452006c76d84f109123c2c586401ba442489c0339228802b1a2411c400b8016005488d80b10036489429881351c1a08ec00e8c1d219601bc1c1921701ce22846319226826b005400d92250162446c005817701ce489c1de922901820402073c17700ce10fa05ac48f03cd02c600a911b0016488400d808d2449029603b830e812320ac021c8e311da3cb200dc00b002a0dec0bb4015802a007c00d82df0b82443200dc015003e008c021800b003609d48cf8c1d00e20c6c94f401b802a007c00d800b012208ac046936710c902462e090ac811b14c402bc5bf25fe07bc2314015808600a40058057002a45040469145226a024408e857300e64282048c6d9228a119c88a862f01ce4dbc8a481271c3d023689a80910db244549f785730c7a428409585a50e0a16a45fb914880b31b3c0fb401580b20ef4058800b0086016400a808d0ae60474385802908ce387c05a86cf05522e0459e841306560d2c37e8489014a21e205ac573023a1c2c01486d90256029424792af21f201cc93f40a588da25a447685a90b4616942e88627261a02945c5927c8163002c0218057002a023405a929e811b00a403e401580b20ef404680590016010c23383e51c3e0e0c41588ff01620aa45c08b3d08260cac1a58e9f0912087c00a92b281632074424882b11fe23b409a8881091e4adc05892ae811b015c952805723ea20ac40e88ff1092023494f80b124f102361f280598016015c0218059105623fc04692b10a622f4432e90fb0ae60f2410d40b1861a0f2c600408d905623fc9ad88ad005202c4080927d05a60b3c6ca93b080b30164951928126b6223c0b492b90daa1c1c04686d5250243ec40b828b1a820bf45b14169a6b622b441588ed0a723654782888108a24ad424492d10719016601480b100b21b543839419071a20ac16788e321ce4b9c43c927e80b302c441588ed00520ffc02c8135a5063c1493f40b1a4f20b4c9ad888f115a095c0fc93ed05161b54328408da8320e32044c53112c9016636781e280af002c02b8059077a452c1f281b922890166021805700b2022436a914900524d6c20a913481134514166800a80b3015c021808d228e08ac1e7837b2296452438192fe80af0e1c02c83bd001601641f2805703224aca02cc00b00b20e0c9ad88ad00ae4ac40d4927c80b3002c02c804280fb04740b440598b7e0f84231805d091218dc1788bf480af20ac47f88ed1c25010e02c8043084e0e7c5cf81350276015a02cc00b00fa404402c80890162391c8a083bd229213c466d88df25be4d2c495913505a61334163840081630e1c021408980b2131c005807d2022010c2338e1f023a02240f891408113010c08e805900fa452c0f5800a80b301f48a28043001601f4808811d0c7a063c723914100b22374970827b0b4d01f6005807d016a010a03ec089077a010c08e80890162002c2338197036e12440e68e31256601f44b488e90b5223e42d1927d0ba20c3461f87e30e9507363828059123a237429581cc836f0474082929e832f010c08e9075020b01dc38282c28113002c02180b50111030647a9303032d0226058800b0086119c044811d06f641d494f92b1092249f41698c31255e04e42d485b7068606da044c0b10016010c233811d03d2030494f8e31092204144b489310b5204e404440c1823a18f42d385d1018211c4237853909224a92060c8e511d24c0c96f8059018107a608e907520f241ec31e85390b4e419c2e882d3058211c2060c1f924f102c600580b10386))) (q (ReplayFast.packedGroup 6 0x9cc456882b11c623fc06d811d018e124466d83e303bd031e12080c72085036e010882b11da11340a58c2d20f2473c65a80f70ba20a2c11985a2807b036c013844d0082052c012803d226a04d493f403d8042108c415935b104a451c7678ed311c622b41398871091e010c0228457092a4fbc20583d6804b0e9c0c180f9004a02749bb83970079036e013804101b649fc8338395238a0e9c08d91350a6207c206dc02100f6052c133842310564d6c412800111c624cc44c885f107603cc06d81e505da0d641b483631c8203ec8a3804b202103ee218802100f60e9c6f080fb03b604740978043055206148e640f3800220ec9ad8899105624cc47180f30922012c66d92b481e741e41ad907680af20ac03d80bd023a0f6402182a8804f010402b802724f204cc5e982ed0562052c13381c523ea315431780f3074e06e2099d071029610d4211935b104a4504456827310be21c41d392a5238e1b240a98beb094e0d641b481330b5204e49f0811d1eb208548fa402780821cdc18c82b125fe16fc01384eb07da118c1c984070f3e122453486ed02e206f45f5870905ce404468b822c80af015c1759279254201040a584230002450441d83a7238e4de483881c503f10bae02b80410296099c21a8013038a47d462a862f01e607e604e81f881e749e462380f3228107e603d838f074e0e6a0e2d27904ce04740c18c47228207e4031c53111da23fc0e2895c80af01040a5873710ca1acc12992ff0b7e31d405e822d00ae046c0b4851707da118c416852b0a620e4c3cf87a705aa130c1d58c7900c217ac4008c511b2e44d470f911518261da2020c041254e0104031814b06da43d494e84f3183207de056811d23ed022608d82ea8083022402092b300c64a7c87b823724f901060448063253e025c87b812701e24ac402092ae8113052c031822901120e0c04b83390296018c11481f706750e0e87388bf21f90d7e850853102a602d487c433b89e620ac056901b11fe047420b91fa8673018c04492a5070649e2044c12701110cae3e783da8113018c1958097029608a404492a32502197411b901b08464ad48a4818310520ce40ef408980c63964195814b0452022460c882b11fe13349ad88ad127631248f5408980c60cac0a58229105623fc04488e3012e0cec08e8ee88657025c0a5822921f643cc72c90fb185a3764002811b091e0cac87c406386be018c958927d21ee00641e7c8bf0797049c959435f80c60d7c00c83cf10ca4bfc08e84eb07950f3e031835f003220ac116c8ff11da08b21afd0e721ea43ec0f3835e855f0abc71c43cb983247da031c70b0296219435992ff0b7e046c231858b1952149c35686650f3e4f843e185750986018c1458c510ba216fc2318489079600644158bf512661bac95443cb8b7e118c24490f521f2328c70843518a06197c1a843c980323ada1e0d0f5046e4ab21dcc02b02fa4ab21d3c11b005a110a161c423228907560368f7c813b02740aa4179a28231540ea406b891e0b0a013c06b17a62c84013811b02f10e560098f3326f1070e839810320f50706148882b038223b449981c28707052c0f3827304524d6a19dc33b0306450215fc531057d085e0098019200502fe10b80be833f3c1c0cf907e83730acc05c80250655067e78380132359055e35a819e817f2ecc05f871f03ca3d040ab9398802340ac00890b0828b123c2788cdb028a23741b892e1124a06e204acdd1103a3af442f883d01290dde20e83e91bbe37ac23243238042108a178c01320f903ee036844101f60912085c46f08e2042c2478d3720260bc483f42e78646157c401876880c309142208060845308a4856802121e507de5e982b303ee0b9a1bac08105cd0db61b690b1004243fa1b6c01d003246aa1b5c2b3175a2f4a1adc4f111050d462328463096631a20c3c18705662f4ca1784b51c52321c3cd835086570acc5e9942f1a9e018c3e483a918090bde159834517a50b9e1598bd301e20d120fbc0d50e421d420f9c1d9217503c61598bd30f96353c5b283b905ed025e04b80f120ce41c4015814b074e0cac0f4c8bf20f503c604b81e903e6439c0a591990b7e21940158953023a49ec19591c523d64a0c0ee80f100a60d6c93f927d06b20b9a0f9c02b02960e9c04b81e926b609cc19592ad23520d0c87e86b30b7e050423181f7091207ca1b3c02b253907a60a583a724f243cc9ad88ad105624ec47f8273254a05f4093929f03d24a8a1abc29109260e72195c17d0b7e219497f8463023a162c19585270c021ab46288f5709850cae97f85bf08c6162c432811d02a60cac1a5c2d509850d0e211914a86630eec198433b98aa47d4198c62f26c90cae28d89d2861f0fb45eb879e85ff1c1c3648bea83e70eec0f942d58d4a184c31f8c50839b1c1428582d48187238c49d8b68812f025c061802b20e5030e04b814b005649ec87a91a105fe4a9c0be92ad060e524406192d9255602040e642ff89e6388c056934b023a18b48fb42eb8be60b3204bc0971ffe025c0a582eb1e0e419c83a84f3020641ec093935b1c0241e46ec901b127216a4244840520ed0bae833817d046e41ea04bc14b1e0e025c175844d21ce43dc08190fd024e43ec72c8b4a85d71244873817d05be43f45ac92d4812f052c783809705d611345a584f309f2197409380cd2565) (q (ReplayFast.packedGroup 6 0x1ae044803900f9017e12e87cb0d9605f4216807100be300c07e93f7097a1ab43fa806a80bf18f408e805e80f31c1c2ab824e800f00ac04b800702964662003c14b012e4694006817d012e001c006803d04560abc05f814b234e46a48d0919f091e01e41ce910d051603ca04bc09724fe003401e822b012e05f495080cb256d02a608d8226812f001c006817d007a02fc04b928124f64a0c054913500f212242478edd24f102a6006803d017e4a043b882af029602dc93c80f305160d745b589330a564d54469931c812f025c006803d02fa08ac0608021117e00340be80a88183003401e80bf04ce450494e8ae725464a9429c80c6816f14349a28edd0b9608f414e80b6812f003401e800702fa0abc0a5822b030603cc14580610042003401e80bf117e008495c92ad23fe123c4158d131bb224cc6074061a54a15448fa40078056052c00391a5001a001c0be80608107084431e8083176e2f0c14c4061801a00f405f814b234e46648d491a106ae409a003c02b001a00f40a580bf04ce04241b48363012e091403089530be6046c1c28325000e05ea04bc36306d201c421882e305060d4c60180a1010718f408e8bb706790186006817d007a02fc3c78267021239040a58267007a003405f8109137205f411584bf00c2249c041829119022ce40c291cf0ee24742030c00d02fa00f4115806124fe41dc06692b68107052c006803d045610d40be81e920cd0186006803d017e4a8c838929d24f24a941ab92a0807b0184006803d0e0a4f9a030c03d029601848d091990156052c856803d001a08dc139919f26b604840a3842480c3003401e8061004202040be80830152025c11b927b24fe4c9c89a40a986864a0a041c00d007a1c140528061004202040be80a700ea020c04b823724f649fc24784290089025e45f90e68107008495b90fd25063ee47de91ff255a159424783bb26ca01144718dd9092a102a030c03d001a052c12a8229008222fc93c403d810600340be809705ee00f40a59199234e42b48d280612351020e006817d012e0bdc0a5803d2332469c856919f2352469416b82d906ee0c1c3b8828b015209846a788bf09d6505c0418ca7173900f6015803c80d71f342db879e80c313e4646403d807a00341ba8096807b003404b803d00c201ac060927b24fe439c9409283091e13e497388dd11be249449588f28183003404b803d00c201ac1e0814b001a00f4114882b26b6238c13992b9256e4b9c87e406ba4f24a8c879825f254901860be800c807b4bfc1a886370bd63142006c00d00c200ac0a5800d007a0304176806b17a603ec0f2828b0e6e46848cc919f204e0c2c24891a90d3607b4350406b82960034060803d0e6e46848d29199233e01ac0a5800d015600f2060c02b029600348d090ad2332025c060818717a6467c16584f3299203c48d440c1829600348d090ad234a030407f919e8183052c00691a1233200f40f380ab824e46a201ec00d007a01860a591a2807b00340a591a700c202ac015814b001a467c06080fb029600348d084f123320af41f991a9204e1ffc01e8e4f06124432060c14b001a46848cf84f1234a019c8868025204e3c34297814523510186015814b001a46640558191001a052c8d081e7235202ac03080268157052c00691a7015600ac8d040ab8296466485682bf012e44340ec818322ed010609392a4801b00ac006804101561cdc94f8021079e49f2055c0ab01821c2406a409d8d960272060c00d254e02ac006804125624abc959877101824a7c2478079228a0034957804102960e9c01291cb20ea4de4061c84104e1030695992af029603042df914508c6122403c40ab801a4a9c3688041018603ec3e587ff0f761ee41b885d1015601040068191253e008440e40c38186003493e40c3818604ba084c26506560422097c00d253e4abc097907500420034020814b007a0b0a097c0210381030e020814b0186018615786d110ca4bfc2df8c7504a604741f68517072602140b4824700c21ff42f58c510f82137c64f4101868a098207dc2b108820a0c13282ad188503de00980948197008445f40c7844230a2061c0270081030601e8026813b0f7c136404d823a018a01ec0f900da0abc0c180f3013a0acc01292ff0b7e0fb41c994b71805009e43292ff0b7e31d408e85170696118a006c02724f600f4020814b001a450c182804b10ca0c8c1b3400d855e03cc159800c809704741a680cb23ed003693d803b00f601b41c0818301f200941d38399001a47dc64492ff18ea18bc1f68303072607fa01ec027008249ec839807b007a0e9c8a190730026108a01ed27b0026472468b8001103a4d6c0c288e3126624ec41d92d904e64ab401e92a902a64aac0258b692539012e0098865012a0474644403d8522012c0268bc12539009e0208027007a031c5e982ed05660ac4010814b01e6030c08080c12501030e0a582b1056603cc5e982ed0042108c41580c3229103ce1d380b8818f00f40138041018e419c24880f3238a0e9c08d91351db64a040f2815305160c0494140f3a0ce124407981e502a60a2c9418cf10a5e0d02079d06707e64a02063c03d004e0104010842326b609cc06383a702360d0c06dcc2d02a64522063c021000220ec9ad8273018e1c2c0f2815304820a2c0d391d0818f0084412887126b6) (ReplayFast.packedGroup 6 0x25c16582d30342027488a817d1282452a04bc17d01450236006804d00d201e402b807700f6008c133935b10560cbc456804300ba023416582d30342025c04ed36b10523d046d881271d09025e8a480810551023603f80a280ef008c08e863d0b4a169c2d485d11c0222dc27581aa80af001c02b821b00f201a4006804d00464d6c4158821115a23fc437821305a601dc1f1902f228901de47f8043011a049c70f88b70ba2169c2d186271e42133c3438e4f255d015e0348077023a01bc1088079001a0134011882b00ae0b2c169808d1752049c70f88b70ba2169c2d186391399023695880632291015e9ad88ad023a3f4499d914500ae036c8a54077823a003403b804c80f301a4006804d0046099c036808d01060274002811b022e029404b80f900f202ac1658c03085a10e40f140ab8046020c04e811b022e029404b807901474d6c75e88ad26760eec8ff409782fa025a04ec08300fe0554011832f012f410c2bc907a811b02346dd82fb012e045c089868302aa16f431f408d800e027410d806d004620ac9ad882111fe223c456886f011a046c05280a301f202ac16588f103aa300c27583e9117a508c70040ab80da095c14581b6814b008c9ad889900020a3445981a3291e0b4c05591a681470f8c83a409d823a02360aa807780460cbc83a81c3185a0e2a034c04d001a027403b811d00d101de011808d01460b4465c8fd1115a07aa034c04d001a008c046809d014601dc31e81050d7a169438385a9004611345b180691c01028e8508305014a047405140a596b24db2051c10508a23f4204ec04d001a027404680a3023a0292051c04d001a027404680230146029615293e3019e092449d87dd1de60802051c075042218f42d28bb70b522f0c97984e2813b0234011809d260205f42bc90fc813b0234011809d16b220ac9b680431d7a0c1c12682d30581027603a8105042218f427782df03a62edc244848f17864fec87c408d811a045c2e18dbb0ba2028c04e82d1015a45141118243255e072495940a3811a045c01180a305a202b468991f9030641d410c8ade8147023408b90f70146049c22890fb09e20fcc0888b7d06fd027601190f7014642841af830500c611446da408d8046001c046821b26b622b404e82d104250276011935b115a028c109812708a10236052811d013a0cbc04640a5a34642b4279810305a22df48d491a5021e049c8d3409d823a0272051d0f7020643f204ec023013a028c6a1888e81470b44011881725fa096c1458359015a4abc7a380d11eee341c25b85eb0df5027687b8103185a0dca046c11d20ea02b47ff405d96260594821404d800e05dc133805d001a01340039225011a006c036844d1b76045c11785d1084e2efc825409783ea060c08982a2811b001c706808d23ba20ac9ad882111fe22b443783e302ee30b4021922902a6489a046c11d000e38340bb8c2d024e48a2026c00702ee099c026805d898e0a4c051404d801a001c8659225054e003400390cb244a02b408e805d0435010613582cc801b001c006801b011a450494e8041009a4a8c38280070036020405292a1051e05e2026cc711f920a3c45392a105261b2c08392a480830034046914104ce311c003801b253a4a7c29888a123ea01349518103008101367e4882d00990236003800d00360274182808d016e4a9c04b92ab049608d205bc08d016e027204bc08d000e003400d809d0b82025c8d040b7860a012c432408d813a00340468255060a001c00d826716c6039c0c7822b0e0e0f1431a845105ea0ca4657408d813a1704003800d003602dc2df808d2346007c1e589530a72472c8ce88b702b209f205bc5c1011a468c04b92b0813b003404e800700361704886801f04aa08ac0be8451052902760069143228a001c00d85c1221a007c081914b024e45241698d1327de219204bc01f1fdd024e27588ad10de071a03ec6d1021901ae18181db0366050c43882cb11f60812030c6cb04d90176003917f21960cc4912403d80ea083c31883ea804f00b40aa806d0422089404985ed0bc2091c07e8678801b001c0068019004e0474969817d18aa4b549524027801a006403a80072442009c17d8dbb045e18dc318863d0bbe41c42138c55041e0a345cc92a2804f001c910802700760e3c16880072442467c00f817d052d009e003922120e20a34013807f01060182013c007244241c418e90f280330f8407392ff09ae140c6288bb70e5d00360068019253e4a7408192a48033003400385bf0d66254c013818310ca4bfc042821b003200f463c85eb18a226ac6cb403da1fa43dc02990f4804f1acc2df92ff08c605042c5808509863d5c0694019800e0a94058400d824e003436880070032009c0aa818325a604349518d2d2441009e00c800725460cfc9104019801a01b443285bf0d664bfc0c8811d08c61474013808500ba03e41778678801b049c3688007001a4a7c87992a3244239640ec8275021a060c838828d17321f740dd400d800e170443285bf25fe0474275810d18d619943d38359001a4bd48bf92252452006401a400da19643dc22882c6800f00ac03e800d007a001c0a5826705fe03ec218842d00e202fc17b810100d6129c12e8bdf0a0252049f0407d807a001c006805f829602fc15883a703720bfc11580fb08620404253809d00bd)))) (q (q (ReplayFast.packedGroup 6 0x4aac7fa82d31732339463d828b20e60df414280b91b8a0bf487a80df11450176015811d23ee18bc08b91a1003e49ec05d805d20e635a471180931831030e08b918d0056495400f811d23c249140df8825115a21c4061925d0352496c1dd832d019e495c1f890da8187045c8c6811d23c249140df88ad024e06a492d40518516098413186d900a102f63b8848f2606248c49a845906ba1b9c2d4828b0f8609843cf82cb0e2d014612e828700a20a12026c02b04a2014c94e804724a6013493c401982360062055c007242d009618f80aa8033014c8e391690032472c06180050116011c29691cd004a3a6c36a8e831e46473a012c053238e030c0458005008e14b48e68019239645a4010848f14c6444c08b802b0a5e0f346df903709e6009485c408b817a46fa00cc0192662022c061c02b2391022e05e8467034a00148df91c722d2011c08f80210a5a4cf4247837b0db23a6c04d8eab0166087c81b91cf238a022c1da806f261502f602b91c4813f030c613400d800e003490b4099805e002a035d285251e1fb48754011842e004202ad07301ee4722029c02b0b821acc2df805300324bfc2758055000e219423183c7023a184c1e2809f24ae463492291e1077618b43178c1901de373202ac01900aa01ac04bc0cd24ad01ae02a92ff09d600642e0802b070e086c058920b00d602f202ac01900a617442df86b30b8200ac1338047001602f4953922324f6254c36c85eb0bbe007c8e48c7921ea0ae4168821b18f6060c1b8815d20e5014e2df8c5108ca01542df846518a21964a3a89ab023a381c359802b0c7e0b543448053012e033492b809f01a5025ea3a811d1c0e16fc2328c510cb20b5427586b30b8200ac05880970436027c8f040978b8251d408d811d0b7e119427580b100a6314432c863f0d12381c16a86271356094c359802b0c5a23ec47f8871105a026406a809f248a46fc04b83bb05fa461406e802881ab034c9054099813220aa069c9b7001502f68c6804723410266128839f066e007c42b8099231902c600380570436485c8cc806b803e3062029d475023a16fc23285c10056014c058821b00d613ac05e862d019b015c93e40bd91fe20ac02b801f233101ae0158c5128ea04742df84650cb218fc3448e0705aa13ac4d5858b0912094c359806b0e121804095817f0dda130c42b93c5224e495c0de925480d751d408e8053043600ac2e080b118a216fc3138b7700d6011c05dd27b23420edc87a406ba8ea04742df8b7700a6086c01585c101621194275925700d63062029d475023a381c2df846518a2196416a86b30056001c04f9257000e00ac92a805324b9027e2c5852d01c6130a04cc00b027a0a7c68a809880df0a24055405589ae039a027c1850262374201cc05724a900562e186b107ea0ea405e81f500de045400a82e10faa02ec2c781d117aa168a00ac1f5002a00e408983d2807300540fa803902760f4a01cc015022a0fd405e802b007205bc2d14015822a1ac41f382cf0c720fd405e81f500de05540a6804f00aa066404f8519002a10c441b82f2802b0efc00a40bb82ce07d403782e1019a02ec5ef93a508624cb2066c11500de0b84027800e8197005c1e840a3835e4c541094085a75e449a00ac1d7002a073a001c0a30016052c0148211023a345404282a10a5a35240f28d4f04c6000c21e820305763c3a051c0e300150216014811d020a001c8938bf1029621941f7802b010a16a441580a3202a4064021901281470004981802b014625648a640a3903a4b8401580a31c3e11b2042c007224e00a408e802b17e204140a5886507de168c2e8881d25c2042c8a14029800e449c0158029001200142968085019616fc97f84630b16130c3568e0305aa073418740cb8056450c0158029000e449c002852d010a052c08d8d150336022a051c49109264542045c4bf27de443488990111c8e06141e2913507762d6a042c00701c6449a014c14b000e449c0658085288204f414f802906c6003c051808b1b8902160159143029621941f78085228202448a34085800e449c30182a110ca00ac062804105260212065c007224e03261a386d901360322063c0c901ad03063b882d709f200749dc40bf9fd6002a05bd141276e4a7a055cd1505360a0a052c11b0415026604c8dc48147371417c8157107102760a980432499025e922816523c1012e011804a811b0f0c147835922e1020e00e8021215501e647188ed02360474247846f08b217442d485a124ae189c24788ed08da14ac5318f2302c614bc03c8d972262049c8994079a1c6049c8724077822e170c09c406d81f201b40c1836502aa046c03b8df706c101de1a48327085a3752035c251003e314a034c4f905b60f2202ec0f900da18bc1dd806a80af00ac006404b8036005c00e8230801b013402b805d2286012c9538305001a008c0268fd126da0b4c64483172555012e006804d00ae01748a183050096008c4158c2d031a0d5202ec05700ba0134006802300d243d40418c8925aa0ee2034c2d118460ee202ec00d009a015c953805d21ea008c9ad882b104222b447f886f00d204741f191f680d3008c9ad8899070230b414692ab291e0d3a02ec00d009a015c16884f3058e07da02bc04d000e488a026c079001a0134034805700ee008c133935b011a22b408b80a500ba) (q (ReplayFast.packedGroup 6 0x478c8ba842b01b620ac8f4804302a6479a053c053005e3d2464b806d05160a840a58efd23ea01248538ff9218a505485b406b8022027c01b805300d60ef40178f49192e01b4150814b1dfa014c41580a70167028402192b4814f4a8c0ec90f280d700dc0358007012501ae0088037013e049c003806b014e00040509272814f01240038021002e03cc053862705f63c1c02e90aa814f012426688fb10e2008400383bb058e052c0d982cb1e0e42ac0ed81d480d7004404f8037000e02ec0a585a90c5e01ac78382b1037101ae415930711c624a4079401181de02cc04f80a7006e001c39d805300560ef40178f49064201b4722814b01860044035906a8187480482290c30fda480a008c01103e6476a008c3bb002218bc9b6882510420eb475e887126960ccc0da862d0cfe08242b783148167027c01b80070056495c8fc928d077a00bc7a483bb258601b484381fd2205027e01b8007005602cc04f810524ae47e48ab91d7251a1b5410383bb01360f140a590870186041c8d84105813e02cc01b8053005604141de86d5013632240a58029021e042c8f6842f182d042e04d814b0056043c64483c523ee030c029802b021a042a087c0530056474c8ed843301410436029802b040e2cbc0c2907d01b6422a085d16d23563c1c1d14105813e00dc003802b224e47948e0810502964642082c02b000e4924029925f00420e8a04fc037000e014c082927d013e449c923831b013b462c01085650139027e02986d50136052c217809f0051041e0c28b2e820b00dc003810523f2478402983bd0daa026c01491fd23ea032c8214105816600dc003810524ae1b5404d83c5029641d406180292396468c0c282072791041601b8053020a1b5404d814b086a0b240144105806e001c893831b00a6494c8c68021013d00de02980370036002c082810700ae449c92b809f0046494a083c105006e006c0299279004620ac93e80632269027604e8106820b00ac93d802b006e002c01c40ef805600e493d403780a600ac01b83bd192e011c1458c8906de4a74023802b009600ac93d8b99255500de0298105024e03bc085803724ae0284909410b8056041400680ef824e008c077927d021302849404107a4ae028492740ef8046049c02b80ef24ad041602992790207015c92940c980564a4494b80c921dd03fe1d980ba81c30a3c2478c1106ba2394498891326be1744070828081fb00ac8a140fb851a38cc39688e50b52222479c8d0681f30a8402040f781424aaa04fc531013d00de08c805d006d03ce278803100ba418a078c0ad24ad03be050925a81cf13cc2978c5b16921744070c5a900a1037e015925524a6024692c80018002024206ec00104fd036e000819c804f000401340d5800208e2025c00100950276000809c8083000402040638002018a057c001015d034e00081f081a3000416640c9800204a2021c001008502d600080b48187000420440bd80020e32039c00100e502ee00081388173000409640b3800211a2058c001070102b600081e081430004616409f8002072a04ac00101a101960008064810f0004a5e407f80021aaa03cc00102e901b6000844280d30004a13405d80020552028c0010b45013e00085a4809b00042d3400f8002003a024c00101590116000807e8077021c15b401f8192002a00cc00724ad004e15986c91ce21bf43c1836a801312440708048800b000401180908003000402b8117023a00ac006927b23d64664026801f000a0334058832d09e20e2494140058002015c015800d022e466400f804d023a47ac93d8019001205f494192cf226a0014833801301021c1493f840321ce03e412c40138002015c0029067023a47ac015927b001a045c8cc801f003205f494192cf226a01340038267250201b403490e6800b000402b811d23d600ac93d800d022e466400f801902fa4a0c9679135009a05440028009034607ec146849111ca224c295826f08de0bf43a085d101ba027c7508e4f24fd000600c805d0076045c08e8051231a4784905800120b2004c02290db041a07741ac804f04ca098c2d482cb05160f2401f84eb0922119492940458032045c8c6800120b2004c08e91e1248a011492983bb0129011600c8117231a004c08e91e11056238c00484910092341406f84eb05d20282000d245022e46340028009016620ac00088e300a6494c05c9259008a220c29584eb00f205f4272925d0e0a02f492d40b9823a47841748bd28167045c8c680210127014c9294051822e024c028919900420156029927880a3024c08b919900a6024c00280470a5a49fc02a80470032001493c906700a25052049c11700aa024c0598005008e14b400c811701723bec77f93331ba638642ea85d300a64dd459b92e50c9615bc48a40b981660014023852d005602e40298bfe81730064023800500a200fa059c055000a011c2968117023a00ac813904320ee02cc410882b10de4b7c47688e300a6249c838846f08ae1744275821d0b52168431383bb038e4d947ff40b3822e024e029843480ab038c023403b80564954911802b0076038c839403b8032045c01591a1030a00ec08e927b000a14b4954815119120f1402a84bf124e1b640598b5a80bb030c12886d90256002c0238117023a00ac00c8151000a468400f804d24f6322402e92a70e0a) (ReplayFast.packedGroup 6 0x3c1447492df11f24e243f194be807b001c001925a8063000c023803124b5007602480470092004c01e801d00064ad48fe92b9009a13bc31e809b01ba41e2026c01d089a197409292b08093004c001925b002600c600180572501004e00985a901ea00c400980490b3201340be83b2809b000c36580e9012a009400480bf004d01260188013003a13e42d4845b11ba4b84024807b24fa05f4941817d009a17442dd85b70006148c89a8bc300ea138c03f83fb0f961e42018c0490062123c93f4031803a13e400985a908b6237c9a588dd25c200c4a32862704f60132018c049007a007405791eb0c7a49f2009c01d09f2004c22b88dd25c209ec028401380261fa424784910912012427c804f00a21a0c02d871b05960b6c03584c7006241bc90e8007027a4932018c65b000601b4384863f0e7600940048031209101ae27c805b009e00f4035406d825621e43648177000e2f4c82b405b809e189c01e800312724c4ca3280bb00b5004e2478049007a004c49c9313009e189ca3293e100b501ae202805a8027123c024803d0026013c02885d10c4e4f84987805a802701242478491091200f403d804f002618f4035929912a60022035c48909f21012018c031000e180c0129250802741048f791f3002605f403e405ba52618f48f74049803a01246158ef2809300743ee82aa807b0074001803d250213e465c800117ee376449c8b6724fd00f61dd8057003a000c68980cf00020b2c16b92b52452352492d403b80d201e41724003807603bc0018099001602e401d802b000649ec9118053253a1b6403681b1254d000e01d802b24f600ec01586d90136014c94e823b024e4ab401e92a70092065400190f4803f062c00f403b807600ac006805b2416014c929812724ba052c8c6802100d6416403980190a5e039c86d93cf016a4962039c05324a64634010808101bd01ae029803b0056003402d92532416052c8c68021024e49741bc92570102024202dc02b008e016c0358bf10db200f41e5809b20f6034c70f806f009243f2035c04701c6016c023823b00d600f4056907480d7016c11d873b008e014c015837900d600f407c92ae80d7016c033c23b0001016e0238053077a4a940a58067053e10d402d406780a6011c0a581e504520ef4952805b815a0f9494f400380de000a01dc05b00ae00ec93f81272506019c244806b226a03447a385d1051603b2035c05b00ae014c93c80670922419c01d927f024e4a0c02e90e701ce020493e406780b6015c01d927f024e4a0c0299279004602bc06880810c4e17440668163261a14bc873913501f60174833403b80b6015c093928300a649e4011828f091e048c0f7927d226a1c1403a839102c24d1c0578931007616dc046405b80b6014c128804724a6008c0a9808101e2497202dc05304a2011c929804b84a2011c92c802300870004077403f808a002201ec6d91d5500ee31b803c806b05f492b4031827e006a013c0a500a600ac2f987cb16aa01dc3df83a1056a10e40a780870f41009600480a5004a0314003805324a600940a58009004e03647834027804a00640a980a1000e496a012c0070012014c0138025006a006401883a70052037c0a58007005600848c8919500ce00ea018c035004a052c0038083006a006401280070012049c0188196806b009c06b8008804b009c0038009004a035c92b4025824e014c0038009006a009492940358296001c029925302da3bf40a58053004e49e4951919f21e600d48fa40278012009c01f816d018d00fe01381270296001c00480530056006409f9127007e010c9359273216a016a021c0530056010c1b680a0808714c4033919505ba438201fc02b24be463c86e92650a620b72013c1270012052c0038027027605248938019000e014c929802b24aa4164065925a8077049c8cb400980a600440a580430daa026c21a80530012004401d80430daa026c1de803f0096052c015881d25c220f48cf91c7254241c44938137184202da025c09b047620ac05940438012004401d814b000e014c929918d01b6008492d882b02a6010c92c403b800e00ac92a814b00a600ac1de91a1253a036c95540399e0e0bc48d54011802200240358073005600e4025805300e600ec1de802b01ed012e029807306cd00ee015804b007648b400a815a80e7014c0238073013a008c081409d808e014c08180a1024e015c92d4073808e015c905406d84a200ac07790f5013201ca035c05324f20024035806d00a609a4050838880db0024008805305f600543139279176a439a035c00700124914029802b077a1b5404d906724f649e494080cb009244d403790e6807f0ef401bc2a1018a02ec30c8f46801349f4004805724ad0026004802b008e4a9a004c053006e472c94f814b2346052c02980190daa026c0cf802b254e41d48a28009092220ac01f90f700860a2c95782610b8e09da01bc0530296006436a809b033e325c14582a1253e472c00c809b005600dc8d89087282a4b0201bc01901360e9483a803f234500460298037000e027c008814b00d6495c7a48c97033e0a2c15091cb253e0e940008c93103a4564847406b806e052c008809f000e014c035806d013a491a036c14b00a60ef40178f49192e01b421782a124f205ac5e780c880d700dc0a58011013e001c03580a700a6))) (q (ReplayFast.packedGroup 5 0x340028001002a000c9409283248a2e040239067169a39e417e802f0066014c89a91c524f2032c29c823b092249f442c82df23d50036000801500ae014c93c802b001a000c011801d20ce03fc06e401d8002005402b8053003a49e4015800d004600dc06680712506099c002805d015244d4045943f0a724b3c8f58061058a18f40c0941c800b0014014805700a900a600280218042024a002c001002a00c4010800324b6004c92e802902ee49141698023089a00ac01c8005008209e4a274039a1b6003c922403780ae000c0844031800a1134000801500ae007401481770046000c0108371011602ec06883b30ba203740af906700ba44d2014c0070042000400a800300564914024925b00520acc82c805324a60ec4009837921b6495c189805f224d00a600080030201008600a80470002000c01b401d802a0066001928124f2004c8734015800203bc367800300564aac029929d00ee1f2c02c803901424a9c01b80d10176002c2f585df0b7600542cc80750311005659f8790800b0224000c0530002000c0158005002a006403d92ab253a4ab4954801d2446002c44580b0803b00ac956806f01fa000c01592ab0ee2052c18691a1004220ac60089450fc61d1200cc0050002000c01592ab253a43d495692a905ae13e40608df50b5224e449d804f01aa20b495393190c7a322200ac00101dd001607580018032007400a80050002014c36c800b000600ac8a092a325420ebc04d8926803b014c000800325460064023806f002a00140008069062243cc94f91f505ae028a00cc0010126015c00240158002014c952400580aa0006000927f0002015c0029258801f01740424005808e0014000803100de451c95b8539061a003c8e68019234a00548fd8ef908ee08ec42680bd00c64aba00cc0210142087c9578491017a41da007c06f228e00cc032800f255e018c2b2808f2349001600e90f900030014018801d0002006402b90da803343c402690d88003001400e90e704ce00142478031003a113487e83af035a428487b803b0001001600c848f0062001401e8043008e01bc05e802904760b7a021c03d089a015c893805d0762010a026c00701c205da01ec48f007a0ebc024c05724b9001600c8005007b02f40334005800a05dc00392448033123c0188019007a011c037927d1db644d201ec09709e200f405581ad24a100f60c992828033123c018803d00923b6c00c925702ee008c11f4049807a025c0248057224d0126018805d009205dc00381ad24b90126278848f110e064c072403d80061c249e2403180064ad40019281003a00c401e800321f64ae40379149061a) (q (ReplayFast.packedGroup 3 0x2c007801a8017004c029800d00160062009c02b24f6003602b8003000a496c029800b000a0034929400f8002131c012400d800a436c00980ee801702e4016803f0001001600f8001000a05cc0044005801600041bd80248003007400680050002005400180171702496c92e800f02ee0acc5e982cb00a6494c00990db00ba449c77585391b2a122445386cb0dfa135419a400f802a00040068005002e2e0492e800324b60074169805324a6004c011800f21b5005e00b801d001a0014000801520f6416402380531cf23524838802f059608ec9d79010802f005c0068020802f00542488017015e000400180fe803b) (ReplayFast.packedGroup 2 0xb000a00040018053008a0062001c00704a2002c0048053000200442f98dbb04d2000c06680a124f1001600280ee8007000c940800b80ae0026006800100161b240038251000a000c00480d9004d003600582930001002e00580050125002e002802b24aa012c003c0010016006c0038005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41135 : (runProg 6 (evenMask 217) (s41135,get4 s41135 0) p41135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h66 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u25 := (R u61 (R u57 (R u49 Z2911 49) 57) 61)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s41135 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u123 Z3256 123),Z6721,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z721,Z4294,Z7444,Z721⟩,⟨(R u32 Z1578 32),Z5257,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),Z5785,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z263,Z3460,Z6842,Z263⟩,⟨Z983,Z4666,(R (R (R Z7638 u25 25) u85 85) u89 89),Z983⟩,⟨(R Z1813 u97 97),Z5378,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2411 48),Z6012,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z389,Z3672,Z6996,Z389⟩,⟨Z1152,Z4837,Z1152,Z1152⟩,⟨Z1950,Z5481,Z1950,Z1950⟩,⟨(R Z2680 u114 114),(R (R Z6192 u25 25) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z564,Z3986,Z7205,Z564⟩,⟨Z1403,Z5077,Z1403,Z1403⟩,⟨(R u48 Z2050 48),Z5611,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2872,Z6416,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z6749,(R u1 Z44 1)⟩,⟨Z748,Z4374,(R (R Z7512 u25 25) u89 89),Z748⟩,⟨(R u32 Z1629 32),Z5284,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2286 112),Z5830,(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3512,(R (R Z6890 u25 25) u89 89),(R Z296 u66 66)⟩,⟨Z1019,Z4738,(R (R Z7691 u25 25) u89 89),Z1019⟩,⟨Z1848,Z5407,Z1848,Z1848⟩,⟨(R u48 Z2471 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z470,Z3759,Z7089,Z470⟩,⟨Z1193,Z4875,Z1193,Z1193⟩,⟨Z1970,Z5520,Z1970,Z1970⟩,⟨Z2764,Z6264,Z2764,Z2764⟩⟩,⟨⟨Z616,Z4062,(R (R Z7239 u25 25) u89 89),Z616⟩,⟨(R u96 Z1444 96),Z5116,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5671,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6472 u85 85),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩⟩,⟨⟨⟨Z159,Z3359,(R Z6781 u85 85),Z159⟩,⟨(R u48 (R u32 Z796 32) 48),Z4498,Z7553,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5321,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,Z5868,Z2348,Z2348⟩⟩,⟨⟨Z334,Z3566,(R (R Z6935 u25 25) u89 89),Z334⟩,⟨Z1044,Z4775,Z7770,Z1044⟩,⟨Z1868,Z5431,Z1868,Z1868⟩,⟨(R u113 Z2511 113),Z6110,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z498,Z3823,(R (R Z7118 u25 25) u89 89),Z498⟩,⟨(R u32 Z1219 32),Z4951,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z5547,Z2004,Z2004⟩,⟨Z2797,Z6320,Z2797,Z2797⟩⟩,⟨⟨Z652,Z4138,Z7323,Z652⟩,⟨(R (R Z1515 u89 89) u125 125),Z5158,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u105 Z2171 105),Z5724,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z6534,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z187,Z3427,Z6812,Z187⟩,⟨(R (R Z932 u66 66) u114 114),Z4574,Z7589,(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5345,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2386 112),Z5968,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z354,Z3639,Z6965,Z354⟩,⟨Z1121,Z4806,Z1121,Z1121⟩,⟨(R Z1918 u97 97),Z5458,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2646,Z6140,Z2646,Z2646⟩⟩,⟨⟨Z539,Z3863,Z7148,Z539⟩,⟨(R Z1333 u58 58),Z5012,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2024,Z5581,Z2024,Z2024⟩,⟨Z2833,Z6366,Z2833,Z2833⟩⟩,⟨⟨Z678,Z4218,(R (R Z7412 u25 25) u89 89),Z678⟩,⟨(R u96 Z1547 96),Z5208,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2219 105),Z5751,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u61 (R u57 Z3117 57) 61),Z6584,(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u48 (R u32 Z3274 32) 48),Z6732,(R u65 Z28 65)⟩,⟨Z736,Z4310,Z7475,Z736⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),Z5791,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3488,Z6850,(R Z272 u5 5)⟩,⟨Z988,Z4694,(R Z7647 u85 85),Z988⟩,⟨Z1818,Z5383,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6032,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z400,Z3680,Z7022,Z400⟩,⟨Z1162,Z4848,Z1162,Z1162⟩,⟨Z1955,Z5488,Z1955,Z1955⟩,⟨(R (R Z2731 u85 85) u125 125),Z6202,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z569,Z4006,Z7211,Z569⟩,⟨(R Z1407 u89 89),Z5091,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2065 112),Z5624,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2882,Z6432,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z6754,(R u65 Z117 65)⟩,⟨Z763,Z4390,(R (R Z7517 u25 25) u89 89),Z763⟩,⟨(R u32 Z1638 32),Z5298,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u61 Z2303 61),Z5834,(R u61 Z2303 61),(R u61 Z2303 61)⟩⟩,⟨⟨Z308,Z3521,Z6903,Z308⟩,⟨Z1025,Z4744,(R (R Z7699 u25 25) u89 89),Z1025⟩,⟨Z1853,Z5416,Z1853,Z1853⟩,⟨(R u112 Z2475 112),Z6066,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z477,Z3763,Z7097,Z477⟩,⟨(R Z1197 u85 85),Z4903,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1976,Z5531,Z1976,Z1976⟩,⟨Z2774,Z6280,Z2774,Z2774⟩⟩,⟨⟨Z622,Z4082,(R (R Z7244 u25 25) u89 89),Z622⟩,⟨(R u96 Z1451 96),Z5133,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2136,Z5692,Z2136,Z2136⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6480 u85 85),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3384,(R Z6794 u85 85),(R Z163 u3 3)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4518,(R Z7569 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5329,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z5875,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z341,Z3579,Z6946,Z341⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4789,Z7804,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6120,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u66 66),Z3827,(R (R Z7123 u25 25) u89 89),(R Z507 u66 66)⟩,⟨(R u96 Z1235 96),Z4969,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z5555,Z2010,Z2010⟩,⟨(R Z2812 u51 51),Z6336,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z659,Z4154,(R (R Z7344 u25 25) u89 89),Z659⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,⟨(R u122 Z2178 122),Z5730,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3078 u58 58),Z6540,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3436,(R Z6819 u85 85),(R Z191 u66 66)⟩,⟨Z941,Z4590,Z7599,Z941⟩,⟨Z1770,Z5354,Z1770,Z1770⟩,⟨(R u112 Z2390 112),(R Z5982 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z360,Z3645,(R Z6972 u85 85),Z360⟩,⟨Z1138,Z4815,Z1138,Z1138⟩,⟨(R Z1923 u97 97),Z5464,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6152,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z544,Z3874,(R (R Z7177 u25 25) u89 89),Z544⟩,⟨(R u122 Z1351 122),Z5020,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2028,Z5586,Z2028,Z2028⟩,⟨Z2837,Z6381,Z2837,Z2837⟩⟩,⟨⟨Z689,Z4238,Z7418,Z689⟩,⟨(R u96 Z1557 96),Z5217,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2226 105),Z5756,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3300 96) 112),(R (R Z6737 u25 25) u89 89),(R u1 Z36 1)⟩,⟨Z740,Z4334,Z7495,Z740⟩,⟨(R u96 Z1602 96),Z5265,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2269 112),Z5807,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z282,Z3496,Z6858,Z282⟩,⟨Z999,Z4710,(R Z7655 u85 85),Z999⟩,⟨Z1822,Z5390,Z1822,Z1822⟩,⟨(R u112 Z2435 112),Z6040,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z405,Z3710,Z7045,Z405⟩,⟨Z1168,Z4854,Z1168,Z1168⟩,⟨Z1959,Z5501,Z1959,Z1959⟩,⟨Z2750,Z6220,Z2750,Z2750⟩⟩,⟨⟨Z593,Z4022,Z7218,Z593⟩,⟨(R u32 Z1420 32),Z5100,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2073 112),Z5646,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R (R (R Z6452 u25 25) u85 85) u89 89),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,Z6765,(R u65 Z127 65)⟩,⟨Z771,Z4406,Z7525,Z771⟩,⟨(R u96 Z1645 96),Z5306,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2326 105),Z5849,(R u105 Z2326 105),(R u105 Z2326 105)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3527,Z6908,(R (R Z322 u3 3) u5 5)⟩,⟨Z1030,Z4758,(R (R Z7707 u25 25) u89 89),Z1030⟩,⟨Z1858,Z5421,Z1858,Z1858⟩,⟨(R u112 Z2479 112),Z6078,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z481 u9 9),Z3799,Z7102,(R Z481 u9 9)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨Z1990,Z5537,Z1990,Z1990⟩,⟨(R Z2781 u114 114),(R Z6302 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4102,Z7257,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2159 u41 41) u58 58),Z5706,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 Z3033 123),(R (R Z6502 u25 25) u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨Z173,Z3392,Z6798,Z173⟩,⟨Z883,Z4534,(R Z7574 u85 85),Z883⟩,⟨Z1727,Z5333,Z1727,Z1727⟩,⟨(R u48 Z2362 48),Z5934,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z345,Z3616,Z6951,Z345⟩,⟨Z1101,Z4794,Z1101,Z1101⟩,⟨Z1899,Z5445,Z1899,Z1899⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z6126 u25 25) u89 89),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z512,Z3831,Z7131,Z512⟩,⟨(R u96 Z1242 96),Z4981,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z5562,Z2016,Z2016⟩,⟨Z2819,Z6352,Z2819,Z2819⟩⟩,⟨⟨Z666,Z4170,(R (R Z7349 u25 25) u89 89),Z666⟩,⟨(R u32 Z1523 32),Z5184,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u123 Z3086 123),Z6552,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3446,(R (R Z6829 u25 25) u89 89),(R u65 Z227 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4618,Z7608,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5365,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z5990,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z375,Z3656,(R Z6978 u85 85),Z375⟩,⟨(R Z1142 u85 85),Z4819,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1930,Z5471,Z1930,Z1930⟩,⟨Z2671,Z6174,Z2671,Z2671⟩⟩,⟨⟨Z548,Z3879,Z7182,Z548⟩,⟨Z1360,Z5055,Z1360,Z1360⟩,⟨(R u48 Z2035 48),Z5592,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,(R Z6402 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z695,Z4262,(R Z7429 u85 85),Z695⟩,⟨(R u96 Z1561 96),Z5227,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2230 105),Z5764,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u122 Z3201 122),Z6656,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3317,Z6742,(R u1 Z40 1)⟩,⟨Z744,Z4354,(R Z7502 u85 85),Z744⟩,⟨(R u96 Z1606 96),Z5269,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),Z5815,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z289,Z3505,Z6874,Z289⟩,⟨Z1015,Z4734,(R Z7674 u85 85),Z1015⟩,⟨Z1844,Z5396,Z1844,Z1844⟩,⟨(R u48 Z2457 48),Z6046,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u65 Z443 65),Z3719,(R Z7083 u85 85),(R u65 Z443 65)⟩,⟨Z1181,Z4862,Z1181,Z1181⟩,⟨Z1966,Z5511,Z1966,Z1966⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6248 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z606,Z4038,(R (R (R Z7227 u25 25) u85 85) u89 89),Z606⟩,⟨(R u32 Z1430 32),Z5106,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2110 105),Z5662,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u122 Z2985 122),(R Z6460 u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩⟩,⟨⟨⟨Z139,Z3341,Z6769,Z139⟩,⟨Z775,Z4442,Z7534,Z775⟩,⟨(R u96 Z1649 96),Z5316,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u105 Z2334 105),Z5864,(R u105 Z2334 105),(R u105 Z2334 105)⟩⟩,⟨⟨Z330,Z3536,(R (R Z6921 u25 25) u89 89),Z330⟩,⟨Z1038,Z4768,(R (R Z7723 u25 25) u89 89),Z1038⟩,⟨Z1864,Z5426,Z1864,Z1864⟩,⟨(R u112 Z2483 112),Z6088,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z491,Z3816,(R Z7109 u85 85),Z491⟩,⟨(R u32 Z1212 32),Z4942,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z5541,Z1996,Z1996⟩,⟨(R Z2786 u114 114),(R (R Z6308 u25 25) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z647,Z4122,Z7307,Z647⟩,⟨(R u61 Z1482 61),Z5144,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u105 Z2167 105),Z5718,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z6517 u25 25) u89 89),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z177,Z3397,(R (R Z6807 u25 25) u89 89),Z177⟩,⟨(R (R Z907 u17 17) u50 50),Z4550,(R (R Z7582 u25 25) u89 89),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5339,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z5960,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z350,Z3620,(R Z6959 u85 85),Z350⟩,⟨Z1112,Z4802,Z1112,Z1112⟩,⟨Z1906,Z5454,Z1906,Z1906⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6132,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z531,Z3859,Z7139,Z531⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨Z2020,Z5571,Z2020,Z2020⟩,⟨Z2823,(R (R Z6358 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨Z670,Z4198,Z7364,Z670⟩,⟨(R u32 Z1533 32),Z5191,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2212 u41 41) u59 59),Z5746,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u61 Z3109 61),Z6570,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3452,(R (R Z6834 u25 25) u89 89),(R Z244 u85 85)⟩,⟨Z969,Z4642,(R (R (R Z7633 u25 25) u85 85) u89 89),Z969⟩,⟨Z1800,Z5373,Z1800,Z1800⟩,⟨(R u48 Z2407 48),Z5996,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z380,Z3665,(R (R Z6986 u25 25) u89 89),Z380⟩,⟨(R Z1146 u85 85),Z4828,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R Z2675 u114 114),(R Z6188 u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z560,Z3884,Z7196,Z560⟩,⟨(R Z1385 u59 59),Z5065,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2044 48),Z5603,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,Z6409,Z2865,Z2865⟩⟩,⟨⟨Z714,Z4278,(R (R Z7436 u25 25) u89 89),Z714⟩,⟨(R u32 Z1574 32),Z5238,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u123 Z2235 123),Z5768,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u61 Z3226 61),Z6716,(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3257,Z6722,(R u65 Z24 65)⟩,⟨Z723,Z4298,Z7455,Z723⟩,⟨(R u32 Z1579 32),Z5258,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2249 48),Z5786,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩,⟨⟨Z265,Z3462,Z6843,Z265⟩,⟨Z984,Z4682,(R (R (R Z7639 u25 25) u85 85) u89 89),Z984⟩,⟨(R Z1814 u97 97),Z5380,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2428 112),Z6014,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z391,Z3674,Z7001,Z391⟩,⟨Z1159,Z4839,Z1159,Z1159⟩,⟨Z1951,Z5483,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z6194,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z3990,Z7206,Z565⟩,⟨(R u123 Z1404 123),Z5083,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2058 112),Z5616,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2873,Z6418,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,Z6750,(R u1 Z45 1)⟩,⟨Z749,Z4378,(R (R Z7513 u25 25) u89 89),Z749⟩,⟨(R u32 Z1632 32),Z5287,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2287 112),Z5831,(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3514,Z6896,(R Z298 u66 66)⟩,⟨Z1021,Z4739,(R (R Z7692 u25 25) u89 89),Z1021⟩,⟨Z1850,Z5410,Z1850,Z1850⟩,⟨(R u112 Z2472 112),Z6062,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z471,Z3760,Z7090,Z471⟩,⟨Z1194,Z4878,Z1194,Z1194⟩,⟨Z1971,Z5522,Z1971,Z1971⟩,⟨Z2768,Z6272,Z2768,Z2768⟩⟩,⟨⟨Z617,Z4066,(R (R Z7240 u25 25) u89 89),Z617⟩,⟨(R u96 Z1445 96),Z5118,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z5673,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6474 u85 85),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z160,Z3372,(R (R Z6782 u25 25) u89 89),Z160⟩,⟨(R u48 (R u32 Z797 32) 48),Z4502,Z7557,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5322,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z5870,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z335,Z3572,Z6937,Z335⟩,⟨(R (R Z1063 u5 5) u17 17),Z4779,Z7771,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1869,Z5432,Z1869,Z1869⟩,⟨(R u113 Z2514 113),Z6112,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z501,Z3824,(R (R Z7119 u25 25) u89 89),Z501⟩,⟨(R u32 Z1221 32),Z4954,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z5548,Z2006,Z2006⟩,⟨Z2807,Z6326,Z2807,Z2807⟩⟩,⟨⟨Z653,Z4142,Z7326,Z653⟩,⟨(R (R Z1516 u85 85) u125 125),Z5160,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z5725,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨Z3052,Z6535,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3432,Z6813,(R Z188 u66 66)⟩,⟨(R (R Z933 u66 66) u114 114),Z4578,Z7591,(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5346,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2387 112),Z5970,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z356,Z3641,Z6966,Z356⟩,⟨Z1133,Z4812,Z1133,Z1133⟩,⟨(R Z1919 u97 97),Z5459,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩⟩,⟨⟨Z541,Z3864,Z7159,Z541⟩,⟨(R u122 Z1348 122),Z5013,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2025,Z5582,Z2025,Z2025⟩,⟨Z2834,Z6368,Z2834,Z2834⟩⟩,⟨⟨Z679,Z4222,Z7413,Z679⟩,⟨(R u96 Z1548 96),Z5211,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2223 123),Z5752,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u61 (R u57 Z3118 57) 61),Z6586,(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u48 (R u32 Z3280 32) 48),Z6734,(R u65 Z29 65)⟩,⟨Z737,Z4314,(R (R Z7490 u25 25) u89 89),Z737⟩,⟨(R u96 Z1599 96),Z5262,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),Z5792,(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z276,Z3489,Z6851,Z276⟩,⟨Z989,Z4698,(R Z7648 u85 85),Z989⟩,⟨Z1819,Z5384,Z1819,Z1819⟩,⟨(R u112 Z2432 112),Z6034,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z401,Z3684,Z7027,Z401⟩,⟨Z1163,Z4849,Z1163,Z1163⟩,⟨Z1956,Z5489,Z1956,Z1956⟩,⟨Z2734,Z6212,Z2734,Z2734⟩⟩,⟨⟨Z588,Z4010,(R Z7215 u85 85),Z588⟩,⟨(R u32 Z1414 32),Z5092,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2067 112),Z5627,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2885,Z6434,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,Z6755,(R u65 Z118 65)⟩,⟨Z764,Z4394,(R (R Z7518 u25 25) u89 89),Z764⟩,⟨(R u32 Z1642 32),Z5303,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u61 Z2305 61),Z5835,(R u61 Z2305 61),(R u61 Z2305 61)⟩⟩,⟨⟨Z309,Z3522,Z6904,Z309⟩,⟨Z1027,Z4751,(R (R Z7700 u25 25) u89 89),Z1027⟩,⟨Z1854,Z5417,Z1854,Z1854⟩,⟨(R u112 Z2476 112),Z6068,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z478,Z3764,Z7098,Z478⟩,⟨(R Z1198 u85 85),Z4910,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1977,Z5532,Z1977,Z1977⟩,⟨Z2775,Z6294,Z2775,Z2775⟩⟩,⟨⟨Z628,Z4086,Z7248,Z628⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2151,Z5697,Z2151,Z2151⟩,⟨(R u123 Z3030 123),(R (R Z6494 u25 25) u89 89),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3385,(R (R Z6795 u25 25) u89 89),(R Z164 u3 3)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4522,(R Z7570 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5330,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z5879,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z342,Z3613,(R (R Z6948 u25 25) u89 89),Z342⟩,⟨Z1095,Z4790,Z7833,Z1095⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5442,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6122 u85 85),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z509 u66 66),Z3828,(R (R Z7124 u25 25) u89 89),(R Z509 u66 66)⟩,⟨(R u96 Z1236 96),Z4970,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z5557,Z2013,Z2013⟩,⟨(R (R Z2813 u51 51) u53 53),Z6349,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z660,Z4158,(R (R Z7345 u25 25) u89 89),Z660⟩,⟨(R u32 Z1520 32),Z5173,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u122 Z2179 122),Z5731,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z6546,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3437,(R Z6820 u85 85),(R Z193 u66 66)⟩,⟨(R (R Z957 u3 3) u17 17),Z4602,Z7600,(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5356,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2399,(R Z5984 u85 85),Z2399,Z2399⟩⟩,⟨⟨Z366,Z3649,(R Z6973 u85 85),Z366⟩,⟨Z1139,Z4816,Z1139,Z1139⟩,⟨Z1924,Z5465,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),Z6154,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z545,Z3875,Z7178,Z545⟩,⟨(R u122 Z1352 122),Z5028,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2029,Z5588,Z2029,Z2029⟩,⟨Z2838,Z6384,Z2838,Z2838⟩⟩,⟨⟨Z692,Z4242,(R (R (R Z7423 u25 25) u85 85) u89 89),Z692⟩,⟨(R u96 Z1558 96),Z5221,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u123 (R u105 Z2227 105) 123),Z5757,(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨(R u61 Z3166 61),Z6612,(R u61 Z3166 61),(R u61 Z3166 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u112 (R u96 Z3306 96) 112),Z6738,(R u1 Z37 1)⟩,⟨Z741,Z4338,Z7496,Z741⟩,⟨(R u96 Z1603 96),Z5266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),Z5809,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z283,Z3498,Z6859,Z283⟩,⟨Z1005,Z4714,(R Z7661 u85 85),Z1005⟩,⟨Z1828,Z5392,Z1828,Z1828⟩,⟨(R u112 Z2436 112),Z6042,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3715,(R (R Z7057 u25 25) u89 89),(R u65 Z434 65)⟩,⟨Z1169,Z4859,Z1169,Z1169⟩,⟨Z1960,Z5502,Z1960,Z1960⟩,⟨Z2754,Z6236,Z2754,Z2754⟩⟩,⟨⟨Z595,Z4026,Z7219,Z595⟩,⟨(R u32 Z1424 32),Z5101,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2074 112),Z5649,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R Z6454 u85 85),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,Z6766,(R u65 Z128 65)⟩,⟨Z772,Z4410,Z7526,Z772⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u105 Z2328 105),Z5852,(R u105 Z2328 105),(R u105 Z2328 105)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3528,Z6909,(R (R Z323 u3 3) u5 5)⟩,⟨Z1031,Z4760,(R (R Z7708 u25 25) u89 89),Z1031⟩,⟨Z1859,Z5422,Z1859,Z1859⟩,⟨(R u112 Z2480 112),Z6080,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z483 u9 9),Z3800,Z7103,(R Z483 u9 9)⟩,⟨(R u32 Z1203 32),Z4937,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1991,Z5538,Z1991,Z1991⟩,⟨(R Z2782 u114 114),(R Z6304 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4106,Z7266,(R (R Z643 u5 5) u9 9)⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨(R Z2162 u58 58),Z5707,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3034 123),(R (R Z6504 u25 25) u89 89),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨Z174,Z3393,Z6800,Z174⟩,⟨Z894,Z4538,(R (R Z7578 u25 25) u89 89),Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5335,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z5954,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z347,Z3617,Z6953,Z347⟩,⟨Z1102,Z4798,Z1102,Z1102⟩,⟨Z1900,Z5447,Z1900,Z1900⟩,⟨(R u113 Z2613 113),(R (R Z6127 u25 25) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3832,Z7132,Z518⟩,⟨(R u96 Z1244 96),Z4992,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,Z5563,Z2017,Z2017⟩,⟨Z2820,(R Z6353 u85 85),Z2820,Z2820⟩⟩,⟨⟨Z667,Z4182,Z7353,Z667⟩,⟨(R u32 Z1530 32),Z5185,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨(R u122 Z3092 122),Z6553,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3447,(R (R Z6830 u25 25) u89 89),(R u65 Z231 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4630,Z7618,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5368,Z1796,Z1796⟩,⟨(R u48 Z2404 48),Z5991,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z377,Z3658,(R (R Z6982 u25 25) u89 89),Z377⟩,⟨(R Z1143 u85 85),Z4822,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨Z2672,Z6182,Z2672,Z2672⟩⟩,⟨⟨Z550,Z3880,Z7188,Z550⟩,⟨Z1377,Z5056,Z1377,Z1377⟩,⟨(R u48 Z2038 48),Z5597,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2861,(R Z6404 u85 85),Z2861,Z2861⟩⟩,⟨⟨Z697,Z4266,(R Z7430 u85 85),Z697⟩,⟨Z1570,Z5230,Z1570,Z1570⟩,⟨(R u123 (R u105 Z2231 105) 123),Z5765,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨(R u122 Z3202 122),Z6660,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3318,Z6743,(R u1 Z41 1)⟩,⟨Z745,Z4362,(R Z7503 u85 85),Z745⟩,⟨(R u96 Z1607 96),Z5272,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2280 112),Z5816,(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨Z293,Z3506,Z6887,Z293⟩,⟨Z1016,Z4735,(R Z7678 u85 85),Z1016⟩,⟨Z1845,Z5397,Z1845,Z1845⟩,⟨(R u48 Z2458 48),Z6048,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3724,(R (R Z7084 u25 25) u89 89),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1184,Z4867,Z1184,Z1184⟩,⟨Z1967,Z5512,Z1967,Z1967⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6250 u25 25) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z612,Z4050,(R Z7228 u85 85),Z612⟩,⟨(R u32 Z1431 32),Z5107,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2113 105),Z5663,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u122 Z2988 122),(R Z6462 u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩⟩,⟨⟨⟨Z141,Z3351,Z6770,Z141⟩,⟨Z777,Z4470,Z7535,Z777⟩,⟨(R u96 Z1650 96),Z5317,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2336,Z5865,Z2336,Z2336⟩⟩,⟨⟨Z331,Z3540,Z6923,Z331⟩,⟨Z1039,Z4769,Z7737,Z1039⟩,⟨Z1865,Z5427,Z1865,Z1865⟩,⟨(R u112 Z2484 112),Z6102,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z492,Z3817,(R Z7110 u85 85),Z492⟩,⟨(R u32 Z1215 32),Z4943,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1997,Z5542,Z1997,Z1997⟩,⟨Z2787,Z6312,Z2787,Z2787⟩⟩,⟨⟨Z648,Z4126,(R (R Z7309 u25 25) u89 89),Z648⟩,⟨(R u61 Z1486 61),Z5145,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z5720,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R (R Z6518 u25 25) u89 89),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z184,Z3399,Z6808,Z184⟩,⟨(R (R Z908 u17 17) u50 50),Z4554,(R (R Z7583 u25 25) u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5340,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z5962,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z351,Z3632,(R (R Z6960 u25 25) u89 89),Z351⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1907,Z5455,Z1907,Z1907⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3860,Z7141,(R (R Z533 u3 3) u9 9)⟩,⟨Z1324,Z5002,Z1324,Z1324⟩,⟨Z2021,Z5577,Z2021,Z2021⟩,⟨Z2827,Z6361,Z2827,Z2827⟩⟩,⟨⟨Z671,Z4206,Z7365,Z671⟩,⟨(R u32 Z1534 32),Z5192,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2215 u41 41) u59 59),Z5748,(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨(R u61 (R u57 Z3111 57) 61),Z6572,(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩⟩,⟨⟨⟨Z247,Z3454,(R (R Z6835 u25 25) u89 89),Z247⟩,⟨Z972,Z4646,(R (R (R Z7634 u25 25) u85 85) u89 89),Z972⟩,⟨Z1801,Z5374,Z1801,Z1801⟩,⟨(R u48 Z2408 48),Z5998,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z382,Z3666,(R (R Z6987 u25 25) u89 89),Z382⟩,⟨Z1147,Z4829,Z1147,Z1147⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨(R Z2676 u114 114),(R (R Z6189 u25 25) u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z561,Z3974,Z7202,Z561⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨(R u48 Z2045 48),Z5608,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,Z6411,Z2866,Z2866⟩⟩,⟨⟨Z715,Z4282,(R (R Z7438 u25 25) u89 89),Z715⟩,⟨(R u32 Z1575 32),Z5242,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2242,Z5773,Z2242,Z2242⟩,⟨(R Z3236 u59 59),Z6717,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),Z6725,(R u65 Z25 65)⟩,⟨Z724,Z4302,Z7462,Z724⟩,⟨(R u32 Z1580 32),Z5259,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),Z5787,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z267,Z3464,Z6844,Z267⟩,⟨Z985,Z4686,(R Z7643 u85 85),Z985⟩,⟨(R Z1815 u97 97),Z5381,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2429 112),Z6016,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z392,Z3675,Z7004,Z392⟩,⟨Z1160,Z4840,Z1160,Z1160⟩,⟨Z1953,Z5484,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z6196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z3994,Z7207,Z567⟩,⟨(R u123 Z1405 123),Z5087,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2061 112),Z5618,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2876,Z6420,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,Z6751,(R u65 Z115 65)⟩,⟨Z761,Z4382,(R (R Z7514 u25 25) u89 89),Z761⟩,⟨(R u32 Z1633 32),Z5291,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2292,Z5832,Z2292,Z2292⟩⟩,⟨⟨(R Z299 u66 66),Z3517,Z6897,(R Z299 u66 66)⟩,⟨Z1023,Z4741,(R (R Z7693 u25 25) u89 89),Z1023⟩,⟨Z1851,Z5411,Z1851,Z1851⟩,⟨(R u112 Z2473 112),Z6063,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z472,Z3761,Z7091,Z472⟩,⟨(R Z1195 u85 85),Z4882,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1972,Z5523,Z1972,Z1972⟩,⟨Z2769,Z6274,Z2769,Z2769⟩⟩,⟨⟨Z618,Z4070,(R (R Z7242 u25 25) u89 89),Z618⟩,⟨(R u96 Z1446 96),Z5122,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z5679,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6476 u85 85),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩⟩,⟨⟨⟨Z161,Z3375,Z6784,Z161⟩,⟨(R u112 (R u96 Z813 96) 112),Z4510,(R (R (R Z7567 u25 25) u85 85) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5326,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z5871,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z336,Z3575,Z6940,Z336⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4785,Z7782,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1870,Z5434,Z1870,Z1870⟩,⟨(R u113 Z2517 113),Z6114,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z504,Z3825,(R (R Z7120 u25 25) u89 89),Z504⟩,⟨(R u96 Z1229 96),Z4956,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z5550,Z2007,Z2007⟩,⟨(R (R Z2809 u51 51) u53 53),Z6328,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z654,Z4146,(R (R (R Z7332 u25 25) u85 85) u89 89),Z654⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5164,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u122 Z2176 122),Z5727,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3075 u58 58) u59 59),Z6536,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3433,Z6814,(R Z189 u66 66)⟩,⟨(R (R Z934 u66 66) u114 114),Z4582,Z7592,(R (R Z934 u66 66) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5351,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2388 112),Z5974,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z357,Z3642,Z6967,Z357⟩,⟨Z1134,Z4813,Z1134,Z1134⟩,⟨(R Z1920 u97 97),Z5462,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2648,Z6148,Z2648,Z2648⟩⟩,⟨⟨Z542,Z3866,Z7163,Z542⟩,⟨(R u122 Z1349 122),Z5014,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2026,Z5583,Z2026,Z2026⟩,⟨Z2835,Z6370,Z2835,Z2835⟩⟩,⟨⟨Z680,Z4230,Z7414,Z680⟩,⟨(R u96 Z1549 96),Z5212,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2224,Z5753,Z2224,Z2224⟩,⟨(R u61 Z3121 61),Z6588,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u48 (R u32 Z3283 32) 48),Z6735,(R u65 Z31 65)⟩,⟨Z738,Z4326,Z7491,Z738⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),Z5794,(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z277,Z3491,Z6852,Z277⟩,⟨Z992,Z4702,(R Z7652 u85 85),Z992⟩,⟨Z1820,Z5385,Z1820,Z1820⟩,⟨(R u112 Z2433 112),Z6036,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z403,Z3688,(R (R Z7042 u25 25) u89 89),Z403⟩,⟨Z1164,Z4850,Z1164,Z1164⟩,⟨Z1957,Z5493,Z1957,Z1957⟩,⟨Z2748,Z6216,Z2748,Z2748⟩⟩,⟨⟨Z590,Z4014,(R (R Z7216 u25 25) u89 89),Z590⟩,⟨(R u32 Z1418 32),Z5093,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2070 112),Z5631,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2887,Z6436,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z6758,(R u65 Z125 65)⟩,⟨Z765,Z4398,Z7522,Z765⟩,⟨(R u96 Z1643 96),Z5304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u61 Z2311 61),Z5836,(R u61 Z2311 61),(R u61 Z2311 61)⟩⟩,⟨⟨Z310,Z3524,(R (R Z6906 u25 25) u89 89),Z310⟩,⟨Z1028,Z4754,(R (R Z7701 u25 25) u89 89),Z1028⟩,⟨Z1856,Z5419,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z6070,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z479,Z3793,Z7099,Z479⟩,⟨Z1199,Z4916,Z1199,Z1199⟩,⟨Z1981,Z5534,Z1981,Z1981⟩,⟨Z2776,Z6298,Z2776,Z2776⟩⟩,⟨⟨Z634,Z4094,Z7249,Z634⟩,⟨(R u96 Z1456 96),Z5138,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2157 u41 41) u58 58),Z5701,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u123 Z3031 123),(R (R Z6498 u25 25) u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3388,Z6796,(R Z165 u3 3)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4526,(R Z7572 u85 85),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z5919,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z343,Z3614,Z6949,Z343⟩,⟨Z1098,Z4791,Z1098,Z1098⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5443,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),(R Z6124 u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z510 u66 66),Z3829,Z7128,(R Z510 u66 66)⟩,⟨(R u96 Z1238 96),Z4971,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5558,Z2014,Z2014⟩,⟨Z2815,Z6350,Z2815,Z2815⟩⟩,⟨⟨Z664,Z4162,(R (R Z7347 u25 25) u89 89),Z664⟩,⟨(R u32 Z1521 32),Z5178,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2180,Z5733,Z2180,Z2180⟩,⟨(R u123 (R u122 Z3081 122) 123),Z6547,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3439,(R Z6821 u85 85),(R u65 Z221 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4606,Z7601,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5362,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2401,(R (R Z5986 u25 25) u89 89),Z2401,Z2401⟩⟩,⟨⟨Z372,Z3651,(R Z6974 u85 85),Z372⟩,⟨Z1140,Z4817,Z1140,Z1140⟩,⟨Z1925,Z5466,Z1925,Z1925⟩,⟨Z2662,Z6156,Z2662,Z2662⟩⟩,⟨⟨Z546,Z3877,Z7179,Z546⟩,⟨(R u122 Z1353 122),Z5035,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2030,Z5589,Z2030,Z2030⟩,⟨Z2839,Z6386,Z2839,Z2839⟩⟩,⟨⟨Z693,Z4254,(R Z7425 u85 85),Z693⟩,⟨(R u96 Z1559 96),Z5224,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2228 105),Z5759,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u61 Z3167 61),Z6614,(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u112 (R u96 Z3309 96) 112),Z6739,(R u1 Z38 1)⟩,⟨Z742,Z4346,Z7497,Z742⟩,⟨(R u96 Z1604 96),Z5267,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),Z5810,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z287,Z3500,Z6869,Z287⟩,⟨Z1010,Z4718,(R Z7662 u85 85),Z1010⟩,⟨Z1832,Z5393,Z1832,Z1832⟩,⟨(R u112 Z2437 112),Z6044,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R (R Z7071 u25 25) u89 89),(R u65 Z437 65)⟩,⟨Z1173,Z4860,Z1173,Z1173⟩,⟨Z1962,Z5505,Z1962,Z1962⟩,⟨(R (R Z2755 u50 50) u53 53),Z6244,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z599,Z4030,Z7221,Z599⟩,⟨(R u32 Z1425 32),Z5103,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),Z5652,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,(R Z6456 u85 85),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,(R Z6767 u85 85),(R u65 Z129 65)⟩,⟨Z773,Z4414,Z7527,Z773⟩,⟨(R u96 Z1647 96),Z5312,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2330,Z5859,Z2330,Z2330⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3531,Z6912,(R (R Z326 u3 3) u5 5)⟩,⟨Z1036,Z4763,(R (R Z7718 u25 25) u89 89),Z1036⟩,⟨Z1860,Z5423,Z1860,Z1860⟩,⟨(R u112 Z2481 112),Z6081,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z488,Z3810,(R (R (R Z7107 u25 25) u85 85) u89 89),Z488⟩,⟨(R u32 Z1209 32),Z4939,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,Z5539,Z1993,Z1993⟩,⟨(R Z2783 u114 114),(R (R Z6306 u25 25) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4110,Z7268,(R (R Z644 u5 5) u9 9)⟩,⟨(R u61 Z1475 61),Z5142,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u105 Z2164 105),Z5708,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u123 Z3035 123),(R (R Z6512 u25 25) u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨Z175,Z3394,Z6802,Z175⟩,⟨(R Z904 u17 17),Z4542,(R (R Z7579 u25 25) u89 89),(R Z904 u17 17)⟩,⟨(R Z1734 u33 33),Z5336,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2364 48),Z5956,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z348,Z3618,Z6954,Z348⟩,⟨Z1103,Z4799,Z1103,Z1103⟩,⟨Z1901,Z5448,Z1901,Z1901⟩,⟨(R u113 Z2614 113),Z6130,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3854,Z7133,Z519⟩,⟨(R u96 Z1245 96),Z4993,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z5564,Z2018,Z2018⟩,⟨Z2821,(R Z6354 u85 85),Z2821,Z2821⟩⟩,⟨⟨Z668,Z4190,Z7356,Z668⟩,⟨(R u32 Z1531 32),Z5186,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,⟨(R u61 (R u57 Z3106 57) 61),Z6555,(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3449,(R (R Z6831 u25 25) u89 89),(R u65 Z233 65)⟩,⟨Z967,Z4634,Z7619,Z967⟩,⟨Z1798,Z5371,Z1798,Z1798⟩,⟨(R u48 Z2405 48),Z5992,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z378,Z3661,(R (R Z6983 u25 25) u89 89),Z378⟩,⟨(R Z1144 u85 85),Z4825,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1934,Z5473,Z1934,Z1934⟩,⟨Z2673,Z6184,Z2673,Z2673⟩⟩,⟨⟨Z557,Z3881,Z7189,Z557⟩,⟨(R (R Z1382 u25 25) u59 59),Z5058,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u48 Z2039 48),Z5599,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2862,(R (R Z6406 u25 25) u89 89),Z2862,Z2862⟩⟩,⟨⟨Z702,Z4270,(R (R Z7434 u25 25) u89 89),Z702⟩,⟨Z1572,Z5231,Z1572,Z1572⟩,⟨(R u123 Z2232 123),Z5766,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3208 u125 125),Z6676,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3319,Z6744,(R u1 Z42 1)⟩,⟨Z746,Z4366,(R Z7506 u85 85),Z746⟩,⟨(R u96 Z1608 96),Z5277,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2281 112),Z5818,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3509,Z6888,(R Z294 u66 66)⟩,⟨Z1017,Z4736,(R (R Z7688 u25 25) u89 89),Z1017⟩,⟨Z1846,Z5398,Z1846,Z1846⟩,⟨(R u48 Z2461 48),Z6052,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3756,Z7086,(R u105 (R u65 Z450 65) 105)⟩,⟨Z1191,Z4868,Z1191,Z1191⟩,⟨Z1968,Z5514,Z1968,Z1968⟩,⟨Z2762,Z6256,Z2762,Z2762⟩⟩,⟨⟨Z613,Z4054,(R Z7230 u85 85),Z613⟩,⟨(R u32 Z1432 32),Z5111,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2116 105),Z5664,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u122 Z2991 122),(R Z6464 u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩⟩,⟨⟨⟨Z152,Z3352,Z6773,Z152⟩,⟨(R u48 (R u32 Z787 32) 48),Z4474,Z7541,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5318,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u105 Z2339 105),Z5866,(R u105 Z2339 105),(R u105 Z2339 105)⟩⟩,⟨⟨Z332,Z3543,Z6932,Z332⟩,⟨Z1040,Z4773,Z7742,Z1040⟩,⟨Z1866,Z5429,Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z6104,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z495,Z3820,(R Z7112 u85 85),Z495⟩,⟨(R u32 Z1216 32),Z4945,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2001,Z5543,Z2001,Z2001⟩,⟨Z2795,Z6314,Z2795,Z2795⟩⟩,⟨⟨Z650,Z4130,Z7314,Z650⟩,⟨(R (R Z1513 u85 85) u89 89),Z5146,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2169 105),Z5721,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z6519 u25 25) u89 89),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z185,Z3412,Z6809,Z185⟩,⟨Z920,Z4558,(R (R Z7584 u25 25) u89 89),Z920⟩,⟨Z1749,Z5342,Z1749,Z1749⟩,⟨(R u112 Z2378 112),Z5964,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z352,Z3633,Z6961,Z352⟩,⟨Z1117,Z4804,Z1117,Z1117⟩,⟨Z1911,Z5456,Z1911,Z1911⟩,⟨Z2628,Z6136,Z2628,Z2628⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3861,Z7146,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1329 u25 25) u58 58),Z5007,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨Z2022,Z5579,Z2022,Z2022⟩,⟨Z2829,Z6362,Z2829,Z2829⟩⟩,⟨⟨Z676,Z4210,(R (R Z7400 u25 25) u89 89),Z676⟩,⟨(R u32 Z1535 32),Z5197,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2217 105),Z5749,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u61 (R u57 Z3112 57) 61),Z6578,(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩⟩,⟨⟨⟨Z261,Z3455,Z6839,Z261⟩,⟨Z979,Z4658,(R (R (R Z7635 u25 25) u85 85) u89 89),Z979⟩,⟨Z1809,Z5375,Z1809,Z1809⟩,⟨(R u48 Z2409 48),Z6006,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z383,Z3668,(R (R Z6988 u25 25) u89 89),Z383⟩,⟨Z1148,Z4831,Z1148,Z1148⟩,⟨Z1946,Z5477,Z1946,Z1946⟩,⟨(R Z2677 u114 114),(R (R Z6190 u25 25) u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z562,Z3978,(R Z7203 u85 85),Z562⟩,⟨(R u123 Z1395 123),Z5071,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2047 48),Z5609,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2867,Z6412,Z2867,Z2867⟩⟩,⟨⟨Z719,Z4286,(R (R Z7439 u25 25) u89 89),Z719⟩,⟨(R u32 Z1576 32),Z5247,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2243 48),Z5778,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3254 123),Z6718,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3264,Z6726,(R u65 Z26 65)⟩,⟨Z735,Z4306,Z7464,Z735⟩,⟨(R u32 Z1581 32),Z5260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),Z5788,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3467,Z6848,(R Z270 u5 5)⟩,⟨Z986,Z4690,(R Z7644 u85 85),Z986⟩,⟨(R Z1817 u97 97),Z5382,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2430 112),Z6030,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z398,Z3677,Z7011,Z398⟩,⟨Z1161,Z4842,Z1161,Z1161⟩,⟨Z1954,Z5487,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6198,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,Z4002,Z7209,Z568⟩,⟨(R u123 Z1406 123),Z5088,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2064 112),Z5620,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2878,Z6428,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R (R Z6753 u25 25) u89 89),(R u65 Z116 65)⟩,⟨Z762,Z4386,(R (R Z7516 u25 25) u89 89),Z762⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,Z5833,Z2295,Z2295⟩⟩,⟨⟨Z300,Z3519,Z6902,Z300⟩,⟨Z1024,Z4742,(R (R Z7697 u25 25) u89 89),Z1024⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨(R u112 Z2474 112),Z6064,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z475,Z3762,(R (R Z7096 u25 25) u89 89),Z475⟩,⟨(R Z1196 u85 85),Z4900,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1974,Z5525,Z1974,Z1974⟩,⟨Z2770,Z6276,Z2770,Z2770⟩⟩,⟨⟨Z621,Z4074,(R (R Z7243 u25 25) u89 89),Z621⟩,⟨(R u96 Z1450 96),Z5127,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z5686,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z6478 u85 85),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3378,Z6793,(R Z162 u3 3)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4514,(R Z7568 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5328,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z5872,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z340,Z3578,Z6941,Z340⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4786,Z7783,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),Z6118,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨(R Z506 u66 66),Z3826,(R (R Z7122 u25 25) u89 89),(R Z506 u66 66)⟩,⟨(R u96 Z1232 96),Z4967,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z5552,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),Z6332,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z657,Z4150,(R (R Z7343 u25 25) u89 89),Z657⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5167,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2177,Z5728,Z2177,Z2177⟩,⟨(R Z3077 u59 59),Z6538,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3434,(R (R (R Z6818 u25 25) u85 85) u89 89),(R Z190 u66 66)⟩,⟨Z936,Z4586,Z7593,Z936⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u112 Z2389 112),Z5980,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z359,Z3644,(R (R (R Z6971 u25 25) u85 85) u89 89),Z359⟩,⟨Z1137,Z4814,Z1137,Z1137⟩,⟨(R Z1922 u97 97),Z5463,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6150,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z543,Z3868,Z7174,Z543⟩,⟨Z1350,Z5015,Z1350,Z1350⟩,⟨Z2027,Z5585,Z2027,Z2027⟩,⟨Z2836,Z6380,Z2836,Z2836⟩⟩,⟨⟨Z688,Z4234,Z7417,Z688⟩,⟨(R u96 Z1556 96),Z5215,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u123 Z2225 123),Z5754,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u61 (R u57 Z3124 57) 61),Z6606,(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u48 (R u32 Z3284 32) 48),(R Z6736 u85 85),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z739,Z4330,Z7492,Z739⟩,⟨(R u96 Z1601 96),Z5264,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),Z5797,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z281,Z3495,Z6857,Z281⟩,⟨Z993,Z4706,(R Z7654 u85 85),Z993⟩,⟨Z1821,Z5389,Z1821,Z1821⟩,⟨(R u112 Z2434 112),Z6038,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z404,Z3708,Z7043,Z404⟩,⟨Z1167,Z4851,Z1167,Z1167⟩,⟨Z1958,Z5498,Z1958,Z1958⟩,⟨Z2749,Z6218,Z2749,Z2749⟩⟩,⟨⟨Z591,Z4018,Z7217,Z591⟩,⟨(R u32 Z1419 32),Z5097,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2071 112),Z5637,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2888,(R (R (R Z6450 u25 25) u85 85) u89 89),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3331,Z6760,(R u65 Z126 65)⟩,⟨Z766,Z4402,Z7523,Z766⟩,⟨(R u96 Z1644 96),Z5305,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u61 Z2315 61),Z5837,(R u61 Z2315 61),(R u61 Z2315 61)⟩⟩,⟨⟨Z320,Z3525,Z6907,Z320⟩,⟨Z1029,Z4757,(R (R Z7706 u25 25) u89 89),Z1029⟩,⟨Z1857,Z5420,Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z6072,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z480 u9 9),Z3794,Z7101,(R Z480 u9 9)⟩,⟨(R Z1200 u85 85),Z4926,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1989,Z5536,Z1989,Z1989⟩,⟨Z2780,Z6300,Z2780,Z2780⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4098,Z7252,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2158 u41 41),Z5704,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u123 Z3032 123),(R (R Z6500 u25 25) u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨Z172,Z3390,Z6797,Z172⟩,⟨(R u113 (R u65 Z872 65) 113),Z4530,(R Z7573 u85 85),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z5332,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z5930,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z344,Z3615,Z6950,Z344⟩,⟨Z1100,Z4792,Z1100,Z1100⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5444,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),(R (R Z6125 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z511 u66 66),Z3830,Z7129,(R Z511 u66 66)⟩,⟨(R u96 Z1241 96),Z4979,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z5561,Z2015,Z2015⟩,⟨Z2816,Z6351,Z2816,Z2816⟩⟩,⟨⟨Z665,Z4166,(R (R Z7348 u25 25) u89 89),Z665⟩,⟨(R u32 Z1522 32),Z5183,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u122 Z2182 122),Z5738,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6548,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3445,(R Z6823 u85 85),(R u65 Z225 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4614,Z7607,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5364,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R (R Z5987 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z374,Z3654,(R Z6977 u85 85),Z374⟩,⟨Z1141,Z4818,Z1141,Z1141⟩,⟨Z1929,Z5467,Z1929,Z1929⟩,⟨Z2664,Z6170,Z2664,Z2664⟩⟩,⟨⟨Z547,Z3878,Z7180,Z547⟩,⟨(R Z1354 u89 89),Z5053,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2032 48),Z5591,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z6388,Z2840,Z2840⟩⟩,⟨⟨Z694,Z4258,(R Z7428 u85 85),Z694⟩,⟨(R u96 Z1560 96),Z5225,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u123 (R u105 Z2229 105) 123),Z5760,(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨(R Z3184 u58 58),Z6616,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u112 (R u96 Z3310 96) 112),Z6740,(R u1 Z39 1)⟩,⟨Z743,Z4350,(R (R (R Z7501 u25 25) u85 85) u89 89),Z743⟩,⟨(R u96 Z1605 96),Z5268,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2275 112),Z5813,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z288,Z3501,Z6870,Z288⟩,⟨Z1014,Z4730,(R Z7673 u85 85),Z1014⟩,⟨Z1834,Z5394,Z1834,Z1834⟩,⟨(R u48 Z2456 48),Z6045,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3718,Z7082,(R u105 (R u65 Z441 65) 105)⟩,⟨Z1180,Z4861,Z1180,Z1180⟩,⟨Z1963,Z5508,Z1963,Z1963⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6246 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z600,Z4034,Z7222,Z600⟩,⟨(R u32 Z1426 32),Z5104,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2079,Z5658,Z2079,Z2079⟩,⟨(R u122 Z2984 122),(R Z6458 u85 85),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R (R Z6768 u25 25) u89 89),(R u65 Z130 65)⟩,⟨Z774,Z4418,Z7533,Z774⟩,⟨(R u96 Z1648 96),Z5315,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u105 Z2332 105),Z5862,(R u105 Z2332 105),(R u105 Z2332 105)⟩⟩,⟨⟨Z329,Z3533,Z6917,Z329⟩,⟨Z1037,Z4767,(R (R Z7719 u25 25) u89 89),Z1037⟩,⟨Z1863,Z5424,Z1863,Z1863⟩,⟨(R u112 Z2482 112),Z6084,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z489,Z3813,(R Z7108 u85 85),Z489⟩,⟨(R u32 Z1210 32),Z4940,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1994,Z5540,Z1994,Z1994⟩,⟨(R Z2785 u114 114),(R (R Z6307 u25 25) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z645,Z4118,(R (R Z7296 u25 25) u89 89),Z645⟩,⟨(R u61 Z1476 61),Z5143,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z5712,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u123 Z3044 123),(R (R Z6516 u25 25) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨Z176,Z3395,(R Z6806 u85 85),Z176⟩,⟨(R (R Z906 u17 17) u50 50),Z4546,(R (R Z7580 u25 25) u89 89),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5337,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z5958,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z349,Z3619,Z6955,Z349⟩,⟨Z1105,Z4801,Z1105,Z1105⟩,⟨Z1905,Z5453,Z1905,Z1905⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6131,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z522,Z3858,Z7137,Z522⟩,⟨(R u96 Z1247 96),Z4996,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z5565,Z2019,Z2019⟩,⟨Z2822,(R Z6356 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z669,Z4194,Z7362,Z669⟩,⟨(R u32 Z1532 32),Z5189,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2210 u41 41) u59 59),Z5745,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R u61 Z3108 61),Z6556,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3451,(R (R Z6833 u25 25) u89 89),(R u65 Z238 65)⟩,⟨Z968,Z4638,Z7623,Z968⟩,⟨Z1799,Z5372,Z1799,Z1799⟩,⟨(R u48 Z2406 48),Z5994,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z379,Z3663,(R (R Z6984 u25 25) u89 89),Z379⟩,⟨(R Z1145 u85 85),Z4826,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1937,Z5474,Z1937,Z1937⟩,⟨Z2674,(R Z6186 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z559,Z3882,(R (R Z7191 u25 25) u89 89),Z559⟩,⟨(R (R Z1383 u25 25) u59 59),Z5062,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u48 Z2041 48),Z5600,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,(R (R Z6408 u25 25) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z703,Z4274,(R (R Z7435 u25 25) u89 89),Z703⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2233,Z5767,Z2233,Z2233⟩,⟨Z3211,Z6714,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3320,Z6748,(R u1 Z43 1)⟩,⟨Z747,Z4370,(R Z7508 u85 85),Z747⟩,⟨(R u32 Z1628 32),Z5280,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2285 112),Z5828,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3510,(R Z6889 u85 85),(R Z295 u66 66)⟩,⟨Z1018,Z4737,(R (R Z7689 u25 25) u89 89),Z1018⟩,⟨Z1847,Z5402,Z1847,Z1847⟩,⟨(R u48 Z2465 48),(R Z6056 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z459,Z3758,Z7087,Z459⟩,⟨Z1192,Z4871,Z1192,Z1192⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨Z2763,Z6260,Z2763,Z2763⟩⟩,⟨⟨Z614,Z4058,(R (R Z7238 u25 25) u89 89),Z614⟩,⟨(R u96 Z1440 96),Z5114,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2122 105),Z5665,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z6470 u85 85),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩⟩,⟨⟨⟨Z158,Z3357,Z6779,Z158⟩,⟨(R u48 (R u32 Z793 32) 48),Z4490,Z7552,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5320,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2345 u125 125),Z5867,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z333,Z3564,(R Z6934 u85 85),Z333⟩,⟨Z1041,Z4774,Z7755,Z1041⟩,⟨Z1867,Z5430,Z1867,Z1867⟩,⟨(R u112 Z2487 112),Z6108,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z497,Z3821,(R Z7113 u85 85),Z497⟩,⟨(R u32 Z1218 32),Z4946,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2002,Z5544,Z2002,Z2002⟩,⟨Z2796,Z6316,Z2796,Z2796⟩⟩,⟨⟨Z651,Z4134,(R (R Z7321 u25 25) u89 89),Z651⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5147,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z5723,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R Z6520 u25 25) u89 89),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z186,Z3417,Z6810,Z186⟩,⟨(R Z931 u114 114),Z4562,Z7588,(R Z931 u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5343,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2385 112),Z5966,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z353,Z3635,Z6963,Z353⟩,⟨Z1119,Z4805,Z1119,Z1119⟩,⟨Z1912,Z5457,Z1912,Z1912⟩,⟨Z2645,Z6138,Z2645,Z2645⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3862,Z7147,(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5011,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2023,Z5580,Z2023,Z2023⟩,⟨Z2832,Z6363,Z2832,Z2832⟩⟩,⟨⟨Z677,Z4214,Z7406,Z677⟩,⟨(R u96 Z1546 96),Z5203,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z5750,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨(R u61 Z3115 61),Z6580,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩⟩,⟨⟨⟨Z262,Z3456,Z6840,Z262⟩,⟨Z980,Z4662,(R (R (R Z7637 u25 25) u85 85) u89 89),Z980⟩,⟨(R Z1812 u97 97),Z5376,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2410 48),Z6008,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z386,Z3670,Z6992,Z386⟩,⟨Z1149,Z4833,Z1149,Z1149⟩,⟨Z1948,Z5480,Z1948,Z1948⟩,⟨(R Z2678 u114 114),(R (R Z6191 u25 25) u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z563,Z3982,(R (R Z7204 u25 25) u89 89),Z563⟩,⟨(R u123 Z1396 123),Z5072,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2048 48),Z5610,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2869,Z6414,Z2869,Z2869⟩⟩,⟨⟨Z720,Z4290,(R (R Z7440 u25 25) u89 89),Z720⟩,⟨(R u32 Z1577 32),Z5253,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),Z5784,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u123 Z3255 123),(R (R Z6720 u25 25) u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41135 ok41135)
