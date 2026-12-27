import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s17334 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141299189956646) (lf 90117) (lf 90117)) (node (lf 12819292335) (lf 134148204118086) (lf 12819292335) (lf 12819292335)) (lf 69826438094895) (lf 981886979388424227)) (node (node (lf 1253401) (lf 693631315811188748) (lf 1253401) (lf 1253401)) (lf 1810637) (lf 1144052860663513274) (lf 7379481342685233922078)) (node (node (lf 1044936280432255140) (lf 115456103563278) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 12618104422856315822162) (lf 3195173) (lf 9372062981116543303732)) (node (node (lf 12685058213) (lf 1125990074983694372) (lf 12685058213) (lf 12685058213)) (lf 14967070927) (lf 3309923) (lf 725164211797442572))) (node (node (node (lf 1188989886728896516) (lf 909824992068845618) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1548465) (lf 1126027458379628648) (lf 1548465) (lf 1548465)) (lf 16577880243) (lf 5829873768000938803216)) (node (node (lf 119859250970779) (lf 909804095509413900) (lf 119859250970779) (lf 119859250970779)) (lf 1712209) (lf 1153061709118423230) (lf 9150368779262130241576)) (node (node (lf 1417357) (lf 9224110711864247484442) (lf 1417357) (lf 1417357)) (lf 14564368585) (lf 3457327) (lf 9150666024534118629430)) (node (node (lf 3825639465) (lf 9076707901557701165092) (lf 3825639465) (lf 3825639465)) (lf 2105567) (lf 3252619) (lf 141299189956622))) (node (node (node (lf 112161729937549) (lf 141304022384710) (lf 112161729937549) (lf 112161729937549)) (lf 1671368) (lf 66528440148023) (lf 9371702673355143708688)) (node (node (lf 1319071) (lf 909817289648668686) (lf 1319071) (lf 1319071)) (lf 1728595) (lf 3252619) (lf 8855419032465845207080)) (node (node (lf 11879702697) (lf 9224173762259030786074) (lf 11879702697) (lf 11879702697)) (lf 138003407855771) (lf 3162439) (lf 9150548940839411433544)) (node (node (lf 16845889723) (lf 111055641034790) (lf 16845889723) (lf 16845889723)) (lf 16577798375) (lf 3506557) (lf 738678859909857306))) (node (node (node (lf 14295670937) (lf 1157562558757945448) (lf 14295670937) (lf 14295670937)) (lf 99740291233317385855918146) (lf 113643749955258445950812216) (lf 9372080975723843518480)) (node (node (lf 12080971941) (lf 97863917256718) (lf 12080971941) (lf 12080971941)) (lf 14564368595) (lf 3244301) (lf 8855364992568851546158)) (node (node (lf 133603213631667) (lf 9224317877447106904090) (lf 133603213631667) (lf 133603213631667)) (lf 14832853149) (lf 3293523) (lf 9372081009808703979598)) (node (node (lf 16980091067) (lf 909824986230341682) (lf 16980091067) (lf 16980091067)) (lf 8255299691) (lf 981871586225446942) (lf 1098962980131733530)))) (node (node (node (node (lf 1161964990027087876) (lf 141300800765990) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 17114325167) (lf 9076743951245441122378) (lf 17114325167) (lf 17114325167)) (lf 1974385) (lf 1080977167783411747)) (node (node (lf 17044376608779) (lf 738667307253137420) (lf 17044376608779) (lf 17044376608779)) (lf 44535523106831) (lf 68727732084797) (lf 9297942726354516951070)) (node (node (lf 1425580) (lf 134148204118030) (lf 1425580) (lf 1425580)) (lf 1108007568621101266) (lf 3162407) (lf 7822347328837284118582)) (node (node (lf 65424767508519) (lf 8560090981101837107236) (lf 65424767508519) (lf 65424767508519)) (lf 14967038111) (lf 3342697) (lf 909815644810723340))) (node (node (node (lf 5033271307) (lf 1157552659529269298) (lf 5033271307) (lf 5033271307)) (lf 1515681) (lf 9224480056519836713138) (lf 6420178585559972954128)) (node (node (lf 10537361549) (lf 1125976880844750860) (lf 10537361549) (lf 10537361549)) (lf 7583965257) (lf 1056893) (lf 9150404808059149271080)) (node (node (lf 61026184060967) (lf 945840589646381082) (lf 61026184060967) (lf 61026184060967)) (lf 51133398212635) (lf 3227955) (lf 9372062982216054931510)) (node (node (lf 12416639157) (lf 9076743930354720194596) (lf 12416639157) (lf 12416639157)) (lf 2105565) (lf 3424633) (lf 141300800765966))) (node (node (node (lf 43433863553039) (lf 141300801060938) (lf 43433863553039) (lf 43433863553039)) (lf 1468216364308684866) (lf 135805995245751) (lf 9297942718657935556624)) (node (node (lf 303139) (lf 1125990074983677966) (lf 303139) (lf 303139)) (lf 1522266157712302146) (lf 3318163) (lf 9372062976718496792620)) (node (node (lf 11879686289) (lf 1098962979258941466) (lf 11879686289) (lf 11879686289)) (lf 9224371956933029675162) (lf 3293511) (lf 8043744299713359953998)) (node (node (lf 16845856923) (lf 945866977925742630) (lf 16845856923) (lf 16845856923)) (lf 66528037642281) (lf 711647908310794256) (lf 1157522971104264218))) (node (node (node (lf 116560313417880) (lf 141304022384750) (lf 116560313417880) (lf 116560313417880)) (lf 99740291233317385788735498) (lf 9445854496202495295672) (lf 7600842268271616311320)) (node (node (lf 1324087979945549858) (lf 127550328717326) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1745107) (lf 3490065) (lf 9371900848231422787630)) (node (node (lf 133053390684339) (lf 1098962979259269146) (lf 133053390684339) (lf 133053390684339)) (lf 16980353229) (lf 3424599) (lf 9372062998708729348180)) (node (node (lf 16980091053) (lf 909824988646293554) (lf 16980091053) (lf 16980091053)) (lf 16980222125) (lf 819750794189783086) (lf 1157562553523453978)))) (node (node (node (node (lf 2751602693) (lf 17247879206) (lf 2751602693) (lf 2751602693)) (node (lf 499769) (lf 1107996566927294538) (lf 499769) (lf 499769)) (lf 16175145137) (lf 1135026961187029027)) (node (node (lf 10404369013426501148682) (lf 738667312084975628) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 61028197556239) (lf 16980599029) (lf 8855364983772758523934)) (node (node (lf 11068316686594672459788) (lf 6567779565245240213530) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973385289) (lf 3309863) (lf 9298086854736732602422)) (node (node (lf 12416639155) (lf 909817289648947236) (lf 12416639155) (lf 12416639155)) (lf 778329) (lf 3309935) (lf 1107974028415385612))) (node (node (node (lf 1155085) (lf 1157560356110778418) (lf 1155085) (lf 1155085)) (lf 2105505) (lf 68727329169461) (lf 7895918111459421437968)) (node (node (lf 10551960982613844549658) (lf 909811792090447886) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 16174948559) (lf 2105597) (lf 9371846801737359360040)) (node (node (lf 11142328850567662002214) (lf 1125984577425555482) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 50033349713947) (lf 3424567) (lf 9298086856935755857978)) (node (node (lf 12416622745) (lf 1125990074984284196) (lf 12416622745) (lf 12416622745)) (lf 2105553) (lf 3195259) (lf 141301337702414))) (node (node (node (lf 1140973581) (lf 1157552661676752978) (lf 1140973581) (lf 1140973581)) (lf 7047028807) (lf 9372063017957968232630) (lf 9371846788543219826704)) (node (node (lf 88253503491431971867082756) (lf 115454224154638) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119861130461395) (lf 3449251) (lf 9150404811357684154414)) (node (node (lf 16174686353) (lf 8560199061995336056858) (lf 16174686353) (lf 16174686353)) (lf 6241869909) (lf 3260747) (lf 9371909873022863589454)) (node (node (lf 4094074925) (lf 1107996566926999590) (lf 4094074925) (lf 4094074925)) (lf 1621361843598065704) (lf 927820693310300176) (lf 1157536165243994138))) (node (node (node (lf 14429708441) (lf 693631310173945868) (lf 14429708441) (lf 14429708441)) (lf 14631420107) (lf 69827377979451) (lf 9372026936926361485336)) (node (node (lf 57727112241189) (lf 137447141326862) (lf 57727112241189) (lf 57727112241189)) (lf 16443449557) (lf 3490073) (lf 9298276001523035996206)) (node (node (lf 64324987412517) (lf 9224470999834437779482) (lf 64324987412517) (lf 64324987412517)) (lf 6376087639) (lf 3408225) (lf 9372062999808240975958)) (node (node (lf 4228309023) (lf 945866977925742662) (lf 4228309023) (lf 4228309023)) (lf 16913105068) (lf 1080959575597105187) (lf 945846092506480676)))) (node (node (node (node (lf 2751668241) (lf 137449758998566) (lf 2751668241) (lf 2751668241)) (node (lf 1564849) (lf 1044950569653698642) (lf 1564849) (lf 1564849)) (lf 16443662547) (lf 5829855753602429288464)) (node (node (lf 120409073901723) (lf 76970511876108) (lf 120409073901723) (lf 120409073901723)) (lf 122059751022794) (lf 69827243729007) (lf 9372062969021915398174)) (node (node (lf 12684992677) (lf 8560027925209495666714) (lf 12684992677) (lf 12684992677)) (lf 8120901657) (lf 3457325) (lf 8855419040162426601526)) (node (node (lf 1107989974287311026) (lf 1125990074983956516) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 106390194915959185433296928) (lf 3441009) (lf 90170758299662))) (node (node (node (lf 112711552868493) (lf 141302814277702) (lf 112711552868493) (lf 112711552868493)) (lf 680003) (lf 1135041812513849524) (lf 9371657637358869921808)) (node (node (lf 270367) (lf 1125984577425457166) (lf 270367) (lf 270367)) (lf 14027432081) (lf 3187075) (lf 9371873823335123632168)) (node (node (lf 7583703087) (lf 8560090975604278968346) (lf 7583703087) (lf 7583703087)) (lf 138003676356819) (lf 3408193) (lf 8855365006862502707272)) (node (node (lf 67623924949019) (lf 945853783786012710) (lf 67623924949019) (lf 67623924949019)) (lf 876579) (lf 3309947) (lf 135250735710222))) (node (node (node (lf 936845490254913676) (lf 1157562557281550418) (lf 936845490254913676) (lf 936845490254913676)) (lf 1663051) (lf 66528440393785) (lf 9371873810140984098832)) (node (node (lf 99517413531813) (lf 137447141064718) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 3178761) (lf 8855337970971087274030)) (node (node (lf 1378131176279400482) (lf 9224281848650087874586) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 8389369885) (lf 3490127) (lf 9371927887421373104206)) (node (node (lf 8389107741) (lf 127550731649062) (lf 8389107741) (lf 8389107741)) (lf 1117024664621465768) (lf 981868287690563608) (lf 1157552657918656538))) (node (node (node (lf 1761439) (lf 909804095508955148) (lf 1761439) (lf 1761439)) (lf 1679563) (lf 139105067229371) (lf 9371846795140289593372)) (node (node (lf 128105521160357) (lf 1098989367538040846) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 3359007) (lf 9371846808334429126708)) (node (node (lf 12148170917) (lf 909817289648685092) (lf 12148170917) (lf 12148170917)) (lf 8523604047) (lf 3162467) (lf 9372081028500401651824)) (node (node (lf 12819325111) (lf 1107996566926999622) (lf 12819325111) (lf 12819325111)) (lf 69826572574767) (lf 981883680853491747) (lf 1157560355171254308))))) (node (node (node (node (node (lf 548869) (lf 10805100582) (lf 548869) (lf 548869)) (node (lf 12819292319) (lf 137447141654598) (lf 12819292319) (lf 12819292319)) (lf 13503521126143666798638) (lf 981896874993221667)) (node (node (lf 1261056277933719577) (lf 9002704739286475030540) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 14832738445) (lf 1144052860663316666) (lf 7600842271570151194654)) (node (node (lf 12550791341) (lf 1098993765584617486) (lf 12550791341) (lf 12550791341)) (lf 14564384979) (lf 3260709) (lf 8855337975369133785142)) (node (node (lf 9002857885867424759972) (lf 801730898323456036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114587355) (lf 3342691) (lf 88520081588236))) (node (node (node (lf 1188989886728962052) (lf 1157536166854606898) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1548449) (lf 1126034055449444462) (lf 1548449) (lf 1548449)) (lf 16846315731) (lf 6198808649475800924176)) (node (node (lf 1286173) (lf 76973196492812) (lf 1286173) (lf 1286173)) (lf 7583965263) (lf 1153061708849987774) (lf 7379517376979811090472)) (node (node (lf 11879686285) (lf 801725399423041562) (lf 11879686285) (lf 11879686285)) (lf 14564270233) (lf 3506479) (lf 9298239977124063477814)) (node (node (lf 8120639541) (lf 9224281854147646013476) (lf 8120639541) (lf 8120639541)) (lf 1826977) (lf 3277175) (lf 10805100558))) (node (node (node (lf 112161730035853) (lf 945866983227408458) (lf 112161730035853) (lf 112161730035853)) (lf 1736904) (lf 69826975031351) (lf 7600842263873569800208)) (node (node (lf 1319069) (lf 945846087204503566) (lf 1319069) (lf 1319069)) (lf 50033618231379) (lf 3260675) (lf 9298239969427482083368)) (node (node (lf 11879702673) (lf 909811792090808346) (lf 11879702673) (lf 11879702673)) (lf 138003407790235) (lf 3211591) (lf 8855419050058031251528)) (node (node (lf 12550824091) (lf 115454224416806) (lf 12550824091) (lf 12550824091)) (lf 16510681319) (lf 3359103) (lf 88521021112346))) (node (node (node (lf 14295670941) (lf 141303619682414) (lf 14295670941) (lf 14295670941)) (lf 99739700883462732043010058) (lf 113643749955257345633878072) (lf 6198808653873847435288)) (node (node (lf 12081004709) (lf 1107983372787269646) (lf 12081004709) (lf 12081004709)) (lf 14564368595) (lf 3211535) (lf 9150512897748741242926)) (node (node (lf 102266796671155) (lf 1044919783328120858) (lf 102266796671155) (lf 102266796671155)) (lf 14832804045) (lf 3342675) (lf 9371909876321398472788)) (node (node (lf 12685058221) (lf 97863917420594) (lf 12685058221) (lf 12685058221)) (lf 7449960523) (lf 1144001175226703902) (lf 1157559254988521498)))) (node (node (node (node (lf 106501) (lf 115459526115366) (lf 106501) (lf 106501)) (node (lf 17114325151) (lf 9224317903835385970762) (lf 17114325151) (lf 17114325151)) (lf 13577380161132323012656) (lf 1144027563506122787)) (node (node (lf 32437673631771) (lf 7453223273088327909388) (lf 32437673631771) (lf 32437673631771)) (lf 52232104534087) (lf 14020102025499227619388) (lf 9371729702649489375262)) (node (node (lf 1523884) (lf 137447141654542) (lf 1523884) (lf 1523884)) (lf 5973401685) (lf 3211559) (lf 7896134305132256542774)) (node (node (lf 65424633258023) (lf 801730901007810596) (lf 65424633258023) (lf 65424633258023)) (lf 17114587343) (lf 3211631) (lf 945844441829752844))) (node (node (node (lf 1812062219) (lf 97867340300338) (lf 1812062219) (lf 1812062219)) (lf 2105529) (lf 68727597867093) (lf 6641539514444890226704)) (node (node (lf 8117414157133615939724) (lf 738675003700232206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7583965201) (lf 1056889) (lf 9371765736944066543656)) (node (node (lf 34637770711055) (lf 1044919782924927002) (lf 34637770711055) (lf 34637770711055)) (lf 67626341195859) (lf 3277107) (lf 9372080996614564446262)) (node (node (lf 12416639145) (lf 9224317882944665042980) (lf 12416639145) (lf 12416639145)) (lf 1810593) (lf 3449251) (lf 115454224113678))) (node (node (node (lf 43433863667727) (lf 1157559258209747018) (lf 43433863667727) (lf 43433863667727)) (lf 1468220762355195970) (lf 135805189939383) (lf 9371729694952907980816)) (node (node (lf 319523) (lf 97859890626574) (lf 319523) (lf 319523)) (lf 1522266157846519874) (lf 3326211) (lf 7600869301964008489006)) (node (node (lf 16174686381) (lf 1107970178647900186) (lf 16174686381) (lf 16174686381)) (lf 9224371956933029609626) (lf 3342663) (lf 8855401038958056620110)) (node (node (lf 9224227824150620029082) (lf 1044946171204288550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129453998121) (lf 756683906732064784) (lf 88521021374490))) (node (node (node (lf 14228553880) (lf 1157560360539963508) (lf 14228553880) (lf 14228553880)) (lf 120410416455883) (lf 2056315) (lf 9371765728147973521432)) (node (node (lf 1324087980348203042) (lf 7382548494) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16443416787) (lf 3408153) (lf 9150548926545760272430)) (node (node (lf 133053390700723) (lf 1107970178648227866) (lf 133053390700723) (lf 133053390700723)) (lf 14832738461) (lf 3539287) (lf 9150566962934502342742)) (node (node (lf 16980091037) (lf 9224281861844227407922) (lf 16980091037) (lf 16980091037)) (lf 16913400012) (lf 927837185984806947) (lf 90170758316068)))) (node (node (node (node (lf 4899086341) (lf 141303619682342) (lf 4899086341) (lf 4899086341)) (node (lf 466993) (lf 1126010965705211978) (lf 466993) (lf 466993)) (lf 1153054011328954544) (lf 1144034160575987747)) (node (node (lf 102815008792731) (lf 9076536751577721241612) (lf 102815008792731) (lf 102815008792731)) (lf 61028197523471) (lf 16980598973) (lf 9150512888952648220702)) (node (node (lf 1351112876781576228) (lf 738675005982015514) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 8120901717) (lf 3326247) (lf 9371873831031705026614)) (node (node (lf 12819292339) (lf 945846087204782116) (lf 12819292339) (lf 12819292339)) (lf 778321) (lf 3342703) (lf 1125988426924900364))) (node (node (node (lf 24740957921293) (lf 1157562555134066738) (lf 24740957921293) (lf 24740957921293)) (lf 9445588753034933305504) (lf 1135043461982863572) (lf 8855148803294062952464)) (node (node (lf 10551960982613844549646) (lf 945840589646282766) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 14027448465) (lf 2105593) (lf 8043708250025619996712)) (node (node (lf 12752126127) (lf 801725400765317146) (lf 12752126127) (lf 12752126127)) (lf 67626072694811) (lf 3473719) (lf 9371873833230728282170)) (node (node (lf 16711622837) (lf 9224480012531250675748) (lf 16711622837) (lf 16711622837)) (lf 1712289) (lf 3219847) (lf 141302814277646))) (node (node (node (lf 82209907429036952849072140) (lf 141301337931858) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15638077641) (lf 9372063017957162926262) (lf 7896134284241535614992)) (node (node (lf 10773096719422698307588) (lf 7382286350) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 133055269994707) (lf 3482023) (lf 9371765740242601426990)) (node (node (lf 8855234388183685070992) (lf 909811794506760218) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8389369947) (lf 3293515) (lf 8855419053356566134862)) (node (node (lf 8389107765) (lf 1126010965704917030) (lf 8389107765) (lf 8389107765)) (lf 136905372803303) (lf 981863889644052496) (lf 945840589646340122))) (node (node (node (lf 1499289) (lf 738667307118739468) (lf 1499289) (lf 1499289)) (lf 1679437) (lf 68727731871803) (lf 9372062965723380514840)) (node (node (lf 7046766631) (lf 945866977925742606) (lf 7046766631) (lf 7046766631)) (lf 16443482325) (lf 3277083) (lf 9372062977818008420398)) (node (node (lf 101716973740197) (lf 9224480007033692536858) (lf 101716973740197) (lf 101716973740197)) (lf 6376087631) (lf 3440993) (lf 9150666044325327929434)) (node (node (lf 4228243487) (lf 1044946171204288582) (lf 4228243487) (lf 4228243487)) (lf 69826572574827) (lf 1116988373153112110) (lf 1157540563961659428)))) (node (node (node (node (lf 4899151889) (lf 141304022384678) (lf 4899151889) (lf 4899151889)) (node (lf 1564833) (lf 1098993765584846930) (lf 1564833) (lf 1564833)) (lf 16443662515) (lf 6198790635077291409424)) (node (node (lf 102265185861787) (lf 909804095509151756) (lf 102265185861787) (lf 102265185861787)) (lf 13960339658) (lf 115457138711704186634616894) (lf 7379481348182792060968)) (node (node (lf 11611185293) (lf 738675008666370074) (lf 11611185293) (lf 11611185293)) (lf 14564384981) (lf 3359023) (lf 9150566945342316298294)) (node (node (lf 1515577) (lf 7748542328248197529636) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3457393) (lf 8657354766))) (node (node (node (lf 112711552966797) (lf 17247879238) (lf 112711552966797) (lf 112711552966797)) (lf 14295867593) (lf 2023543) (lf 6862945479326081286160)) (node (node (lf 270365) (lf 90162503909390) (lf 270365) (lf 270365)) (lf 16174948553) (lf 3195139) (lf 8855401018067335692328)) (node (node (lf 7583703081) (lf 801725403449671706) (lf 7583703081) (lf 7583703081)) (lf 122610245066907) (lf 3440961) (lf 9150512912042392404040)) (node (node (lf 12685107379) (lf 97863917256742) (lf 12685107379) (lf 12685107379)) (lf 194620672196642) (lf 3391869) (lf 141303753916430))) (node (node (node (lf 114361021759633) (lf 141302814326888) (lf 114361021759633) (lf 114361021759633)) (lf 58829979623499) (lf 66528306077785) (lf 9371900831738748370960)) (node (node (lf 98967590600869) (lf 97861232902158) (lf 98967590600869) (lf 98967590600869)) (lf 1531274456747122770) (lf 3211529) (lf 9150485876150976970798)) (node (node (lf 1378133375302656034) (lf 8560235090792355086362) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 14832853205) (lf 3195219) (lf 9150666037728258162766)) (node (node (lf 12685107381) (lf 134148204118054) (lf 12685107381) (lf 12685107381)) (lf 1080992019110232232) (lf 981870486713819164) (lf 88521021702170))) (node (node (node (lf 14429905055) (lf 76973196034060) (lf 14429905055) (lf 14429905055)) (lf 13758980237) (lf 140204578660539) (lf 9371900838335818137628)) (node (node (lf 101166882300068) (lf 1107996566926999566) (lf 101166882300068) (lf 101166882300068)) (lf 48934106587207) (lf 3490079) (lf 9371873829932193398836)) (node (node (lf 134702322573477) (lf 945846087204519972) (lf 134702322573477) (lf 134702322573477)) (lf 6375989279) (lf 3195235) (lf 17247248398)) (node (node (lf 12819325103) (lf 1126010965704917062) (lf 12819325103) (lf 12819325103)) (lf 62129856700463) (lf 927841584031383587) (lf 1125990077601628196))))) (node (node (node (node (node (lf 286731) (lf 17247551526) (lf 286731) (lf 286731)) (node (lf 17114325175) (lf 1108019656671526982) (lf 17114325175) (lf 17114325175)) (lf 13503584177088541343790) (lf 963883575726948387)) (node (node (lf 1777817) (lf 9076491715581447454732) (lf 1777817) (lf 1777817)) (lf 1679501) (lf 1135045111048782010) (lf 8855220868584682405918)) (node (node (lf 12483674284) (lf 1126015363751493646) (lf 12483674284) (lf 12483674284)) (lf 14967038163) (lf 3309861) (lf 9150485880549023481910)) (node (node (lf 1499191) (lf 7453286336677250744356) (lf 1499191) (lf 1499191)) (lf 14967070879) (lf 3211625) (lf 801729253753634828))) (node (node (node (lf 1006739467) (lf 945853789087875122) (lf 1006739467) (lf 1006739467)) (node (lf 2105533) (lf 1126035154961088622) (lf 2105533) (lf 2105533)) (lf 16846315699) (lf 7600761199080276983824)) (node (node (lf 10478164998020239958042) (lf 909804097925365772) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5436465169) (lf 2105473) (lf 8043600163634562908200)) (node (node (lf 1433647) (lf 84667093270554) (lf 1433647) (lf 1433647)) (lf 16711884953) (lf 3162419) (lf 9372026953419035902006)) (node (node (lf 8120639529) (lf 8560235096289913225252) (lf 8120639529) (lf 8120639529)) (lf 1810649) (lf 3309943) (lf 17247551502))) (node (node (node (lf 25840603766799) (lf 1157540566511796298) (lf 25840603766799) (lf 25840603766799)) (lf 1736908) (lf 1684412239320891446) (lf 8855220860888101011472)) (node (node (lf 1319065) (lf 90167335747598) (lf 1319065) (lf 1319065)) (lf 12470404365078758056002) (lf 3285391) (lf 9372026945722454507560)) (node (node (lf 16174686383) (lf 945840589646643226) (lf 16174686383) (lf 16174686383)) (lf 9224371956933029675210) (lf 3227975) (lf 9372026963314640552008)) (node (node (lf 16845856947) (lf 7382548518) (lf 16845856947) (lf 16845856947)) (lf 1908841) (lf 3383707) (lf 141297579245594))) (node (node (node (lf 12080873624) (lf 135250735710318) (lf 12080873624) (lf 12080873624)) (lf 99740291179273090748661770) (lf 136905775554777) (lf 6198817661073102192664)) (node (node (lf 30239724216359) (lf 111055641034766) (lf 30239724216359) (lf 30239724216359)) (lf 14832804051) (lf 3244303) (lf 9298086850338686091310)) (node (node (lf 1089973376620331187) (lf 9003056027753991962650) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 16980353237) (lf 3391829) (lf 9371927890719907987540)) (node (node (lf 12685058205) (lf 1098976173398474802) (lf 12685058205) (lf 12685058205)) (lf 8255266891) (lf 981877083783626787) (lf 1107974029354909722)))) (node (node (node (node (lf 303109) (lf 141301337702438) (lf 303109) (lf 303109)) (node (lf 516157) (lf 1044946171607187530) (lf 516157) (lf 516157)) (lf 111225898279995991730552880) (lf 981902372551442467)) (node (node (lf 50029859676187) (lf 7748371178268217606156) (lf 50029859676187) (lf 50029859676187)) (lf 61028197556295) (lf 14020102025499227422780) (lf 9150404802561591132190)) (node (node (lf 1523886) (lf 1108019656671526926) (lf 1523886) (lf 1523886)) (lf 5973401673) (lf 3227943) (lf 8855364996966898057270)) (node (node (lf 65425170161703) (lf 9076599815166644076580) (lf 65425170161703) (lf 65425170161703)) (lf 14966972575) (lf 3244399) (lf 1157540562351046668))) (node (node (node (lf 5033287691) (lf 141299190448178) (lf 5033287691) (lf 5033287691)) (lf 1450145) (lf 68727597867061) (lf 6715326490739862650896)) (node (node (lf 1302559) (lf 84664945688590) (lf 1302559) (lf 1302559)) (lf 14027448525) (lf 1056881) (lf 7600959370658021179432)) (node (node (lf 61026049777679) (lf 84669777625114) (lf 61026049777679) (lf 61026049777679)) (lf 52232909840411) (lf 3309875) (lf 7896134307331279798330)) (node (node (lf 12416639129) (lf 1044925280886259748) (lf 12416639129) (lf 12416639129)) (lf 2105561) (lf 3506553) (lf 115459526115342))) (node (node (node (lf 9961593105863934074890) (lf 1157560357721391178) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1468220762757849154) (lf 9372063017957968363734) (lf 9150404794865009737744)) (node (node (lf 417827) (lf 4697931790) (lf 417827) (lf 417827)) (lf 120410953392339) (lf 3350935) (lf 7600878309163263246382)) (node (node (lf 11879653521) (lf 1125984577425817626) (lf 11879653521) (lf 11879653521)) (lf 9224362949183415074970) (lf 3195211) (lf 9150548944137946316878)) (node (node (lf 4094124085) (lf 111058056986662) (lf 4094124085) (lf 4094124085)) (lf 66527500509225) (lf 783705503086960656) (lf 141297579507738))) (node (node (node (lf 14228553884) (lf 1157562559563251828) (lf 14228553884) (lf 14228553884)) (lf 13826097355) (lf 69827377979499) (lf 9371873814539030609944)) (node (node (lf 1384489) (lf 134148203790350) (lf 1384489) (lf 1384489)) (lf 16443449557) (lf 3424537) (lf 9371909855430677545006)) (node (node (lf 1482805) (lf 1125984577426145306) (lf 1482805) (lf 1482805)) (lf 16980353181) (lf 3318163) (lf 9371927891819419615318)) (node (node (lf 4228341807) (lf 945853785665323058) (lf 4228341807) (lf 4228341807)) (lf 16913399980) (lf 927837185984978990) (lf 90170758578212)))) (node (node (node (node (lf 4899151877) (lf 135250735710246) (lf 4899151877) (lf 4899151877)) (node (lf 96718788214909369626001440) (lf 9224471026222716846154) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16577896691) (lf 1144046255204073507)) (node (node (lf 120407194837147) (lf 9224110704167666089996) (lf 120407194837147) (lf 120407194837147)) (lf 100949364644900102929432590) (lf 9445872513900345000124) (lf 9371873817837565493278)) (node (node (lf 11879686309) (lf 7453223280784909303834) (lf 11879686309) (lf 11879686309)) (lf 5973385241) (lf 3375405) (lf 9371900852629469298742)) (node (node (lf 16577388723) (lf 90167336026148) (lf 16577388723) (lf 16577388723)) (lf 761945) (lf 3375473) (lf 88521021014030))) (node (node (node (lf 42334217707533) (lf 141300800766022) (lf 42334217707533) (lf 42334217707533)) (lf 581699) (lf 1135043461982863540) (lf 9150296708473952649232)) (node (node (lf 12819095707) (lf 84669777526798) (lf 12819095707) (lf 12819095707)) (lf 14027432137) (lf 2105585) (lf 8855364989270316662824)) (node (node (lf 1450033) (lf 7453286331179692605466) (lf 1450033) (lf 1450033)) (lf 67626072629275) (lf 3350935) (lf 9371900854828492554298)) (node (node (lf 16711622809) (lf 97861232902182) (lf 16711622809) (lf 16711622809)) (lf 9445732885817342951584) (lf 3244411) (lf 17247879182))) (node (node (node (lf 96767761850508) (lf 1157559258746617938) (lf 96767761850508) (lf 96767761850508)) (lf 15638143177) (lf 9372058511608756486326) (lf 8043708236831480463376)) (node (node (lf 10773132748219717271556) (lf 134148203528206) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 133055538430163) (lf 3514795) (lf 7600896323561772761134)) (node (node (lf 1466419) (lf 9002920919765170602010) (lf 1466419) (lf 1466419)) (lf 6241820749) (lf 3342667) (lf 9150566958536455831630)) (node (node (lf 4094009373) (lf 115456103563302) (lf 4094009373) (lf 4094009373)) (lf 128108608430249) (lf 1143993478645309456) (lf 945844442769276954))) (node (node (node (lf 1761433) (lf 76968364195852) (lf 1761433) (lf 1761433)) (lf 1495245659191222284) (lf 69827243499579) (lf 6420178592157042720796)) (node (node (lf 7046766629) (lf 1044946171204288526) (lf 7046766629) (lf 7046766629)) (lf 1810645) (lf 3391773) (lf 9372080992216517935150)) (node (node (lf 12416622771) (lf 801730896981180452) (lf 12416622771) (lf 12416622771)) (lf 6376087583) (lf 3473761) (lf 9372063002007264231514)) (node (node (lf 8523341871) (lf 111058056986694) (lf 8523341871) (lf 8523341871)) (lf 62129856929871) (lf 1144009971319816227) (lf 90170758905892)))) (node (node (node (node (lf 4899282961) (lf 97867339972658) (lf 4899282961) (lf 4899282961)) (node (lf 2105535) (lf 1108000964973805650) (lf 2105535) (lf 2105535)) (lf 16846348531) (lf 6862873421732043227152)) (node (node (lf 119857371906203) (lf 945832893064986636) (lf 119857371906203) (lf 119857371906203)) (lf 14899871951) (lf 115457138711701987074490430) (lf 7600842277067709333544)) (node (node (lf 1417381) (lf 9002749782979330211866) (lf 1417381) (lf 1417381)) (lf 14564384969) (lf 3408175) (lf 9298140897932261146678)) (node (node (lf 3825655849) (lf 8560199067492894195748) (lf 3825655849) (lf 3825655849)) (lf 1827033) (lf 3482023) (lf 17247289358))) (node (node (node (lf 94568470151309) (lf 141303619682374) (lf 94568470151309) (lf 94568470151309)) (lf 14228750536) (lf 69827109511255) (lf 8043537100045640073232)) (node (node (lf 270361) (lf 801730896981164046) (lf 270361) (lf 270361)) (lf 14027399313) (lf 3219847) (lf 9150548923247225389096)) (node (node (lf 7583703057) (lf 9002812833374113513498) (lf 7583703057) (lf 7583703057)) (lf 138003407855819) (lf 3473729) (lf 9371873840927309676616)) (node (node (lf 12685107355) (lf 1107983372787269670) (lf 12685107355) (lf 12685107355)) (lf 1990887) (lf 3416479) (lf 137449758998542))) (node (node (node (lf 936845490254913676) (lf 1157559260223012968) (lf 936845490254913676) (lf 936845490254913676)) (lf 58829040082955) (lf 66528305946681) (lf 9372026932528314974224)) (node (node (lf 98967590600869) (lf 909824986230177806) (lf 98967590600869) (lf 98967590600869)) (lf 12544308438262711230546) (lf 3293449) (lf 7896134300734210031662)) (node (node (lf 1378133375436873762) (lf 945840591525789722) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 14832853197) (lf 3227987) (lf 9372026966613175435342)) (node (node (lf 12685107373) (lf 135247849963558) (lf 12685107373) (lf 12685107373)) (lf 1117020816129196200) (lf 783713199668355102) (lf 141297579835418))) (node (node (node (lf 1761463) (lf 6051225687487578062860) (lf 1761463) (lf 1761463)) (lf 13758980237) (lf 138005018534075) (lf 9372062967922403770396)) (node (node (lf 1044936280432255140) (lf 1126010965704917006) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 52232641470535) (lf 3522847) (lf 9371900851529957670964)) (node (node (lf 16443154611) (lf 90167335764004) (lf 16443154611) (lf 16443154611)) (lf 8523603999) (lf 3228003) (lf 17247879201)) (node (node (lf 12819325087) (lf 115456103563334) (lf 12819325087) (lf 12819325087)) (lf 69826438324303) (lf 981884780365135907) (lf 1157562554194542628))))) (node (node (node (node (node (lf 548875) (lf 111061479538726) (lf 548875) (lf 548875)) (node (lf 12819226783) (lf 945866979804856394) (lf 12819226783) (lf 12819226783)) (lf 13503584176538449985582) (lf 981897974504865827)) (node (node (lf 1269787) (lf 9224065668171392303116) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 1144052310303523002) (lf 9150368773764572102686)) (node (node (lf 12483674284) (lf 127550731649038) (lf 12483674284) (lf 12483674284)) (lf 16577650899) (lf 3326245) (lf 9371846809433940754486)) (node (node (lf 31339772796967) (lf 7748434241857140441124) (lf 31339772796967) (lf 31339772796967)) (lf 14967038159) (lf 3309929) (lf 88520081850380))) (node (node (node (lf 1812045835) (lf 1157540564901183538) (lf 1812045835) (lf 1812045835)) (lf 1515697) (lf 16309182643) (lf 6198817656675055681552)) (node (node (lf 10478164998020239958028) (lf 9224281840953506480140) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 5436448841) (lf 1056895) (lf 8855256902879259574312)) (node (node (lf 26941189316623) (lf 909811792090546202) (lf 26941189316623) (lf 26941189316623)) (lf 1794139) (lf 3195187) (lf 9298276005921082507318)) (node (node (lf 8120639513) (lf 945846089083928612) (lf 8120639513) (lf 8120639513)) (lf 1810641) (lf 3408249) (lf 111061479538702))) (node (node (node (lf 43432789811215) (lf 1157552661139882058) (lf 43432789811215) (lf 43432789811215)) (lf 12027664488512367419458) (lf 1684415537855774774) (lf 9150368766067990708240)) (node (node (lf 1319057) (lf 1107975676205760526) (lf 1319057) (lf 1319057)) (lf 1522263958689046594) (lf 3293443) (lf 9372062974519473537064)) (node (node (lf 11879686313) (lf 84669777887258) (lf 11879686313) (lf 11879686313)) (lf 8191345281055680184474) (lf 3260743) (lf 9372062992111659581512)) (node (node (lf 138001260109979) (lf 137447141326886) (lf 138001260109979) (lf 138001260109979)) (lf 66528037642313) (lf 3473791) (lf 801729254693158938))) (node (node (node (lf 14228357272) (lf 141303753916526) (lf 14228357272) (lf 14228357272)) (lf 99740291233316286277107722) (lf 9445854497302812229816) (lf 8043537104443686584344)) (node (node (lf 1324083581899038754) (lf 115454224416782) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 16443416787) (lf 3293455) (lf 9371873826633658515502)) (node (node (lf 133053122248883) (lf 9224416956638909235226) (lf 133053122248883) (lf 133053122248883)) (lf 14832803997) (lf 3424597) (lf 9372026969911710318676)) (node (node (lf 12684992669) (lf 7748542335944778924082) (lf 12684992669) (lf 12684992669)) (lf 16174915757) (lf 981879282806915107) (lf 1157560354500165658)))) (node (node (node (node (lf 2483134469) (lf 141302814277670) (lf 2483134469) (lf 2483134469)) (node (lf 516153) (lf 1098989367538335818) (lf 516153) (lf 516153)) (lf 13577380161131920359472) (lf 1080983764853276707)) (node (node (lf 50029725442059) (lf 8560027917512914272268) (lf 50029725442059) (lf 50029725442059)) (lf 43435743043599) (lf 14020102025498824769596) (lf 7896134291938117009438)) (node (node (lf 1417261) (lf 738675003834531866) (lf 1417261) (lf 1417261)) (lf 8120901719) (lf 3260711) (lf 9150512902146787754038)) (node (node (lf 11437260579666835947558) (lf 9224173767756588924964) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 17114587295) (lf 3285391) (lf 1157559254048997388))) (node (node (node (lf 5033385995) (lf 1157559256599134258) (lf 5033385995) (lf 5033385995)) (lf 2105521) (lf 66528305913909) (lf 7600770206279531741200)) (node (node (lf 10551960966121102983182) (lf 801725399422943246) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 14027448521) (lf 2105599) (lf 7896107275837910876200)) (node (node (lf 11142112670088899641358) (lf 1107970178647638042) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 67626072694859) (lf 3326259) (lf 8043708259921224646714)) (node (node (lf 12416622761) (lf 1107975676206366756) (lf 12416622761) (lf 12416622761)) (lf 1777825) (lf 3187075) (lf 115457378631694))) (node (node (node (lf 9961593105864873598986) (lf 1157562556744679498) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1646665) (lf 9372063017957968363702) (lf 9371765723749927010320)) (node (node (lf 1351717) (lf 111055640772622) (lf 1351717) (lf 1351717)) (lf 133605361377491) (lf 3416479) (lf 7896026214343152943150)) (node (node (lf 16174686377) (lf 7748542322750639390746) (lf 16174686377) (lf 16174686377)) (lf 9224371956382669815962) (lf 3244363) (lf 9298122896727891165262)) (node (node (lf 8389107771) (lf 1098989367538040870) (lf 8389107771) (lf 8389107771)) (lf 1621357445551554600) (lf 783705504496336912) (lf 909815645750247450))) (node (node (node (lf 1302681) (lf 1157562559697469558) (lf 1302681) (lf 1302681)) (lf 14631403723) (lf 69827377979483) (lf 9371900836136794882072)) (node (node (lf 2751782949) (lf 135247849635854) (lf 2751782949) (lf 2751782949)) (lf 1777877) (lf 3473689) (lf 9150666020136072118318)) (node (node (lf 33538661834789) (lf 9076897047244492931098) (lf 33538661834789) (lf 33538661834789)) (lf 1826911) (lf 3375457) (lf 9150666042126304673878)) (node (node (lf 4228309039) (lf 1125997771565678642) (lf 4228309039) (lf 4228309039)) (lf 16107798700) (lf 981880382318559267) (lf 909817295487451172)))) (node (node (node (node (lf 4899282949) (lf 141303753916454) (lf 4899282949) (lf 4899282949)) (node (lf 1564861) (lf 9224480033421971603530) (lf 1564861) (lf 1564861)) (lf 16846332147) (lf 5756068777307456864272)) (node (node (lf 120409073885339) (lf 801717702841647116) (lf 120409073885339) (lf 120409073885339)) (lf 122059751022794) (lf 2089087) (lf 9371900839435329765406)) (node (node (lf 1450157) (lf 7748371185964799000602) (lf 1450157) (lf 1450157)) (lf 8120901705) (lf 3391789) (lf 9298122883533751631926)) (node (node (lf 16577454263) (lf 1107975676206039076) (lf 16577454263) (lf 16577454263)) (lf 729169) (lf 3408241) (lf 141297579147278))) (node (node (node (lf 81000834017453136196747268) (lf 141301337702470) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 614467) (lf 1117027414004367540) (lf 9297870661063897497616)) (node (node (lf 999903581619609754) (lf 1107970178647539726) (lf 999903581619609754) (lf 999903581619609754)) (lf 16174948557) (lf 3162371) (lf 9150512894450206359592)) (node (node (lf 3288719377) (lf 7748434236359582302234) (lf 3288719377) (lf 3288719377)) (lf 138003542139091) (lf 3375425) (lf 9372062984415078187066)) (node (node (lf 1531963) (lf 909824986230177830) (lf 1531963) (lf 1531963)) (lf 876611) (lf 3277179) (lf 141303619682318))) (node (node (node (lf 114359947894924) (lf 1157560358258262098) (lf 114359947894924) (lf 114359947894924)) (lf 127557846040777) (lf 66528440393833) (lf 9150512881256066826256)) (node (node (lf 10773132750418740527108) (lf 135247849373710) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 133055538446547) (lf 3383707) (lf 7600959373956556062766)) (node (node (lf 32439284441139) (lf 9076707896060143026202) (lf 32439284441139) (lf 32439284441139)) (lf 8389369941) (lf 3440973) (lf 9298140911126400680014)) (node (node (lf 8389107757) (lf 1126015363751493670) (lf 8389107757) (lf 8389107757)) (lf 132506789159081) (lf 756688304778575896) (lf 1157540563290570778))) (node (node (node (lf 14429905049) (lf 76970511679500) (lf 14429905049) (lf 14429905049)) (lf 14832738507) (lf 13946306040904549089338) (lf 9371765730346996776988)) (node (node (lf 128104984289445) (lf 111058056986638) (lf 128104984289445) (lf 128104984289445)) (lf 2007253) (lf 3490077) (lf 9371765743541136310324)) (node (node (lf 103915996995749) (lf 90164651409444) (lf 103915996995749) (lf 103915996995749)) (lf 6376054815) (lf 3514795) (lf 9372063014101892137072)) (node (node (lf 8523341855) (lf 1098989367538040902) (lf 8523341855) (lf 8523341855)) (lf 69826572574799) (lf 1144009971319988270) (lf 1107975679092113444)))) (node (node (node (node (lf 4899282969) (lf 141299190120498) (lf 4899282969) (lf 4899282969)) (node (lf 1548473) (lf 1126015363751723090) (lf 1548473) (lf 1548473)) (lf 16577880275) (lf 8043465042451602014224)) (node (node (lf 119859250954395) (lf 76973196230668) (lf 119859250954395) (lf 119859250954395)) (lf 14899863754) (lf 9445881521099733975230) (lf 8855220874082240544808)) (node (node (lf 1548461) (lf 9076536759274302636058) (lf 1548461) (lf 1548461)) (lf 16711885015) (lf 3440943) (lf 9371927874227233570870)) (node (node (lf 8120639543) (lf 909817292064899108) (lf 8120639543) (lf 8120639543)) (lf 1827025) (lf 3211639) (lf 97867339808782))) (node (node (node (lf 112160656195725) (lf 141303753916486) (lf 112160656195725) (lf 112160656195725)) (lf 14228750536) (lf 69827109511223) (lf 9150341744470226436112)) (node (node (lf 270353) (lf 90164651393038) (lf 270353) (lf 270353)) (lf 16174948497) (lf 3227907) (lf 9371909852132142661672)) (node (node (lf 11879702701) (lf 9076599809669085937690) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 3547567) (lf 8855401035659521736776)) (node (node (lf 12819325107) (lf 1125997771565187110) (lf 12819325107) (lf 12819325107)) (lf 1982694) (lf 3441021) (lf 141304022384654))) (node (node (node (lf 12147990681) (lf 1157560359734657128) (lf 12147990681) (lf 12147990681)) (lf 58829174300683) (lf 113643749955258445950943288) (lf 9372062961325334003728)) (node (node (lf 11544101029) (lf 945853783786012686) (lf 11544101029) (lf 11544101029)) (lf 1531287651155116117) (lf 3326217) (lf 8043708253324154880046)) (node (node (lf 102816619602099) (lf 9002956948562189631514) (lf 102816619602099) (lf 102816619602099)) (lf 16980353243) (lf 3277139) (lf 9372062995410194464846)) (node (node (lf 12685107357) (lf 137447141654566) (lf 12685107357) (lf 12685107357)) (lf 1117024664621220008) (lf 927828389891694622) (lf 1098962979258638362))) (node (node (node (lf 117659959279768) (lf 693631313126834188) (lf 117659959279768) (lf 117659959279768)) (lf 1712333) (lf 1144052860663513306) (lf 9150341752166807830558)) (node (node (lf 127555698294953) (lf 1044950569250865166) (lf 127555698294953) (lf 127555698294953)) (lf 65426781003847) (lf 3178789) (lf 9372026952319524274228)) (node (node (lf 12416622757) (lf 1107975676205776932) (lf 12416622757) (lf 12416622757)) (lf 14967070935) (lf 3260771) (lf 88520081391628)) (node (node (lf 17114325179) (lf 127550731649094) (lf 17114325179) (lf 17114325179)) (lf 61030076637231) (lf 1144014369366392867) (lf 97867339808806))))))
set_option maxRecDepth 524288 in
private def p17334 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x103c1558a710c9d0b76215831306ae118c16e8ab50b4d04a609482a988322962094c4af09661ca43c784b501da12c41f68acf0bfe1cac11581290dee2ab421383bf02d606dc154842b05d21c52154c85d0782204c4358863157e21b407483e10a16143c25e84c50b62168c23b8447064e0be416b4129895e12cc3948707062e12d439282a909622b3c39584a5045e087421681a308c616a4409886309a21664207812902661b4a3c7c4b509620fac1f684af09661ca4395822b15a22ae41ea83bf084e2ab437b842d096a12c41f681210f6e1e3a55cc4af096a12c41f58ad1159e12cc394872b10ba10b455c86f695a312cc2588419047610ca567c4af096a1c94259872907921aac1e28acd845e2b2e1158ac99512040255cc4b5096208bc1158ab907d92b1e2d585be8f6f1edc25783b1046208bc02d80510c9d2b16112821d0592072a55fc423157d071e21281c702d52b0e11b802d04c92b06420828d10d1292620d8a488b5f00242af858f098513662d784d8957f12c4257847f06820b223fcc5130ff2092a29dc14701b203ea1b8c4ab061e0dc41cc435186a214ea55ec3a105392ade10e83a1016d170e1cc8ab705bd126e1cc849b0b8615ba190c2af07022afc55e83b504d60c841224abf86b60d7412245398a72085255ec2af05312aee16882d308460d2a55cc0d90201114622883bd08a50d4626885a885870d4416145178b7a145a161c371058500ee061836b007602aa161c30b05860e6416d8ab78ae22ad62de85648b8717142e14ab393560cc44d14ab1884a05aa3fec7fb0ffa08ca557c41d077d2ab606c81e303052aae0bc80648abb12e42ae45b98ada16e22a8c11d021513962d084e489e70714086449d894e0de424e4091895a103410a859b0b3a14f2001c0030002024427984c50aa209a2554c5a10b692a9e090803c954b046c01e4aa388420efa550ca7f01cd2a6e2bd83ba95170ccc2a74a83876208c41178a7180720162537c41f14e129ae3e4824894d315b42a44a5394a609a225fc4bf0011297653185088b3f12d4259859e89930024263c4c9098d292e13485f704911336266851290ab144c12687f9899a152a3f9c23909fd138e2d984e28fcf032c53780ea8f9315242b685108e47149c25e850b15351c4e25a84b307960f34390454f8472153a2cfc3cb079a1dba2b0c4bd0a860944124454f85fe13fe12682cb0983150c2d9855a897316842a742c9896212bc52e848308fe105c20e8423084a0b2225bc4b700110b260db80cb0592209c42a88570fc6149425c84ff096a12c41f583ed15120a1408787f30f1a05c400780d6859306dc55080cb059215742b084c10992153c296859f0e261f8c3e48239096a12c41f58a7d04e61c8c41183e314951f8e0658a688e2720c452f8a890ff1167e0658a6b105d0b260db8aa10b3e0b24417818b10d50b2606583b107421c4c0c587e70592213414e8270859308e41f1802f06620b2416c824504e6099c2a784c1151214a452f87f88e2708e425984af106229f439182cb0882110c3ba459f847206dc550821d045606640658a830e260b2c1638a7d04721c8c2cf884b06621f8a391c82306621f222cfc4b50962057429384bd0b3e111c222842b14ae0fcc3914a83896612c4418886b0fce29f442683310e362a5438e471394fa12d425884af15462a0c21e87250e260fec54586d295470ec41d08296954308741158199019620b4429886310ce062c0ae85270a5a12f4264859f0ac22a8417f883a9543214c11c886709620eb41d08445058e10ac18487168a0f13342834a9f884a2a760e28480953308e41644a89896a12c45444a3b801228ec06b470d88020fe43864a81877a032c25984b104722a0416582c905f20b642198a9902ba149c25e850b14ea1eda54dc0f301d129d60658a74953312cc2578185031611444354a8184720ef406584b3096212bc2ad8561097a13242a1852d02ba056c0c2818b02da10d443583c108a220f442e82f915012a5e17f8a78952b08e4216842b02b629dc1644a938ada1582547ca8f07752a461dd82c9151f15fc546c58f0abd2a2e08183ec951304741f64a87846a2a06128824a94bb29745404a8582660432541c4b5096612bc394872107ee1c3a540c3a9074229f41a34a7f8776142c2d9857a94fb12d42588a7b84f20faa53cc2390596057453bc5610ada14b253ac12d01d529ce065818b14af0eec52b815c94e312cc25783070899297621184b1095e12040e28a5c94df142c25e852702b929b6516852682b3056429384bd0a1603a2535c86b14d3062c0ae4a678afe0eea532c52514c716bc27f4a6194be295c1dd4a5f82e2056a52ec4b509620ea4118822b044a29641f6811d0242060c05582e900d9296e25a84b107d5296625984b105d610ca52bc57f0a57163c2954a5584ce294e004854f0b4212fa528c3c110cd293e22186f2949b11043af4a4b805e099a524c4b3096205ec21a4a47947e09a2522c269148715b42a94a4184ce28fe519854e947b09342fbca370a9917ce11b83ba8bd312cc25785e90bee10fc2f94a3b89fe16bc25b4a398af628de2d98542946b1f74424833110a528ce2608a318afa0eea365c4b309621b2c371842d0dc928be3ac83f90ea528b62d9850a945708d411b88349453032c0754a27819a0562162c2390589) (q (ReplayFast.packedGroup 6 0x13a2151c231076208bc02d428b896212bc02e822f043a0fec09986f484230ec455e420f827a0aac029420d882a07c61e083be80c702f40d383190106018c23141cd882a0efa080c80f10be062c414405d895e12d4258805d0ef102960ca8450812f046c06f406f86a20852031c5ad0aee13c202ec4b3095e0ec41d68231045e08ac037825704820a1402e80630e8e197c00e80ff0d8d018e1d883ad00de095c120827907420a5c107806f07620eb412b8243045e08c4120828500ba029413c84b5096212bc11580970202067c0e687450ca202fc09e8063041a0a340f8883c841b12d425884af109607c6216820d0df1018e25784b50e8a0a8c252886310762124205842d08b60a2c2cd86f909a6018c2ba867903a70d641cc41cd896a12bc1e3865d04a212d4257883d085a006c37f80610ce1067e41c8847051a216a052c4b5095e1cf43ae8659078e217400d842d0cda018437d409787620eb412b84af025220e4423885b051a1cf435c801d0cb101be25a84b3045e08ac03783df00e32a2407d406f80de12cc2578071014a1da2038c3c500de12d425784a5076208c4117809714b60a1411d805d0ece1d8c32d80bf055604f420785970b32166c26784d109a616ec27685a90a7a073437e81d303e201c40d3819f0cde01dc0534071895e1294041807083e312bc252831908ba01c6337805f00e201dc33d8697014e07640f8821483a712bc25281cd0dfa0b3c247821103b2118c33d831903a50b3e25784a5072a0d64231867b034e074e02f866e839b10b40d181d3072a118a04bc06f041e07341e28097014b08ec52d409785f212d425884af094a0ec41d483a1046208bc3b3824504f20a1402e865b017e0aac09e840f0b2e166c26784d309ea15d416d876505a60d141a38481010e025c33d835903b202920e6c3c5096a12cc25884af094a08ac1de83d907d60fb453e823b15061d9c32d80bf055604f420785970b32166c26784d109a616ec2d48575059e1d8c16d830b0eca11ac212847d155a1cd437e81cd085a122a167c4af094a0eb41d0822b059e0c2421d842108922ab405386fd033e10b422f42cf895e129411582cf084e1d9455683530dfa074e21681d2861712bc25283a9074208ac18782db0eca0d142138aad0dfa10b40d1846285b70d4c1b8420f80de12d425984b1095e12941d883ad07520e84118822f14b60bdc13c828504861d9c3b4843300ba095c20a84170832196c1e28309068a02fc155813d081e1d8c3b2859b06a6134c2ba8370841b03641f64129896a12bc09483c709ed04a625a84af09d61d12037c579096612bc1d88231045e0a14189806f017e017432f406f896612bc18982d9048615e4142806f07220e5c18583150ee219cc0948087095e12cc25a8777094a0ec41d68231045e01dc038805d04ae029c34c865f078a07c41064129895e0c4c259806f06161dc418a8673072e0e4425a877705b2090c2bc828504f20d5c25283b1075a0ea41d08231045e0894055867d03b2083c1a5846b091a16ec267859700ba095c32f83c502510b0e146875e841f12cc2578775095e12cc25a8777094a0ec41d68231045e01dc038805d04ae029c34c865f078a07c4046820d827a103c0588595039f171427c406f862615e413c8357094a073c106806f0b7a0e62037c57904f20c4c0e782d9050a0ea41188225072601bc055820e80df12cc25783b107420b0c3ba806f0d320dec2d3406f812a01bc03342c3896612bc1d883a106e6169a107c357096612bc25283a90742083c3ba834706960b0423582db091a2b1c2b3420f85b212cc25784a505860dd43b8869900e2019a106c357096612bc25283a9074215bc2b8857309ae133c26884f909ea15942dd84ed05be0b6c2468431058211ac38083450eea11cc199832f06561cdc05287d10cfa024c02f86990ce602c41078082839f12cc2578357094a089410681d9039e075c33e87370d9200ec043809701261dd434c83750b7a0e642b784d709f202c22dec4af096612d43bb83b107420a8c2d3c2990ebd0c4e16c824306ae12941d883ad08560c4c16f85650ace133c26885a70b7e123c1088463078a095a2bcc2d90489130e261800882b3032c0ac44f7879a1b12275c3c90d61135617b8244898b062c05342dd8af20eea0d2c4d30b35029e25784b30e5212d425883eb014e0c4c18b84c50e2904a609e840e814f04a425a84b107d612bc25987290e5612941d483a1014e10ac21687150dee018403182790cd619dc05e835903b2069426784f50b7602942468087068e1c7c1998213866a21120d2c4af09661ca40d380bd09d6020a053cacf095e12cc39484b50e4a12c439584a5076208c411782dd0cee02ec1ac81d9034a123c10985bb0b82133c26a859709ee103c05382ab0062017432742dd896a12c41f583ed159e12bc25987290e4a129416e84630b5213442cc8a830c9e12f609e82ab081d074e0e9848e85bb069c0d1866b00be1bda0d2c1d906b2118c24785a70b7a16ea094c4af09661ca409486ab034a0b0425a84b107d60fb4567872b094a0b7438a84bd0bfe118c21686f71506193c00c80610cd517fe25284b1095e1cac2598729159e0b0409486ab034a0b7438a84b507d60c5c262c23b0e0d12f625784b50e4a04ec25883eb07da2b3c25283b1046208bc2d484d10b32) (ReplayFast.packedGroup 6 0x20c442b846f152a2a022b5c0af043a08bc099810d014a07242b58ac509f1198610e822f02660e841d8829d075a0c242628599052611022cfc8410b3e21ba32fc661102d1976090810a8bff20e442f82ff10a115ae05283bd096212bc23f81c9064e2b1440285ff102d13e64028293102113de1d083b1015e0a7425884af04e217cc37386e50dbe1b2c237886c814b02bc10e822f0ad604cc1d083b1053a0f041d485b5021a070c1a482710be602942258acd09ee13e2052c0a50ad517ce2f98671107513e61d083a9069212d425986e10dc61b7c34e82130792218227bc3a107520d241d8829d096a12bc27b88051022203440d82930cbe28ba27bc3a107620a74096883b10b628d4424865d051e039435943c789ee13e435083c70d3515ae2b5883f07620ea41d0822f043a16d4437829d026604340e1834904e216fa339c1c302d5191625884af07520e843a8874f0c8a11c41a481c30e59198640282ff101904a625981290cc117fe2a7880c8ad72a242b545f385220a4c41a45b5877a12c42578a9c8ad708bc10e81330ad5167e17f88588ad70eb41d08309015e12d425983b1075208bc115810d09e6070c1a485f3030a057c1e1829d04e2167c2b5824f01f60f7a2cfc3a107620a74434883b1092117c14786448ad70e841d48349076202bc14e8271077a12c425984350ad6201441a883d025a0a44365456b87420ea41a483ad061202bc14985b50ad604b42ff445f90760bfc4294129896604a42cf845e8be70e841d484f3021a070c1a483ad061202bc1a885f3025a20142b5881a8be70e841d484f3021a070c1a480af07620a74434883b04e217cc338c28f109119be066815c8cdb16cc2a1866b846a0922330c1290e820f24357465b8932204441688531092032c0c5865a8427197c10987d68cbf0ccc19787d08cbb12d4259871b0e320f24352465b814e12cc258832f0e3a1c6c238843d14f102be1de84b1095e02bc24081c905921e722d4c58d0a89122e02e84a907f2122c2d4880d06661f12052c4b3095e0292328c23510aa28a21acc4b5095e0d62322c4b1095e1d3c3a8846f0e9117fe11a8a6b145116362d0858c8ad712bc2b588108be7214c54587dc8b7f12d42578867109a215c146832f0bfd16d653e857d8afa2b04427457d90de21643f4884f0662153a057c0af07620e84117821d0f7e1e743d285bf078204cc3da829d0f6604340e187970c8a0c9c2f981b70f6a0f841e087b3046a032c25a84b3095e11440c283bb0af615f42d985a10a86142c2da80eb01d211dc1c983f90492193e1e6875a8c8b12d425782710f520a3419a85ff945e1b7a2f9c2f9021a06dc1f08235019612d42598327077615ec2be85b30b42150c28585b5049a092c23b839307ee1bbc1e680e68b7f02bc2df87be8b83018403f45bf8f761e9411a879d019612bc1d883a1045e087409987b5053a04341f08499036e16fc13887a9051a1d640e183350f2d16fe19385bd88ee28cc2da45bb819a295a2d6c3e1077516a625a84b30e861dcc1e686c089ef12d425984f68b4f06e43ec44c78012131c2884599843a08ac0cc84b110d22044433882d10a6032c0c582ff014e1c5c238858b88de29e22b5c80d0f8a126417f83330ed9131610e822b033220ec420883f100a131440f453f87760024263858089a721a44088867105a1f740c581b90fcd02be25984af07620e841178225043a1efc3ce87a50f42032c11a84ed02661ed414e810d07c206dc0e580af0f6214fc26982f909d313a422844d3846a032c269453f864e0cbc13887a889fb12d42c540af810e04343da843b0ef60ef425a84b3095e0b042cc844b09e20b5c3d48099051a0dcc2208377015e13f429f856b06020c3c3af86e307f21d6a220c4b5095e110436e4599896612bc2cbc30708a1162e3f3870d014d13b627687be8ae311c4393456f824a1f9a2b2c70b087e1d32094c4b502510406414883910be040454b8850891712d425880e507f21b0c23786c082531aec2cf873e80bb12cc257805d0252122c1e5874689f30f241e586da89ef1bbc34f83cd0db113d623784fe89e30ef419f82d689db087411581990f6a1e743dd87a1098b126426244eb896612bc02e877107921afa274c18514ad11262a1844889af08d412680090a8616cc25d44d3951e0b2a254c4b5096612a4389870307921c12268c80f0202133e3f38828895312d425986a70d520f1c351448f94fe03a2246c6b50d6e0f1c356448b896612bc09486c688fb12642034351896612bc1a844418ea20fe43a5435186a2110421f843d0d9d110625784b306a2029c22086ec88e716cc2c54463845608740cc8101014d117e1e386bc88bb062c413445b8b060eea224c2f9049910c61d883ad04ad103e23a847305150fae1cb875908e21d5a1cbc4b1095e1cbc399846f0e610e561fb8645008e1a121c9c40107f601721c8c7dd066a21a21bdc57d0be50dd60658aa086e712d425786950d220fe43414371877628e412443598dae1cf41fc873886af052402c43538706128a1a8c6d1149e1baa195c2bf02a2016a18ac2b506ba0ed213ac31d070e0abc1da41d3854e09d205dc0bb0952074a189c41d09010c2e3fc80e885b7109c1df42a384f600fa145c211095e12c41518661045e08743b0828b026612c425787610dea01243da42cf8aee))) (q (q (ReplayFast.packedGroup 6 0x18a434586850d121a0433a82ab027a0de41ca8317017610340d2857481b31a1c023864680c701a410e822f02660e841d8829d00ba03b425a84af0bda1b9c37085eb00c602441e08a51102e0fcc5504091845e2b2c02e406380d216d410e822f026610ec03183c5078501a611880af043a08bc099810d03862adc08483a107620a7402e84b5096612c4257822b044a01a42f984f90092012c1c9826d0256049c3be883b150600ec14486370c4218cc31c863503b2024452880fd14920364431842d0c55024621d843f078618b41e2815f0122068c3154069815e08bc02e822b00d201f41e080fe80fb205c096886680d308c4057821d045e04cc08681c3156e04242da83a107620a7405284b3095e0ea4112807d069609b4541803b06e2057c1b98391087a01a427a43918d2a011432c43738d26011432b407d814a0ef416b807d06e308741178133021201741de822b0a76059a166c4b3095e0b3452680a6859b10f4221870e80c70e841d8829d09661b8c252813b06e615ac16686dd02be01dc36580630cd10b3625884af0dce1b9436a856b08e2206c328884080bb08bc10e813300b90a2e2d384d081d7115c22240e5896a123407283cd07921ce2072c4b509661d6c1e5873a80bb039405783b107420174075881707820a7427c858b101d03ae02e80e5021a029405784b5096612c425783b107422afc0758ac5053a062451585f30dce162c37286e105160f041ef8a51107e21bc426824f07e611bc0168a4a851702bc2f98a2b014a2afc25984af078620e442d8861108e0fcc237802d04d215342d985430a16093453a818d85f2061422840eb814a2afc05780cb01ca12d425980eb07820f7c528883f10de093c11a829307c20dc202ec0e5015e0ec41d6818d102e0f0412b805c831b03940868109014a02bc1d883a1025a29440758ac507860a7442d818d089610c427885f30ac906361e18ac5086212a2075c0eb032a0f0a075c0a5096612bc2cb83c281cb039421d80af095e0ec41d0822b043a03ac14e881109f21b9c09d8499033216d440d40eb81ca10ec08680a5015e0ec41d0822b043a03ac0cc8ac5053a04ec2f98189867e09c2075c0a5157e0394084810d077a12d425984b107620ea41d082250386193c1e283df053a093c075815f086a13dc1a5826d00760624034c077059a01a20c4c0a5077a08ec16940eb87420ec4057829d014a2afc1de84b3096212bc1a880eb027617cc149827110820b3424c843305161bcc374842b107904ee1b986cc81d70d4417c85e907420ec4057829d014a2afc06583bd096612c4257877d107621a412585430a9216cc2b6854d0a220e4407580e704e206340c482cd0866218c1b98289027610fc145842b0dd104ee25a84b309621bbc378813b09110dce25984af0dce10fc37140e5821a02bc25a84b30c9e0f7c12780e506e6201440884f9100208d412480cd0a8616cc2a6857b08b207242d6881a88b302bc1de84b1095e089410e81cb0f8a11fc326802b064e20241f1826886e710ec10e822b033212cc25a83df049e06dc05280af157e04b456284c5105a08d40c5837305f218fc1254373814e02941d083b1015e0a7425984f10be61c2c21e870e81cb0e841d880af053a04342578231045e16d40e18ab701ca204427c881b06e61264022805b0cb1039611880af021a070c55b80a50b6a12cc25a864f07be093c1d083b1053a0f1408483bd09620894096877d107621a411a865305f2092c2a185b30a9a0e441368271150600ec166843310c603940af807700d10396093812b025a12d425984b10c0a1164072804900960a2431b86330913122404840e5896212bc072871108561c22072c0e5087e1ae21c8c7dd005620ec11a88690be621241c883e504d1194e05285b507420ec414e83bd07520b5c169834b047609b2327c43b0785193605283bd096212bc322c33d08fd18fe2a185b30a4e1f8a318c235049a11142a385a38b1e168a2dbc58f0b6d181630280e50d1a011432646058cfe011431f458b896a12cc34e86e307921b822b5c4b3095e1b9c21e86e28acb03cc24644f58d1e011432944cf8aca1d42220c45f10cd0f1e024804b0c61057625984b1095e1d44302874d0e9e1104433882d10a621a421f858a82530e841d48349075a0c2425a84b3095e0494094859f04261d543a98759087a0fe443341298882191443440a5895e12cc2b5812905f211440c2821d045e04cc08681b7014a0f042188acd02ba0d64267880e82bb15ac1e080a5159a10c425784b302520be42288185015e08741178133021a06dc02e80cb025a20b442d872302b904a6057821d045e04cc08680a5077a12c4257812908fe07241938ac5100a203427c87f2825302bc10e822f0ad604cc08683a107620a7405283c1096212bc11281cb08622b3409483591072216c4308851046a0a4c37384f50dc90d6625983c6825302bc10e822f0266043408483c100ba04b4254885b089604a202ec21d045e04cc1d083b1053a12d42598811101e13e41ac805d091a0fe432744a987420ec4057829d078204b442d84a901ca12342f98049009609b41388a830132189a246c4b5096612322b5c0af043a08bc09983a107620a74052822b03320eb418484b3096212bc08681b70ad6131433085990cbe167c14980cb025a0d4437386e30dca) (ReplayFast.packedGroup 6 0x2e4058424d819a297a0adc0cd02b503a606580e881cf032c0734249846a0932059c0b9016508c62578352845f031c1ab420f817e083a02bc0c700ad0156063805480b7031c02d4059818e0162055c0c3015508ae25a8412844b12cc234421d895e128a109c4b308cd02de06080b6842312bc25041d9895e127a0d1c4b10929067e063832a831b14dc10a40bb846a0bfc05d4189853e0e7c14d4161883e0efa0aec423077d04ee1f0847c82530494086405d846a0172093c419077d01c62e2851a80bb032c185403b845e017401d84b5096608ac03883d882030aac1cc85750b3a166c25e40a784f209b2034c1b700c7043c085405d80ba2014034812700c502960e1810c80d3018c02e803b096612c42578069014e1074052847f089e11340db8327030a0be4400880d019a29e205dc32f09fd029e1d083b1053a018c034823500ba08bc10e88111036200440681330f3a0f84149810d036e029c17c84ff064e0cbc1388808814f033425984af09d1018e25884af0176018c05384230c89029e053805d10350396149854e80c7029c02e881b017608441388327075a0e841848063046a017401d84b5096612bc408880f102e200432f880d019a0b2c2af858f0afe0efc20b881308ae0eec3b783f30ee1018e053805d00c6206a05dc0a700ba0ec41d08297046a12c425783ad0456087440888171012206c1f1828d00c6066440080cd01760c24211847f064e0d041dd87c50b0200bc52240bb859a12cc25784ce814f29f405380bb00ba0ec41d0829701c903f623b85b90aa5039625984af101e205c4048499051a1d7c22b82a9102502ee05383ad07420c2402e822f0456203c40b865f09322b2427540a780ba204204cc1c9021902461f084990b79017653e80990122017442082c90392029202ec05d0201029625884af0625017604c80910076029c537805d019612cc25781b7158a0724427886910662b041f180ba8133026405285f30f49029607288388133029c048803b14de04a405283a9074211ac1a283b1052e03f41cb840f0131029601d8a6f00ba029407ec5f3051a1ea2052c1b707c2032c25984af077615ec2d98543014a093409682f909d21e82072c3b107420a5c1d6822f04562a2407e825701c904a604880a7007629bc4298849065e0ea41d0846b068a0ec414b812902760262094c03b14de214c424832f105a0ea41d0846b068a0ec414b80cb036e04a409dc5f30f6904a601d84b309621d5c3aa83bf152a105443140a7812201a601d84b3095e01a204cc4b1095e0faa048c09901220ec41d080a7053a0622053c21d0456026401d83bf084e066420c8abf09660ec41d08297014e213c419886f10c221b4560818b08ae1c3a053c3b107420a5c04c8abf00760efc21384c5043a08ac0cc8419096612c40ae885b10ce218c09d812908ae15c4053415d846a032c1f0815d10be213414683bb0ac215ea0aec21d0456066425984af0932118c053818b105e208c22b82c282532afc21384c5046a20b4433884907ca29ca048c129158a0b24262821d0456066404c803b096a12cc1df8419021a049404884d302ba0f84419886f10da062c22b80a707e61c820aec23501e60dd209dc82d0316219a094c09900760b6a080c22f043a2a1204cc21d045e2a14117821d025204cc56281c9075a0e8418484c50b3206dc0658099042209c4193810102760a4c276413b898a0eb41d083090b320844115822f09da04b407f858a81330eb41d08309098a166410e822b03320ec414b8099106621bc0c584fc81330ea41d083450b32087411581990b7e196c1a880a7072602640ae412980760efc25984af07520e8403181c308360d24094883b107e20e442087cd106e20f424c845706661dd2094c4b509620fb41d083a900c6070c1a4803b077e058420d805d020604ec2d98543025209c41438249049a2b3412784410bfe167c245835882530e841d48349075a0c2425983b1052e15f410985bf06a204a40cf839308be218c22b876a8277018c2ad8a7d07420ea41a483ad061201741d882970afa084c2df835102520e4c429845f059504ae028804c824f00ec53740d9946e149a05dca57077606142bd84530b661122057c421032a05aa052c4b3095e150c285824d031a28a204cc2ff08b90246430828b105101f62b684e680d310840ca844e80c712c42578a9e80bb08d411c8836807700ec05280af07620e84117821d053a04cc086805d0be613e40c48ac480bb08741178133021a0e841d8829d007602941de80910782018c0c481c91456131402e8069013201e416b405d878202bc10e822f026600ec02e80ed096212bc418807d14a2205c426886f019a1b9c37280e707c200b4237851304d214d42aa4069815e087401d822b07820664117813300ba03b425a84b3095e08c41d8813b059a09342a4856d0a22016c1c88373087e17ec38680e91021018e10e803b045602441e08199045e04cc08683a107620a7456288051022205c11a8459059a28f201dc3a1076202bc14e821d045e04cc11882250b6a042408681c3156e01a403185f304da2a0c01d80bb01220f045288293107d02ee057821d045e04cc27c80cb00ba03b407385130a6a160c25a84b1095e10ec1e183c507aa02ec023864b0b9e19241ca886908da0eea05dc4b301b212d425884af094a)) (q (ReplayFast.packedGroup 6 0x19aa04ac09506c30d8405542f380560022176c2ed05e60ed22cec27904dd166e0658008875300bc1d442ad84de0ab41384599882e1244242459785d209122c7c2370522294a2c5c55504d114ee0e1817902c6029408580e1027e080408c853a8b13070c085458582d206a40b544cf81aa01a40ad448985c2090a171c2e306060b421d0c0a7070209ba162c239152109f616283ab074609f41608347068a030c06081c901350b1613e80c70182030c0628327014e09ac1d0852105b200fc16280250b0e14d43cf806502da026c0db8488858b0b6414382c50182031417c82ff00fe1e440c281950f061e1454c855b0ac628b4260c32b0b090b1612484c105890e86053826b099e0e822c3c587004a00ac3c045878efe009c3ca4585945219bc29ec12509d50f76184807e87431e1c01287a2867f093c07683dc84fb0e8413e8027004a0cfa13ec27d07421dfc015853c8b071f24335433f8f5a0cfc3ca427d84fa0e8229ec229044608b410d845d067e1e021d0c0c70182030c29e87a7004a00ac3c487cf154a1fbc04d8535036e208406380c3018a00f408783a102da01921d0c0010742056a29ec02d0052001c3bf44cf818e14f2003c0c3018e2a9a002c005000e0f94267427d818e09f429e4581808a1e622bfc17901c115f6199828888d30a3c26b41fd87c611a207fc1ab028203fa03dc42700f605ac0fe80b7060a15f203dc427040601ec05b857d870a0b5a2bdc333153115d609f82328ad31364010405b857a016a1c7c0a90135082e105838f016d15962b485df0aca17222b4c5690b9a012c2e84569808a15942f540978236025a2afc11d07dd13d608e80de88eb0f0455740978212042c27a809688e311c423a861087ef15d41fb85f1080218221fbc3f907ee17aa15dc55f023a0aec2af85090ad215c406f4579870611ec0ec4577841207fc08645758c1618541fd85f48ae7182c2f180470ba915261bf85488adb06ac06e456b823a0fc22b2c049008e177204bc11b012e15942b580e2885b0cbc21645678216042406f80e30ace076c2b6456b83b615aa2b8c10b021215b60fd856b828208ca2b4c55f0acf038c0d780de8acb046c04b81af01c50aee2af818182320602115c2bb0455158608c810a87170e2c108455f819203340658974843b0e2c10e451388ae144c1e8455985fe0ea22a9c11f0215016624a80588a930c7418a4543852209a229ec121008107760a381dd046514ee0d582328a6f045408445358182030c0e1809a8a13142429880cd01961ffa298c0c3018a2aaa297c1c50691142606480cb0fd5110607780e708821422290c0c3018a019a28dc42705a5146615881450455144e5348586870f0e1c1da450b884a05a227fc3e5066a09a227ec237148d13ee212816689f30c1c20f82d2896703cc1e884b301d10c961928224867b0cf413744f7850a090227ac10903f6042a22fc043007e052402d403b8076117a19bc03b066d0c5601d831484eb00ec13a432180760c821dac03b076908ce01d8232848f0bfc12344f18456051408b810889db141c05e44eb836e0432274c0250991139e07680e089370df40fb849a89c30724085448f8196123a26fc0f301cd1376127866a89b71534269c4e3009913460178268899f28fc13044cb94ce14ac51344c5824a042225ec1c3014111f6147847d158512ee07880e6891312240ad44b594ba039a259c4cd0b1112c611b8a40895f06140b681668953072432e43c9879209221f5c3eb04e11296534866a894716dc23b44a1825a039a24fc02b099112560908108891b0cbc144448b819628c2244ca77153111fe2808a2d01d10996132847d8cda1532237c27d04d911b605581e500d50f6e12783da88d30a34132446785fe092206cc0d9144d118e0c580e888c30d0421e445f83c604fc119445d8f1a1e2c11944598fae1f5411944538316289a227c409079d113617f80d688970ba41694231890a1204102823087230a3c1c8866a88930be406b4445864e0be421e433985d2090a19bc33706720ed2220ca63075910fe17382d2887b108c16b443594d209221bdc26509720dea218c24f047910b6134842b8aba2a621d4c33107510eb607783ac88270a34124440f801a1322206c5f704d1102e21283be87e709cc2bc431f863e084a1f5c32705110f7e0b88a2687ab093c16c8242879b03bc1ba439387260a7a1e5c241048a093c16c80d70793130414543bb8776090a1e2c52d144d0f0e192806a830306040714283850609121ddc24f01ad0ec607a83ad801a034a1d4c2690aba0de21d0ca6501a90e6620b83be872f06dc1ac43958152010a1c9ca9305150e46132824f04e609021bcc33105110dce521826886e30a3c1244359888e0a2424b8327090d074e1aa81d2849712ac23040d38192034a123c235048d035e11a824a81a3032406840d58192035a05ec0c901a9014e05f8052810702f40414265846e0992133c23704cd098e11b826284c308dc1304269846e09a21abc4ad08150d4e2bb855886a315dc27d40098a6a0022195c5350a5d0c5e29a84de862715b426e430b8b3a148216dc59d0a310b362d58568859716ac2b342c98b5614c2163c5a109c10b0e2d98584855316cc26d429f8b020eea14dc5730731085629e82148013132c004429789760022145c239058d0a2611c82ca8163) (ReplayFast.packedGroup 6 0xaec28480cd0196070c0dd81bf046602dc0cd8191071a17f4303818f009214cc185812e806b0aec0fa81ed03e6184c30085e10386082a019c0350bde032c0198130808f00c42a44035806200f401a85ee807b13cc15d40338bde00c415d84f3006600d601a85490c1d00d61fc83fb0c26181c2bb838a806701c42ca803100b20a8415f83570c1d00c615d80cb026a088401e80310ba6052401a80330bc219841c682710c0e2734469828f138900ce15d81050bde032c0f98131092a00ca01ac0310ba60544307803d0bde086415d83f907f6184c30384f3071500ce2f380c90a3a145c01985db03aa044a019c5e7019202ac1b6861103ae044a018c03d0bde088409a82bb0196011c2f28147029e179c082860f00a6178402281f3025e148c167820f006200cc01a85db0c060dac0554047807a17bc09a82bb0192032c03b88bb022a179c08280530bc21e6c0234077807a17bc15d80450bc202940294047808e00640e885d880a700f42f78219057601ec10580b70c260dbc1c68389012e181c30680530bb5011e05f80cb008a07cc09780190a4601c42ec8351031a02cc0ce83770bfa01dc306403d84320aec09f803d008e184c2fb821080bf25fc4c0849912f9011e10c803d027e050c0a085e5028a183c2568047016e17841be81f70ba602fc2f38135019200642ec81d100be17e40d0818d042a073c16d80b300a2044202fc5e7026a174c00c85d903a2017c1be81f7017e0aec06480330222145428b81cf0a7202c40ce808b0bfa057c30041d183a207542fc805f80be176a023c589057500f615d803d097a0e34145403d8286174c0a0813f05760a9401e80970bc2010414a80c9019622ec023860704f60622152c39b0bce088415d80c9019602ac2ed803311120a560bc80da812f0e6c110809701550a2e138828b0c0d014e15281350192032c02481f5080204c4291830b059e0d4c2e38053052a127401982ff0bce0454461428b8576142429d80c9019625e445d829112f9025e1c686070062142406480cb012e0a2c45d829312f9198610c8143029202dc082c1c30209152615f805883b306fc0e281d888bf00fc159845e855b09bc16a82d706c60c6c15644378a92090a1e1c3c3086d1526122854905a9197e09f865a825704b4095462d846e18b2260c02d098118ae11b862a8b9f08d4264459f846e173a080c0bf0201129e11a859e8173129c05c464784b2191a32dc0a1040e04ca0acc0e302b2037a32cc16d010201aa32bc28d0cd5156e0c5855a8c7f18fc1ed465389220fc21d4c3e30751055e17f815687b728dc516866b07b6039a163c2ff03160b1c1f5455b858e152a273c9c507c62702145c9771006025c44c41578bda0a2c2ad8563145a0cac229816d02ae139a2f6c2ff0bda1f8a328c2ff0515193e48583e311f9193621081f08977133425d43a985fe0a341d4464b851a02ea324c9a307c2267a323c30107ca25b2322c0cb0192243a0dec3e307ca27ba08fc11f037a042a268c33109a115be087856f02150f6e07683da82b305b407681588b5f16bc3f142cd87c20b3231fc409080510e624884388c73062c53a447988f20fc22f4c02f005623ca2c7c331085617a2180c3e307c225620e5c21b0446072c180447f805a163a125c33113a5034e23f80d280df01bc12544bb81e212ea166ca670b460b3231bc02d005221d22d9c0cb0b65139e27380e88c6b043c08244c7819203c42634633825a013a316c3e308b5131e26384a08c570f8c14f4497868609ba202c497080918a601388788c431444074456f821206dc2b745e9805e17a22c5c02f051e17fc2c544c1851e10341b841fd8aaa07f2163c4cd098100de16380368b6716cc22d4615868609c2304c0ef0c0b11fc05e449f846a127a2dfc0f10a0a144425dc0d30b7e12ea26eca3709b917fe11a82f287d7152c2b183ea8bf7062c02e44cf8a0e0cac26745f7838a042a2cdc331005e166a2f9c0a900cd07960c181e500cd035606180c70079018e53181b700c603522f8c175046517b653b828a870f080401d42ad84e20ab41c340fd851a03f22f5c0c5018601922f4c33104cd177e0a181328ba3032422d85070ba1177607780228ba303bc1d685bf06e9173e01780088b9b05c422945c980d6020401143eb84920a1c1f5458d838a16322e2c0ef075a039c2dfc10f098914965318525049916f6198802f14a916ee0e181688b73049424a45b782e202f212ec3a108b5096e12d825d0b3516d619783e5058916ce26685bb0b5f14f4514457b8ac615ea2cdc5af15310e4601683908b1f0f8c2c744cb819a132a1c9c23907250406256810088d300b4234449b8192298205cc0b9093515660178558881f0324207443f883210fa1d0c2350b350aae13c83a0827b0aac09e45ad85ee090a27fc42705ad122612a848888f704742b34325805e13fa0ffc1ff08f506d60da83248af307fc2bc45ab884e05aa2c6c42702d103fe08e80dd021203fc0b3434f852604b4328434d869e0e6c1a6450d8b1a14322d3c421032a059a2d0c35f034507860f08479034512164748907051a23d223dc47b07060842241ca6d01d1041e08e8106843b1214241841d04390c0610d822d150904f609e8356859b12642234005800a12c214dc29b059a0c0207ec3e3005e06e419a84ff093203f22cfc59b0a96)))) (q (q (q (ReplayFast.packedGroup 6 0x27604e81cf81860314174806683970ba427c418384f209020aac00d01de014e02980bc813b02740aa822d043604cc1148223021217ac08e818283330f8c1468264813b066406080c30136072406080c3033202741d183ab068a0194053419982aa06640e781cb07820e620e7c3b3075e095c2d6419982aa0ebc1d180c1018a0f74114821b033106ee54c81ad8012158a0d0c4570965067606080c30139066e33580090a95014e04b850480330064029418f803213a2025c0190095063600c82cc82f7006412e4177803216d20b9c0190c59054600c862a829b00642c5414b80320bca0a4c0191475051600c849e828700642ff41378032173a09ac0190b7904c600c859a825f00642cf411b8032096a08cc0190a7d045600c84688227006423f411180320b12083c01909f9041600c83928207006425840918032024207fc01906f503de00c829681bb006425b40db803212fa066c0190985032e00c845a8193006453340bf80320b7205bc019053d02c600c8a9a812f006426440098032002203bc01909ad01961d183b30539017e04282f100cd016617782f50769001600c83e500090156210816680a713a4310404b84721322024c1a90bee0e1c279403d89221664240838306b60d1a01ac2ff0bf500c600680ef096a02f200cc0350062006419382bb038a10942438509009200f40b28205021615d4086403d806200f4024803100320c9c15d81c5084a121c2848209012d012601882bb038a10942c240478072248448b832f122900e655983350666266a01ac2bb0376154a018c0350062006419382bb0a120324065864513020cd41998979007225ea01ac019064e0aec28484bd008e012401a8203009600ec2c4404b814a0aea024c2bb02ea011e15d81c300320c9c04f84bd0a12058c10180a5021604fc0f3805280630aec284853b00620aec0b9811d0ada04740188049057605cc00c8327019600cc06e804701f209c4084851907d90126018821f009201540d14049857600c420d8173023a03fc07c804a80630aec2848031009215440dd81bf0466045402a81a3083605ec02580f701fd015600c83270576032c1b4836504de011402340498576142429d40358576006419384bd038614240b180a50216081c01d4031857614240248115023208cc0df8031040205e401a403180620aea024c2bb00920aec28483ed0212051411981bf0215011e02389d712520cd44e44047808e0ccc1978926808f092c4984045884e0b5201cc4270559006615d801900aa070c0e28039008a011c02c856b008a0aec02a81bf0376142402f8233022a071400c85a10ae2012a02fc04500720aec02a81c5038600640b9805f06be0d2408e856d0065017e15d8045003201540e181c50072011c2b5805986ba09ac1a54047808a00e415d8055038a06fc0dd81c30032142402c805f046605cc01981ab008e0aec02a81bf0376142402f82330032070c0e2803900b201140b98033035a042408d836100c9017e03b82bb00aa011408a8019038a06ec02f40778a6e011202fc141028a012c2d083ec809705ec06e404580720aec02a81c5037e070c00c80c9019622ec05b804500b207fc025807100bd012e2f1860b0ae6012c2ef85f4808b011401c829c808b006402a82bb0386071401c81bf016e0e9c1a4804500e313e418381950b82169a022c0cb019225fc00c80550af20a1c15d81bf038600e405b88bb038a26040db83b912fa017c2f184770b6211cc09d80450baa0acc14e405980ee0d3201cc059057600e405f803300aa00641c08383070a01c40df81bb0a12040c058814b00a502fe02a801907020e0c1c2803900e20aec0df81bb00b2040c15d85090162052c2f8405980aa00641c08383070a0dfc01c8071073a0aec0e281bf00b20422058c0c901960fdc4be4071857605e415d81bf037614240658033023a036c0d58233028205340a7856507ee234a01cc039023a00e4284856680730aec02a81c5038600641a682bb00aa00641c0826d06fe0e141c1839d073e07140df80c9019622ec02c8565021200e411740598192032c45d82bb0266089c02c860b00be10842d3819508a211540be83c10449016606480cb12fa0a4c4bb4055821a01c406480cb016211ac45d82bb00b204cc100820902d6108402f865d1112015402885d480b3016408640b38a9a11cc09d40b1821a01c406480cb057614244c08ab10a1608040d48097807617da038c2bb012e058c100810b022a01c204bc1790575017e06480cb00bd01de1a4835d04d901c615d85090ac208cc0b9819102c5016609f810a808f040c06d4033884e059a018c1bf0219006615d803300b200640bb8046803300cc15d817900b200d40188509057606fc11980330032040c0b980e280b300c400c82010a120aec019804900a70644119404983761582023c1bb02c500d60b182ba806700cc00c8031026500ce00c82bb0192032c10b81bf040e08041048601097a178432286130116176c558805908e2260200cc5ef003204e409b860f008e174a00cc5ef006a00c415d8509019600cc2e980490bc20114097851f0592014c0dd81bf046601c42fe81ab035a179400c85d880e3066c06680cb031d01661b6865d0155014e2f780350066174c02485e1008a03240658107117501262f780350066174c08680350062) (ReplayFast.packedGroup 6 0x1ec019422387c6088a0e9c0cf03a5075e11a81d6834f00bc0d340b3805a02ca0c1c3e5030508661f2842c80e70bdc039411b846e046a0bdc23502f504d611b8134826308dc098407b8a3601ec2e0414f829e09020fdc0c30879078e07788d2838308240fd8480821b08641128417092210cc0d981e3022e022c0e08481021a082401d422589220fb420b8433044a0f4c1df42258ca612441f682b709e1075e14983e103ae0922111c28d081a104a024c01300921632110c2ab048a09041578058843f09442528214829f13d40a7855e835706ac09d4203854e0d5410141d381de074a10ec0290205086e140827f0119086620b8438842f08e405f4215846a02da108c427000d07e6211800681f70f9407d41e587ca0a3c07d40d985fe18c412483c9085e03620cfc19f07dd06fe0c5834e835716a412440ff851e00b407f8244835329a45218390833b00b41f1854282d710940b340c583f2038c07081ab0189059e0e28169033a05aa039c41b00d601cc0b3419d8352067408641a787ca0cd40814181832606fc0b141478302038407181470115069603581a903ca01aa09ec18b034101e603c80a081070a342528150804303d412880bd0a0228dc15482c301ae19ac0118021079e0f4418781a701060fd409e81a509dd083e2368066841702a422f41c7884a071c02485ba840b0b94122414f829e0f5c11542038622170a100c255048507ce016810683b7076c0fd808a83070cbc081408f814e1674047818283db0b8404641e78c2a0d0c0e4821c83bb08d40eb844c83b3128c06441d593b605c44dd41d393b203d44be40ff84e603fa0e7c0ef001a07520ddc1d305be0b2c2ab400785d2001a0bac6730b76070c0528175033b042c100803a81670f8414880b304d1042620c82e7000d03ee1978106800f001c16940d58f920922003c007086d016600380588093001c02440d1800e0bb2063c00708f5031600381dc8077001c01d40c3800e0cda060c007062902760038274811f001c190408d800e0ed2045c007046502261f18331020501c61f1810680cb0a3c131405d865e099a00fca990cd60b64218401d801e052200dc2790679005e02585be802b10940e2816a802707142d54007800e019429a801b0f86004c0e7801c8027019429a800700361f0c06380c3013a1fac0e7880b047214842f582d902da04c405e88070a0a0a8c2c3804a800f001c0328229018e08b406280150026005c038861a8037017400380650a6a0e8c06383b3045a086c06287cb0f2a1f6c14e8133052604b4334801b0c85007600380650a6a0e8c06380c101860eac062801d003e185c30c808d0116187c297861c80bb001c03285350746031c06080c30756031402e801d003e185c30c808d0116187c30e81c5039e0d2202ec065045208b402e80718a6203ea02ec05d00ca14d41d18229018e03040618223075608b410d80890c46189c045808d0c7618f40e2834900e20764320809d0fee1ff424c87f48113001c03280c10186031400d86630cca022429887ed0b02075202ec0070452030c11680c5019e03bc07d805d04fa034400d8663011e199a068c27d018e030c311808f0c79017600380ef045a08a406780fb018e034400d85cb00b9034606285d700bb025c03283af0746030406285050a2203a40738185024a042408780d102da169c01983dc800f001c1168065045214c407d805d0a6a031c0ce85870f0e200c06a87ed00a203bc2e5802109b203720cec05d0f45057e0158333035903563c3800f0fd90276298806480bb0304062805d030a02741d783a3039e0f7202ec0d500ba073c405405d81aa067402e82f9045a086c0af854b0cd60a1c147813301aa019429a83a3075613cc0e7834904e2210a0afc0c50182019403f84cd02bd017606a806500ba03bc0e781e6833b073c3d6415f945204940af810c81ab02740328535075e0e8c06380c101860314160830907ba061406a87c30f2a080c3f282ff089a01742a580ef099a1f045148aa5078e161c25340d5813a035417f81f3102a00ac0ce84a7052621920cec0c70186002c0068791154a1fda06ac0c5018201941d783a3013a0b041ee818501ae151c2a58a8d0b4613340dd8425038a13cc1ac81251452205204ec0c100ca01c404e854b0a6a08a406380c3044608b410d80d508b21eb40a1800b001a117455287f081ab03040328071018a065403f82f9084205ac0e2809d0a8e2a340ce854114c628dc2a585a702da08d429a81bb040603542c380f681ab080c0328535018e030c55280d50f82043c0f6420380ca14d406380c3001600343c08aa50f8106ee06380c30afa1ef40a1800b001a1e4c55287fa833b019429a87c3101615f440c409d80ca03040ca80c5089201fa032c09d033a0194138409d813a073c412881d046a067406380c3018a0c9c13e82a30f0a019c00582d90375075611a81f501cd067604e819d000e1e120cec09d0f3e0674193809d104200a406080c5103a0a3c41583e303aa09a403f854d030a28b453a87fe83ff0a440fbc3e309a1067604e819d0f8e20841d183b3103a1e7c14c828f00a2031c06080c30c4a18bc046865482bf057c2f541f5945a03da0f9c7b905fe1e8a0f6c0ef01a106b611c81ac83cf14c43f841d7946e02c20eac2f9013a130440e41ad835a0a220e8c0970789)) (q (ReplayFast.packedGroup 6 0x38e494892f124a02441f1892c81b3030405e890f001a004c0ae893107ca249410a8119035208ca05ec01301b202f44b9891f07ca030405b800d04ba22da06bc2d9022102f606c80e301d202f406b82c108520efa06bc013024e0f942d6824f01ae07740c58932824f25344a080ef006a093c2d640bd81d2038c06c8013018203bc006812707ca09ac06b8507017a05b4060818507ca0324546832f02c606dc0ec84430919049e32380c1129a02c451b826f117103a606c80e30182004c093817f025225844af893707ca03a2094c013018203bc006833905d2093c094826b062e141c0118659017906060408313004505fe009810912c224dc1f280de824f004c09383e5042205e64a280c1016e290c0588a37072222ca093c21112c1038e06c80e3024e004a0aac64b1235049e490891b0c96244a071c013122e049c1df80e110fa00a41748339048a093c13989130332246a070c28504ea048432e81e107e1036606c801301c20e641df840b12de24fc0b880e301f303040aa40e38052221414280e281c3036400980f901c1056e06080cb0a0e03bc00680d7095e02f207cc399081603bc07c822b1292056c17f805481f303e409e415b818224f444180ef001a00a40fa846281c307e41cc840b01c2257a06cc91f0026057448b840b1222062c489840b12220e6448e80d9051a246a0abc6470279051e060826b099a141c2e2413d81821742094c941008a25c208ec0c10935041604085dc81f30f8c49d40eb8582105c086803d05b206dc2f640e982e2062c26540e3824211e432e40e1808a24da06fc0ef0316031206bc0ef0189035617b810c81230bfc0824055850a0f2a009c0c7002500862108054802724540108935124e03bc00989510122255412d8227036e1404516812901cd02462d682f7048a0ad412b83a506460a141074013801a249c0778013041a25540b880bd0062140c092852b09d6056a010c9150182004c2d3816d0842003449380ef017a298c0488951017e00844a1409183e2004e4ab89270122004c49a818b0239004e00980d512aa035c4a8892701e6250c17f82510a262a1a06bc57f01f205e40c0814681ab01cc49a89270026035c07684630a2229a406a40d7924e004c070816d08a6149c51b80d59286055c069c3d50899024648a800d124e03bc4ab8091126a118c288850f062614ac229816d02e2255417b85ad049e1722048c915124e03bc009895712860bfc048818501d2031406a850f0b46111c1fe89528123255c48a8943012205b400982ff09f6256445881d712a50246060801305fe003449380ef017a00c42808a63146e02fc0488248818b03042474033831615bc06940138026072c4a74013924e03044a7803312ae004c062843f12aa04f44a88489000e165c0fc83bd01ae03b42318a2d12a60c0405840d781c2037c0bf821307ce0f62048c3ff12a500ce4a78033083e004c16982e9129d00ce4ab8915124e00cc04880c581ae24d2048c013129e10fc06289548067004c4a78185031600cc49a401385f2253c00989510122038c4aa82551286253c07585a514d20ba41dd40e38212253a02ac17900a9024604889268027249c4a780d7126a038c009818d877a001a071c94f0093107c0f840138026255404880c5122a038c4a1801301220be40b681b3009208ba062c1710189035e108894e8123253c0488211126902460c5830712ad012651b8a2d01ae0cfc074404582e208a2009c2890782255c17c894f05d603044a98013126a062c0c6810d12b1004e0608953129e004c0c2818d00922562009c0c1008a0c9c4a985ab036e024400989588513049c4a742558396255a09ec13d047f093c19c4159818207d453a411d823a056211dc2510106246a11cc273049e066211bc485046e283414789fe846f0a4c14889f2846b0f94197821c82df03041ba406f895605c40b7806e81ab0354074421b886a08520f6c2d9026107a6128858309bd0306060808f046e08e411a89f083730ac405340c18182165a04ec2e7087e027411f41a194f616741f781e90b41030613c8237047208d44f8821b04fa09e411b823503720d7406089e1043609fc0f640c18436030411a8279046e0ba4169841f051227e2060c21b0182107c22540c184f208dc11a89f9046e09e411a81b9087e27dc19d8339049e030412a89f3034227020dcc279046e08d41db894304360ce411d851b13c209f40fc81cb064e27ec4fc81b9051619bc2948aa908ee12644fa428b846e08d4144c18b13810a0e1ae836305a107b627f851b067607b213ec2e905a109d61728282836706cc18f421b846e08d411c821b011e27c210dc275060a0ba410d824484eb0c7418d8242820b04141ea81dc81c7047407140c388460234061830505ad09c607983ce84df0bfc1b8426d805e00b4438426b87ca032a132c0bd0a02140c516852b049a14f4073425d846e00b404b417d805a0a3c0cd407382fa01ca05dc28f0175076e17f83ea81ff0ba407f41b187ca0f8c51041af835e076a01dc1b10075015e15c805684b71494113424b831616ba119c8ad005e233a115c18b045508be2938a26845b141c25d422b89060f7a114c18b0189089e0b880f4818b0034304405582d2031402a40f581ea089600680bc833708d40cd4089805e022201ec03d021901ee17883c28067) (ReplayFast.packedGroup 6 0x286409683e3033a100c026832d06520402027c1a9016d00f602b8019011e005c01985e9019a14ac043846b009e073c09689ed03160f7c50d84170079013e08a817d061a03dc27183a10b2615541478a1d025a0f8c0e8819d009e101c1538329017100f60e7812d13da062c3f183df036e00f450d4057811e005c2f4842501ee28b409440338bd200cc04b814a806717a40b589e7019a03dc2958a2d0496282420e8155140d005e00c808f00ae005c019802f026205ec16c83e3021a23840348908806700cc00b841d005e012c28881288067005c017833102c205ac471813105b200cc086890c806700bc07c4017806623d400b811703dd00ce019847511f500ce0b5803311b9015e00c802b0286155402b811b028a023c0a5c17f0b7e283202bc08f003200ac0a1855500ae046e147817d0662052c127826304e6055c08d4057829a00ac06a8057083a05544f48069141d05561e081450b2200ac07b8293025a056403b83db030a0be4204840508a9015e0a2852d02fe015a0a6c1450a2200ac2128129838a00540b4818502da28a4092812882970cc40a640d9852604b406c40198032045e0908285033e010200cc01911ce006404789f113fa03b61f1808b825a063a00cc08f03de006443b80090aaa22840ff88a28033006404788e50116236c06a88ed02e203b420e81f111d223ac07884ed02e503b646d88ed02e208a4477408b803210941df808f11ca05544754019811e006202bc9e914221734507401983de00242aa814b03fe006402b81ed1402278c0b8805301e227fa02bc1ef02c614440b24019801215540ff81630a2211d400c813105b2043402b80f913c5015e4f281e51409006623a81630a2210940e28015046206140c9819109260064514808b01da049408b80568297058c0fa89f3029627d20fac52d010e11d44fc81f513c217343f189f7036e080e20b803c83eb27d40fa815883fb0f8c07440c987c60322094c635025107d60c2801483db07b408641ef805e00ac31441e78016014412880f301bb15a406e40db82e200c205ac3ef049e113a00fc009003d00de01b80da81430d0c24b81c909c202841f480b503cd05760c5815c803f158c2a5801e83c3002c44941dd82d6261a0edc1db00160e8200fc2790b3a029c1938287003d059621281c50bee13cc0878125145206140b2816d0039075e2ce80a7064e0a1c2a74069812e14b40b880690499054e04b850481a7034c328405788220fbc02b8152806703bc01941cd84f6088423741b385b206b60eb8a98829700ac0a54159805605620bfc02b001a03bc0d984a081f305c407c4167805605fa0abc2d9047905561f181cc816704b4059415182a224b40a881550026246c0ab8167027905fe04b85be82cf0034128822d0b7e152c0ee809682af05444a3415581c6258a0a8c01302a20554041892482ab0544071892a82a30554009891307c605440d488aa82ab06b400940eb849e091a071c04900260f040c680e3002601241de83c1031a05540ab83c1002603ac0d6896a81d70f040b381e1002607bc4ae893b05fe062c075805512d222040b8802902fd07be1f180b714d2104c17f80df126d0796077846283c3004c4a5894712660f8c06f4167877a059a0aac90f123e245c489891b02aa0bfc20985470a562a342d181671222062c1cb87e2839b0ef40ad413b825a04ea0c6c18d009106b61f1813c81eb0bfc07a4155923e24844898155122d061e128817c82ff003c0bf406980d204a20b0c2ff035904e603b8445041d03d60bc8412817b00b408c4049802601240b080bd01ea00b445640f59262035e19783e5030609cc06b8244817b012405e81cb125101be14680fa809301bc024801303c204e40b081cd01ea04f41f28941129a0f944b88171030e140412880f9146e077612f866a839b24644b28967127205c41f2821714c607720c3c22712e1058655780bc8273073405e40d181a210ca07ac23b12250316142824480df012405e843b002607840b089170fa6256c4a2893701e22abc4b083e5016202fc0b780c505520b0c53181ef030e03c4006825101ea008c13883d1063204e4037416182c202f20bcca3701610326096816e8093012405e801303c22abc0bc820d03ea0f940f2817705b202dc0648171023a06dc32e81fd03520cbc1f2824504e6087443841fd90fe00a407c40c987ca0324546848d016228dc0bb832f0fbe1f844a481fd05fa0014101866a841f09a425c80da83fb0a344b441f583ca25c43238171023a06dc32e8887021600a4087801c83cb250449983e5016202dc51b8a43072222ba0bcc049017a2abc49082c1008e244c009891b051a05e401688aa82f30f9410c826905b2153426e8242809302f40098aaf009225841f2817883c32a8c05e41dd81de08920ecc02d03c9075e54680cc83a30e840fe4137805a04da0d9c0970a21066606c80b08183030413540538182014a0c7c0c1079905fe06081d0803b030400e4019818200620b1c0c1031d057606085b28297030426341498182052a094c0c10291049e060848a8233030420740f7818203da06ec0c101b9036e06080da819b030406640cb8182032a064c0c1019102fe06080be816f030405b40b1818202c204bc0c1012d0026060800881d3030408c408384a2020a06cc4730c7d02f605e801301b2))) (q (q (ReplayFast.packedGroup 6 0x265c10880c1130500ae17f802b02be045403b40d38526087a05dc161017502fe00480be81a304840bf40bf8a96034a05dc8fd07c223da03bc077142502ce0128076815f01f445240ad865e0f9410740a784f2165a04ec2e90189021e006814480a30094028407d87c2045c453405180a20372034c02700d101e60a983b080c30a1426a4047805e044201ec17d14160f8450340338522053200dc1490af5006608681068007000c108800303f200cc00c899f118a0a3c001897d1316048c023815d135d0066001801b003100ce00181f9007a000c0198001035d00f6030800300fa01e400d818d005e00f203ec00300f2006c0c688c1047e066a030c03300c2000c1f1828d008f107c174804705a5018601981fd005a22f446388c9018222ea023c2f9043500ce01981cb000500ce00c8985134626840e888c08033000c00ac09d014d000e00189a70032011c4cf88c500c226bc0ca80150065018617f80bb04de26c42a381c7151a0de448d4047800623144d3801904b225f40c881cd0c9a22444d7802503b50066001808f134e267c462828f0032246c198854f135e25f4019841d03e226b40ac8117112100664cf828f131625f400c89af0066026420e812503e207a44d64033933e00b414780fb136100662ad826e8007006400181dd0032000c0b580190006023c4c288bd12ea00cc4c6841d03e2064c4c4403387c60a3417f85590982054419381068007000c4c3803313360a344d58189118625ec0968061135210840ca85a7015e19cc023834d0dbe02fc0f886b301e62692030c13b01661644193804700fa12f405681648067096400189ab130e06444bd864d1352230c0e68293025a04ec4468591004a014403e804c800703d4047812301ee10840ca8673008e10840ca867302a202bc0db85a7024600cc068814d010e00bc001854d044602b451b82f90cd601fc1278061048503460c880d112f103de4c78975130a0cbc45e8193033a26242a683c101b103d60478033022e03d44d089b312fe231c4498029065e04b402884db033903d601982ff039e092407a85451346260444a84e5005204aa07ac2ff0c9606a200fc00b11150066047801f003210740f880f51336052c4bd40f5806610740f880f5022e10740f880f702a2047409c40f7883a138404c8107027e0c9c09987f30412081c0cb81c105f2114403f8491036903d60cc8978803300644cd88c312f604b40c981291349006608b801881a30f0408d88c0803300cc09180d1003203dc43980f5111103de0198113006603f40cc40198782006401981130066002c07b80fd118103de01280d901ed044e4bc80fd865e039207ac193111d0066445887311120cbc06c801881cb00a4005820e814f029c155815703720a72068c8c9112a260409680250355025e20a846501a100ce14682931181007e00f808f01ca054404b89a912f6266c1f180330a9615541c888c2812f03d404b89a081eb0bfc1d488c1037e25e2072c08f01ca26a44bd899b03160a341f18107118629d4193802d06e61442072c4e1013204fc0e480e51342041c09988c7064e081c089838f03c10396083832701ca153c146816680730a341f1814c803f007c0478123007203f407a8141005e26820a0c0e5039d03f64d589a901fa266a00fc01f0002023c091814101eb03d44d9806f134103d617f81cf01ea268c0d4c1a912f1007e00f814103ae26cc4d0832f0226231a0ebc12301d2073c01689a303a307444bc41cf839e230200fc01f028326a44d5897b03a2230a00fc01f0282075c48f41418282079416388c7004a224a0f2c8bb004a22220e8c6390a1a04ea03bc29300ed073e32588c8838b00bc0c641af85d2091411c82428357002c02884d301ed06a6149812d035504ee149813a83430a4c233414184f6082c237409d84f2050404e419f85c207ea069c56301a5012e012804a813b02740534199833226720cdc2930056066a0c8c191011e26444ce899f033323040c9c293025a07a20c8c08f12f105fe27883ee8297052c00b89a482fb0f941f18a1e808b0114511417b81e605ba091c1230c9105e60aa89cd07c2274a0b9c12d07c205ba0b4c4cf0195059e46780171181030601980c082cb00b4148863282c70f8c1f28a2482c309640b0412387c60f944d8405b8246016a0b0c3e50c9d056601281e682af09e40d0414184ee081208ec02904d902fe0a081ae802f033c00b406382e202fc031811c82ab0f941f189de829b00bc198820e8297005c4c989a702960a3400581e90b7222320a5c28d011e09440f4866b024a152c04c812f02a1051601480e882230cc408883f3020504c609a83f3026104e6198807082530f041f1828d0331046e096829303310436193820e820f072404c865f09c104060e4809909c2041c09f83270cb503360bc826e80f30d0423081c900f1005e047801702a2026427081250173043c2204097866200bc038c28d00e1021e14681f680af0a441f18ac2807b0a341f18138802f07e400b4033899a0cac12540198a9a067200bc00d010e023c00c80170bd200cc479805711be0334295803d12020e842a587ab0f5e0a341f181d10826129c107830d054e0cb4194829a807b1f8c0c583df036e080c4814033807a00640478017006617a423a817d022a0c3407b84e30742164c2aa828f02ce) (ReplayFast.packedGroup 6 0x23c0168013000e009400f8285113627040058027017e274423a89cd139609440cd88ce805b00bc01683e3000e007c1428273011e005c273889f125a009c198800911a61554032402f87c6001c00f828104fe009400e89d4805b002c1f18007003e0a1444f401d81860c0c00e4025800e023c0bc401f848a023c0038179000e023c00f814f0049007e0fc800705b2053c1f1808f002e05444ea897d005e0cc400681ac802f023c0038017038e05e200bc179018e007c06383e3002e25f2012c16b003f00144bc4017802e001200ec423033e0b4a002c001137600b44da808f136e0f8c146800d039626e401c8923022e225c01480e5003e0c9c08389be80030004002808f13990016000802d000a023c20e81f10062226c00780d5139e05c4034801309c2043c00e8025119d00c6090828509ee034415e8040800b0004002808f13810016000802d011e05e4002820d0086273c44d8171001e05a2002c9cb01a6233a000c02d0002107400281f113b200c427084a9021e227c014805a806300b420e81f1001a24b406a81d5005e074c0294005805a000412c80cf07c600140e589c3008e054425480871131001614683e304b2033c01880b7148613440a884a9020e0c9c31b8070800300044ef89c5000a27540ec88d2800b072c0164001805a055401980b7148600044e3832f033a2332000c001009e2362000c0b7051a2a4c0588a3700de0cbc0bb848d000200a400282fb02d219ac1aa8171037500ce0aa80310396270a018c04f03962342016c02d136a023c4db89bb07c626f401881f9137203344654031937a0f8c4df864b137203fc465402d811e00b401889cd13a227040bc81f913920bfc46780551136003c0594031805a0f8c4e2802d07c62774047817903f2275417f88d3022a0154007889e805b023c01689d1016e02f446b402d811e02dc01689c1017a2332016c02d139a013c469402d816e29a401688cf05260684335823f139100b6146800d016e29a409b806311aa04242d680eb11a100ae1f2805c80470a3c0f94007800e006e00b8011818e000a003c0c700360844011801b02120ba40538007006603042cb827f0486095c1ce82e3010a0c7400881a500fe019c08f80948047006c015800303960424011802d0379008e011802a805b0f941f1804502c500ae00d80a70006001c1de81cb021200ac02483e1016200d406c88dd07c202c406c80df11f500ae00d833904a6030402c80070066029c0018109060a09f419d818d03de283c07c89e88047006c17480a7048a0ce4129848900460c14046836b00ea019a011c2e9048a09cc19c8253050609f402c832706760714081401f851a02b200dc0c7011e008c00d8003003e00f409e401f805616b426a82b5049e01cc17b802d041a105412b83a5063a0c8c026805f00f60fa40f5816d0062031405580f1003e18140858185012601fa018c9f3046e23d4077866b0f921282016c02d006a0f84048803111f500d6472803181de05ca016c06b13f500ae4fa807313d216b426a82b5049e0bdc07780351422083412b804d07d2131401840238006006c011803d09aa09cc2d6824f0056049c05884b9146e015c32b88e68057135413985ad049e02d2011c4d504e616b412782f7004600ac19783e3024e022410b8183046a12e40a884d9000200b4130828d10ee04142f9402b8046135413985ad049e0f8c09380b1097228dc02b865711e1008e26a82730b5a093c17b802b07ca085c0d38183046a1364000802d03c621ec45a8023010217ca015c5ad049e242c077805100c222a200dc0030056006c01e8a07011623ca00dc02b0006006c02480ef001a012c05d88dd01c623e2025c0ef02e6283c4f480f9004a010c4524049942628544f588fd025a036a00dc02b00060124077800d027a02ec05c8043002602bc00d83d500a1012650988fd025a03bc006818f01ce01f402585108057000c015803d009201dc00680ef0106013c065890301c2237a024c02b000600f403b80790196141c05882c301e205ec0ad83ad024a0ef408780a50092069c139809680f301dc077807911fe032450c407981de00f40418079016e05bc1468a43024a0c9406b408393fa05cc4734077943e03b4482402b8056000c0a3800d00ee020c0c3890a805700ac06e40e381c2032a06ec003028e0372070c5070b6d037609e81bd07c60384511402b8056000c0d8813c8057000c071864d027a02ec0b1800d00560372071c14700ef280c07688f080d727ac03b8a16806303bc006803101ce05b4288818100d503860b880ef001a099206ec0e3017302940e181250172042a06bc0a501c502d64fe847d120102a60148118812f02d41204079940e013c480407781de00d202dc00d00f101460058050803f003400f404d873a025a019c41901c1004655d83468007000c45f80770006264c0088019800625da008c003011e26440168995025a0a4400c8033122607fc2a684e3145a0042019c003009a2654047899105220f8c01681008033000c026808f1322265414883e3005a00cc00c8912807f13dc14280a9007e016c1ca40c185020bd4122404d8182000c01680d68023013400884a081af035c4cc40c18006023c4c84043850a1974090824500860fc41b381df0345016602c8201011901de0fc80a70396000c4cc899112ee)) (q (ReplayFast.packedGroup 4 0x3c001832f002e0042004c0051386023c007801b113200a40048273001600540008003065e06cc1224015800a270c492808f001e006c44c8029005d002e00d800b1131002600d88990016023c00780051386002401089248013023c007801b1132005416c8029001213840e480990032026c033806d040e00ea004c08f001e00144e1801b113200a40048002802b023c007801b113200a400289c3003a0054001401d800a270c047800f004a249400d8899005213840e48019013e0c9c54c855d0039006608780a3006d0016063801904220012015c0c70031008e01f889c8007023c0078003138d006e04e89c30036023c016800e801300242aa802a803700fc492400380620042000c1c7018e006c00880030142003c01880011369005e00b80228063005c027402f802e0442016c017008d009e00b8130804b005c2c74021802e04d200ec01704cd0056197842b0055003e0638979001e0012009c0170195003e00782111391003e00789d105820072007c017004225e40658421002a05d444d8013001e27040a18010803b005c4e480911381005632680308023023c4678011002e0054468800d026222b401f801c803f005c05b401583f2005404e801710ea002c467801d8c6e03a200bc08f003e0a0413f8025003a001c01689c9002e) (ReplayFast.packedGroup 1 0x38001000a031c4bd800d00020014063897b011e003c00f8013025e24a40548022800300ac00680cf011e003c000802702a100060008009011e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17334 : (runProg 6 (evenMask 217) (s17334,get4 s17334 0) p17334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h57 h68 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have good : Claims4 f s17334 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6408 u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1603 96),(R (R Z7791 u99 99) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2807,Z4533⟩,⟨⟨Z565,(R Z6942 u119 119),Z565,Z565⟩,(R u118 (R u98 Z1967 98) 118),(R Z3153 u117 117),Z5225⟩,⟨⟨(R Z1041 u68 68),(R (R Z7154 u71 71) u119 119),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R Z2212 u11 11),Z3489,Z5651⟩,⟨⟨(R u74 Z1350 74),(R Z7500 u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2429 112),Z3773,Z6042⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z6502,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1649 96),(R Z7839 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2934 113),Z4751⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7001 u99 99),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2030,(R Z3261 u119 119),Z5337⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z7410,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u112 Z2279 112),Z3540,Z5702⟩,⟨⟨(R u32 Z1424 32),Z7544,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2475 112),Z3854,(R Z6128 u71 71)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6600 u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3009,Z4798⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7087 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2083,Z3322,Z5408⟩,⟨⟨(R u96 Z1232 96),Z7443,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2340,Z3642,Z5776⟩,⟨⟨(R u85 Z1507 85),(R (R Z7597 u83 83) u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u113 Z2603 113),Z3878,Z6294⟩⟩,⟨⟨⟨(R u74 Z501 74),Z6672,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1892,Z3075,Z4903⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7124 u71 71) u119 119),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u98 Z2164 98),Z3375,Z5562⟩,⟨⟨Z1293,Z7473,Z1293,Z1293⟩,(R u112 Z2378 112),Z3704,Z5837⟩,⟨⟨(R u96 Z1549 96),(R Z7697 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2692 49),Z4233,Z6339⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R Z6420 u83 83),(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z7801,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2840,Z4633⟩,⟨⟨Z620,(R Z6946 u83 83),Z620,Z620⟩,Z1984,Z3165,Z5233⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7167 u71 71) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2236 u99 99),Z3498,Z5680⟩,⟨⟨Z1369,Z7516,Z1369,Z1369⟩,(R u112 Z2434 112),Z3800,Z6070⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6512,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1653 96),Z2942,Z4770⟩,⟨⟨(R u74 Z702 74),(R Z7033 u119 119),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u48 Z2047 48),(R u48 (R u32 Z3280 32) 48),Z5360⟩,⟨⟨Z1155,(R Z7416 u83 83),Z1155,Z1155⟩,Z2304,Z3557,Z5706⟩,⟨⟨(R u96 Z1440 96),Z7550,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2479 112),Z3860,(R Z6140 u71 71)⟩⟩,⟨⟨⟨Z310,(R Z6616 u119 119),Z310,Z310⟩,(R (R Z1788 u3 3) u51 51),Z3041,Z4824⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7094 u71 71),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z2108 u9 9) u57 57),Z3326,Z5507⟩,⟨⟨(R u96 Z1241 96),(R Z7458 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2344,Z3649,Z5823⟩,⟨⟨(R u85 Z1512 85),(R Z7605 u83 83),(R u85 Z1512 85),(R u85 Z1512 85)⟩,Z2646,Z3981,Z6308⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6700 u119 119),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1897,Z3104,Z4971⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7139 u71 71) u99 99),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u98 (R u74 Z2171 74) 98),Z3397,Z5571⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7483 u119 119),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u112 Z2388 112),Z3719,Z5851⟩,⟨⟨(R u96 Z1560 96),(R Z7708 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u118 Z2780 118),Z4375,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z6436 u83 83) u119 119),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1632 32),(R Z7813 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2879 118),Z4701⟩,⟨⟨(R Z644 u9 9),(R Z6955 u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1993,(R u118 Z3189 118),Z5288⟩,⟨⟨(R Z1116 u21 21),Z7400,(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2253 48),Z3505,Z5685⟩,⟨⟨(R u75 Z1389 75),(R Z7531 u99 99),(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u48 Z2457 48),Z3824,Z6094⟩⟩,⟨⟨⟨Z247,Z6528,Z247,Z247⟩,(R u96 Z1657 96),Z2965,Z4778⟩,⟨⟨(R Z747 u11 11),(R Z7074 u71 71),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3306 96) 112),Z5381⟩,⟨⟨(R Z1170 u21 21),(R Z7422 u83 83),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2313,Z3575,Z5730⟩,⟨⟨(R u96 Z1451 96),(R Z7563 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2484 112),Z3867,(R Z6144 u71 71)⟩⟩,⟨⟨⟨(R u4 Z354 4),Z6632,(R u4 Z354 4),(R u4 Z354 4)⟩,(R u4 Z1828 4),Z3048,Z4867⟩,⟨⟨Z904,(R (R Z7100 u71 71) u83 83),Z904,Z904⟩,(R (R Z2131 u73 73) u97 97),Z3333,Z5529⟩,⟨⟨(R u96 Z1247 96),Z7462,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2349 48),Z3666,Z5827⟩,⟨⟨(R u32 Z1530 32),(R Z7610 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2652 u50 50) u51 51),Z4017,Z6320⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z6886 u71 71),(R u75 Z545 75),(R u75 Z545 75)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3109,Z5053⟩,⟨⟨Z993,(R (R Z7144 u71 71) u99 99),Z993,Z993⟩,(R u74 Z2178 74),Z3437,Z5584⟩,⟨⟨Z1316,Z7487,Z1316,Z1316⟩,(R u48 Z2402 48),Z3759,Z5861⟩,⟨⟨(R u32 Z1578 32),(R Z7769 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4405,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),(R Z6446 u83 83),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1645 96),(R Z7819 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2927 113),Z4734⟩,⟨⟨Z660,(R (R Z6962 u83 83) u99 99),Z660,Z660⟩,(R (R Z2025 u71 71) u99 99),Z3222,Z5311⟩,⟨⟨(R u85 Z1126 85),Z7405,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2261 48),Z3531,Z5698⟩,⟨⟨(R Z1408 u83 83),(R Z7538 u99 99),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u48 Z2471 48),Z3828,(R Z6114 u71 71)⟩⟩,⟨⟨⟨Z289,(R Z6580 u99 99),Z289,Z289⟩,(R u49 (R u1 Z1679 1) 49),(R Z2997 u114 114),Z4783⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7081 u71 71),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2071 112),Z3318,Z5396⟩,⟨⟨(R u32 Z1210 32),Z7438,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2333,Z3615,Z5764⟩,⟨⟨Z1485,(R Z7581 u83 83),Z1485,Z1485⟩,(R u49 Z2501 49),Z3871,(R Z6162 u71 71)⟩⟩,⟨⟨⟨(R Z403 u71 71),Z6652,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1871,Z3056,Z4882⟩,⟨⟨Z920,(R (R Z7106 u71 71) u83 83),Z920,Z920⟩,Z2136,Z3351,Z5547⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z7467,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2364 48),Z3686,Z5831⟩,⟨⟨(R u32 Z1535 32),(R (R Z7619 u83 83) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2676 u114 114),Z4101,Z6328⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),(R Z6893 u71 71),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,(R u118 (R u98 Z1956 98) 118),Z3138,Z5156⟩,⟨⟨Z1030,(R Z7149 u71 71),Z1030,Z1030⟩,Z2189,Z3460,Z5616⟩,⟨⟨(R u74 Z1341 74),(R Z7493 u83 83),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2409 48),Z3765,Z5871⟩,⟨⟨(R u96 Z1599 96),(R Z7774 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2796,Z4449,Z6396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6414 u83 83) u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1604 96),(R (R Z7793 u99 99) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2810 u51 51),Z4601⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z6943,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,(R u98 Z1968 98),(R Z3155 u117 117),Z5227⟩,⟨⟨(R u85 Z1070 85),(R Z7155 u71 71),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u75 Z2219 75),Z3493,Z5668⟩,⟨⟨Z1355,(R Z7513 u99 99),Z1355,Z1355⟩,(R u112 Z2430 112),Z3774,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z6504,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u96 Z1650 96),(R Z7850 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2936 113),Z4752⟩,⟨⟨Z671,(R (R Z7005 u99 99) u119 119),Z671,Z671⟩,(R u48 Z2038 48),(R Z3262 u119 119),Z5353⟩,⟨⟨(R u118 Z1137 118),(R Z7412 u83 83),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2286 112),Z3542,Z5703⟩,⟨⟨(R u32 Z1426 32),Z7545,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2476 112),Z3855,(R (R Z6134 u71 71) u99 99)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6602,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3018,Z4818⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7088 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2084,Z3323,Z5413⟩,⟨⟨(R u96 Z1235 96),(R Z7453 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2341,Z3644,Z5779⟩,⟨⟨(R u85 Z1509 85),(R (R Z7598 u83 83) u99 99),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R (R (R Z2626 u83 83) u99 99) u119 119),Z3880,(R Z6298 u83 83)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6692 u119 119),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1893,Z3078,Z4905⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7126 u71 71),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u74 Z2166 74),Z3384,Z5563⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7475 u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2385 112),Z3706,Z5842⟩,⟨⟨(R u96 Z1556 96),(R (R Z7701 u99 99) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2693 49),Z4249,Z6340⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6422 u83 83),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1608 96),Z7802,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2864 u54 54),Z4645⟩,⟨⟨Z621,Z6951,Z621,Z621⟩,Z1988,(R Z3180 u54 54),Z5234⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7169 u71 71) u119 119),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2243 48),Z3500,Z5681⟩,⟨⟨Z1375,(R Z7518 u119 119),Z1375,Z1375⟩,(R u112 Z2435 112),Z3820,Z6074⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6518 u119 119),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1654 96),Z2958,Z4771⟩,⟨⟨Z721,(R Z7068 u71 71),Z721,Z721⟩,(R u48 Z2050 48),(R u48 (R u32 Z3283 32) 48),Z5362⟩,⟨⟨Z1165,(R Z7417 u83 83),Z1165,Z1165⟩,Z2307,Z3559,Z5707⟩,⟨⟨(R u96 Z1444 96),Z7551,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2480 112),Z3861,(R Z6141 u71 71)⟩⟩,⟨⟨⟨Z320,Z6620,Z320,Z320⟩,(R (R Z1789 u3 3) u51 51),Z3045,Z4825⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7096 u71 71) u83 83),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2109 u9 9) u57 57),Z3327,Z5513⟩,⟨⟨(R u96 Z1242 96),(R Z7459 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2345,Z3651,Z5824⟩,⟨⟨Z1515,(R Z7606 u83 83),Z1515,Z1515⟩,Z2647,Z3987,(R Z6314 u99 99)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6704,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1899,Z3105,Z5001⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z7141 u71 71) u99 99) u119 119),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u74 Z2172 74),Z3433,Z5574⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7484 u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u112 Z2389 112),Z3724,Z5854⟩,⟨⟨(R u96 Z1561 96),Z7711,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4389,(R Z6350 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z6440 u83 83),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1636 32),(R Z7814 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2891 u119 119),Z4705⟩,⟨⟨Z647,Z6957,Z647,Z647⟩,Z1996,(R u118 Z3193 118),Z5289⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R Z7402 u99 99),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,(R u48 Z2254 48),Z3506,Z5686⟩,⟨⟨(R u75 Z1398 75),(R Z7532 u99 99),(R u75 Z1398 75),(R u75 Z1398 75)⟩,(R u48 Z2458 48),Z3825,Z6098⟩⟩,⟨⟨⟨Z261,Z6532,Z261,Z261⟩,(R u96 Z1658 96),(R Z2993 u114 114),Z4780⟩,⟨⟨(R Z749 u11 11),(R Z7075 u71 71),(R Z749 u11 11),(R Z749 u11 11)⟩,(R u112 Z2065 112),(R u112 (R u96 Z3309 96) 112),Z5392⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R Z7435 u99 99),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,Z2314,Z3577,Z5731⟩,⟨⟨(R u96 Z1452 96),Z7566,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2485 112),Z3868,(R Z6148 u71 71)⟩⟩,⟨⟨⟨Z377,(R Z6640 u119 119),Z377,Z377⟩,(R u98 Z1856 98),Z3050,Z4877⟩,⟨⟨(R Z906 u50 50),(R (R (R Z7103 u71 71) u83 83) u119 119),(R Z906 u50 50),(R Z906 u50 50)⟩,(R (R Z2133 u73 73) u97 97),Z3335,Z5531⟩,⟨⟨Z1250,(R Z7464 u119 119),Z1250,Z1250⟩,(R u48 Z2351 48),Z3668,Z5828⟩,⟨⟨(R u32 Z1532 32),(R Z7611 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2659,Z4029,Z6321⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),(R Z6887 u71 71),(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,Z1924,Z3115,Z5055⟩,⟨⟨(R u4 Z999 4),(R Z7145 u71 71),(R u4 Z999 4),(R u4 Z999 4)⟩,(R u98 Z2179 98),Z3446,Z5585⟩,⟨⟨Z1335,Z7488,Z1335,Z1335⟩,(R u48 Z2403 48),Z3760,Z5863⟩,⟨⟨(R u32 Z1580 32),(R Z7770 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2789,Z4411,Z6376⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),(R Z6448 u83 83),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u96 Z1646 96),(R Z7827 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2928 113),Z4735⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6963 u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R (R Z2026 u71 71) u99 99) u119 119),Z3234,Z5330⟩,⟨⟨(R u85 Z1127 85),(R Z7407 u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2269 112),Z3536,Z5699⟩,⟨⟨Z1413,Z7539,Z1413,Z1413⟩,(R u112 Z2472 112),Z3829,(R (R Z6119 u71 71) u83 83)⟩⟩,⟨⟨⟨Z293,(R (R Z6588 u99 99) u119 119),Z293,Z293⟩,(R u98 Z1749 98),Z2999,Z4788⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7082 u71 71) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2073 112),Z3319,Z5404⟩,⟨⟨(R u32 Z1219 32),(R Z7440 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2334,Z3616,Z5765⟩,⟨⟨(R u85 Z1497 85),(R (R Z7584 u83 83) u119 119),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3874,(R Z6164 u71 71)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z6660 u119 119),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,Z1879,Z3066,Z4888⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7119 u71 71) u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R (R Z2158 u10 10) u34 34),Z3352,Z5548⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z7468,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u112 Z2375 112),Z3699,Z5832⟩,⟨⟨(R u96 Z1546 96),(R (R Z7627 u83 83) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2677 u114 114),Z4169,(R Z6334 u119 119)⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R Z6897 u71 71) u119 119),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u98 Z1957 98),Z3147,Z5177⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z7150 u71 71),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,Z2191,Z3465,Z5631⟩,⟨⟨Z1342,(R Z7494 u83 83),Z1342,Z1342⟩,(R u48 Z2410 48),Z3767,(R Z5882 u71 71)⟩,⟨⟨(R u96 Z1600 96),(R Z7775 u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2797,Z4481,Z6398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6416 u83 83) u99 99),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1605 96),(R Z7794 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2812 u51 51),Z4625⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z6944,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,(R u118 (R u98 Z1969 98) 118),(R Z3156 u117 117),Z5231⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7157 u71 71),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u75 Z2228 75),Z3495,Z5669⟩,⟨⟨Z1360,Z7514,Z1360,Z1360⟩,(R u112 Z2431 112),Z3794,Z6058⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6506,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1651 96),(R Z7851 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2937 113),Z4760⟩,⟨⟨(R Z694 u10 10),(R Z7012 u119 119),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2039 48),Z3264,Z5358⟩,⟨⟨Z1148,(R (R Z7414 u83 83) u99 99),Z1148,Z1148⟩,(R u112 Z2287 112),Z3553,Z5704⟩,⟨⟨(R u32 Z1431 32),Z7546,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2477 112),Z3856,(R (R Z6136 u71 71) u99 99)⟩⟩,⟨⟨⟨Z308,Z6604,Z308,Z308⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z3023 u51 51) u57 57),Z4822⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7091 u71 71) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2105 u9 9),Z3324,Z5414⟩,⟨⟨(R u96 Z1236 96),(R Z7454 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2342,Z3645,Z5785⟩,⟨⟨(R u85 Z1510 85),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u85 Z1510 85),(R u85 Z1510 85)⟩,Z2628,Z3881,(R Z6300 u83 83)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6694 u119 119),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,Z1894,Z3081,Z4921⟩,⟨⟨Z941,(R (R Z7137 u71 71) u99 99),Z941,Z941⟩,(R u98 Z2167 98),Z3385,Z5564⟩,⟨⟨(R Z1302 u81 81),Z7476,(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R u112 Z2386 112),Z3708,Z5846⟩,⟨⟨(R u96 Z1557 96),(R Z7702 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2698 49),Z4293,Z6342⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6424 u83 83),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1627 32),(R Z7804 u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2865,Z4673⟩,⟨⟨Z622,Z6952,Z622,Z622⟩,Z1989,(R Z3182 u54 54),Z5255⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7170 u71 71),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2247 48),Z3501,Z5683⟩,⟨⟨Z1378,Z7520,Z1378,Z1378⟩,(R u112 Z2436 112),Z3821,Z6076⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6520 u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1655 96),Z2959,Z4772⟩,⟨⟨Z724,(R (R Z7069 u71 71) u83 83),Z724,Z724⟩,(R u112 Z2058 112),(R u48 (R u32 Z3284 32) 48),Z5374⟩,⟨⟨Z1167,(R (R Z7419 u83 83) u119 119),Z1167,Z1167⟩,Z2310,Z3560,Z5726⟩,⟨⟨(R u96 Z1445 96),(R Z7553 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2482 112),Z3863,(R Z6142 u71 71)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z6624,(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R Z1791 u3 3) u51 51),Z3046,Z4846⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2110,Z3328,Z5524⟩,⟨⟨(R u96 Z1244 96),(R Z7460 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2346,Z3663,Z5825⟩,⟨⟨(R u32 Z1520 32),(R (R Z7608 u83 83) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2648,Z3993,(R Z6316 u99 99)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6708,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3107,Z5035⟩,⟨⟨Z989,(R (R Z7142 u71 71) u99 99),Z989,Z989⟩,(R u98 Z2176 98),Z3434,Z5576⟩,⟨⟨Z1307,(R Z7485 u119 119),Z1307,Z1307⟩,(R u112 Z2390 112),Z3756,Z5856⟩,⟨⟨(R u32 Z1574 32),(R Z7714 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4391,(R Z6366 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R Z6442 u83 83),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1642 32),Z7816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2921 113),Z4717⟩,⟨⟨Z648,Z6958,Z648,Z648⟩,Z2002,Z3207,Z5291⟩,⟨⟨(R u85 Z1122 85),Z7403,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2255 48),Z3527,Z5692⟩,⟨⟨(R u75 Z1402 75),(R (R Z7535 u99 99) u119 119),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u48 Z2461 48),Z3826,(R Z6110 u71 71)⟩⟩,⟨⟨⟨Z263,(R Z6572 u99 99),Z263,Z263⟩,(R u49 (R u1 Z1675 1) 49),(R Z2994 u114 114),Z4781⟩,⟨⟨(R u75 Z762 75),(R (R Z7078 u71 71) u119 119),(R u75 Z762 75),(R u75 Z762 75)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3310 96) 112),Z5393⟩,⟨⟨Z1201,Z7436,Z1201,Z1201⟩,Z2315,Z3613,Z5737⟩,⟨⟨(R u96 Z1458 96),(R (R Z7579 u83 83) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2487 112),Z3869,(R (R Z6156 u71 71) u119 119)⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z6644,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,(R u98 Z1858 98),Z3051,Z4878⟩,⟨⟨(R Z907 u50 50),(R (R Z7104 u71 71) u83 83),(R Z907 u50 50),(R Z907 u50 50)⟩,(R (R Z2134 u73 73) u97 97),Z3337,Z5534⟩,⟨⟨Z1254,Z7465,Z1254,Z1254⟩,(R u48 Z2359 48),Z3670,Z5829⟩,⟨⟨(R u32 Z1533 32),(R (R Z7614 u83 83) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2664,Z4045,Z6322⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),(R (R Z6888 u71 71) u83 83),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,(R (R Z1950 u34 34) u54 54),Z3121,Z5059⟩,⟨⟨(R u4 Z1005 4),(R Z7146 u71 71),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u98 (R u74 Z2180 74) 98),Z3452,Z5586⟩,⟨⟨(R u74 Z1336 74),(R Z7490 u83 83),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2405 48),Z3761,Z5867⟩,⟨⟨(R u32 Z1581 32),(R (R Z7772 u99 99) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2790,Z4417,(R Z6386 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),(R Z6498 u99 99),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u96 Z1647 96),(R Z7828 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2930 113),Z4740⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6964 u83 83),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R (R Z2028 u71 71) u99 99) u119 119),Z3236,Z5332⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z7408,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u112 Z2273 112),Z3538,Z5700⟩,⟨⟨(R u32 Z1418 32),Z7540,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2473 112),Z3830,(R (R Z6120 u71 71) u83 83)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6592 u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3005,Z4794⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7084 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2074 112),Z3320,Z5405⟩,⟨⟨(R u32 Z1221 32),Z7441,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2338,Z3617,Z5767⟩,⟨⟨(R u85 Z1500 85),(R Z7586 u83 83),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u113 Z2512 113),Z3875,(R Z6166 u71 71)⟩⟩,⟨⟨⟨(R Z405 u68 68),Z6664,(R Z405 u68 68),(R Z405 u68 68)⟩,Z1881,Z3068,Z4900⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7120 u71 71),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R Z2159 u10 10),Z3357,Z5560⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7470 u119 119),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2376 112),Z3701,Z5834⟩,⟨⟨(R u96 Z1547 96),(R (R Z7628 u83 83) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2678 u114 114),Z4197,(R Z6336 u119 119)⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),Z6932,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,(R u118 Z1960 118),Z3150,Z5191⟩,⟨⟨(R Z1037 u83 83),(R Z7151 u71 71),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2200,Z3467,Z5637⟩,⟨⟨(R u74 Z1343 74),(R (R Z7497 u83 83) u119 119),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2411 48),Z3769,(R Z5938 u119 119)⟩,⟨⟨(R u96 Z1601 96),(R (R Z7778 u99 99) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2801,Z4493,Z6400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6418 u83 83),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1606 96),(R Z7799 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2813 u51 51),Z4629⟩,⟨⟨Z618,Z6945,Z618,Z618⟩,Z1977,(R Z3157 u117 117),Z5232⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7159 u71 71) u119 119),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u75 Z2231 75),Z3496,Z5671⟩,⟨⟨Z1362,Z7515,Z1362,Z1362⟩,(R u112 Z2432 112),Z3799,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6508,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1652 96),(R u113 Z2939 113),Z4768⟩,⟨⟨(R Z697 u10 10),Z7015,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3274 32) 48),Z5359⟩,⟨⟨Z1154,(R Z7415 u83 83),Z1154,Z1154⟩,Z2295,Z3555,Z5705⟩,⟨⟨(R u32 Z1432 32),(R Z7548 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2478 112),Z3859,(R Z6138 u71 71)⟩⟩,⟨⟨⟨Z309,Z6608,Z309,Z309⟩,(R Z1787 u3 3),(R (R Z3025 u51 51) u57 57),Z4823⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7093 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2107 u9 9) u57 57),Z3325,Z5416⟩,⟨⟨(R u96 Z1238 96),(R (R Z7457 u99 99) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2343,Z3647,Z5787⟩,⟨⟨Z1511,(R (R Z7604 u83 83) u99 99),Z1511,Z1511⟩,Z2645,Z3884,Z6306⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6696 u119 119),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,Z1896,Z3101,Z4947⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7138 u71 71) u99 99),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u98 Z2170 98),Z3388,Z5565⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7478,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u112 Z2387 112),Z3710,Z5849⟩,⟨⟨(R u96 Z1559 96),Z7705,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 Z2776 118),Z4349,Z6344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6428 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1628 32),(R Z7812 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2866 u54 54),Z4693⟩,⟨⟨Z627,Z6953,Z627,Z627⟩,Z1990,(R Z3184 u54 54),Z5286⟩,⟨⟨Z1095,(R Z7398 u83 83),Z1095,Z1095⟩,(R u48 Z2248 48),Z3503,Z5684⟩,⟨⟨(R Z1381 u11 11),Z7521,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u112 Z2437 112),Z3823,Z6092⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6524,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1656 96),Z2962,Z4776⟩,⟨⟨(R Z746 u11 11),(R Z7071 u71 71),(R Z746 u11 11),(R Z746 u11 11)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3300 96) 112),Z5376⟩,⟨⟨(R Z1169 u21 21),(R Z7421 u83 83),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2312,Z3561,Z5727⟩,⟨⟨(R u96 Z1450 96),(R Z7562 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2483 112),Z3866,(R Z6143 u71 71)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6628,(R Z326 u3 3),(R Z326 u3 3)⟩,Z1818,Z3047,Z4848⟩,⟨⟨Z883,(R (R Z7099 u71 71) u83 83),Z883,Z883⟩,Z2121,Z3331,Z5526⟩,⟨⟨(R u96 Z1245 96),Z7461,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2347,Z3665,Z5826⟩,⟨⟨(R u32 Z1523 32),(R Z7609 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2651 u50 50) u51 51),Z3995,Z6318⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z6712,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3108,Z5041⟩,⟨⟨(R u4 Z992 4),(R (R Z7143 u71 71) u99 99),(R u4 Z992 4),(R u4 Z992 4)⟩,(R u98 (R u74 Z2177 74) 98),Z3436,Z5581⟩,⟨⟨Z1312,Z7486,Z1312,Z1312⟩,Z2401,Z3758,Z5857⟩,⟨⟨(R u32 Z1577 32),(R Z7729 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4401,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R Z6444 u83 83),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1643 96),Z7817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2924 113),Z4733⟩,⟨⟨Z654,(R Z6960 u83 83),Z654,Z654⟩,(R (R Z2024 u99 99) u119 119),Z3211,Z5297⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z7404,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u48 Z2259 48),Z3528,Z5696⟩,⟨⟨(R u75 Z1405 75),(R Z7537 u99 99),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 Z2465 48),Z3827,(R Z6112 u71 71)⟩⟩,⟨⟨⟨Z272,(R Z6576 u99 99),Z272,Z272⟩,(R u49 (R u1 Z1678 1) 49),(R Z2996 u114 114),Z4782⟩,⟨⟨(R Z774 u71 71),(R Z7080 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u112 Z2070 112),Z3317,Z5394⟩,⟨⟨(R u32 Z1209 32),Z7437,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2327,Z3614,Z5751⟩,⟨⟨Z1466,(R Z7580 u83 83),Z1466,Z1466⟩,(R u49 Z2500 49),Z3870,(R Z6160 u71 71)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z6648,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,(R (R Z1869 u68 68) u99 99),Z3054,Z4880⟩,⟨⟨(R Z908 u50 50),(R (R Z7105 u71 71) u83 83),(R Z908 u50 50),(R Z908 u50 50)⟩,(R (R Z2135 u73 73) u97 97),Z3341,Z5543⟩,⟨⟨Z1255,Z7466,Z1255,Z1255⟩,(R u48 Z2360 48),Z3674,Z5830⟩,⟨⟨(R u32 Z1534 32),(R Z7617 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2673,Z4059,Z6324⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R Z6892 u71 71) u99 99),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u98 Z1955 98),(R Z3131 u57 57),Z5137⟩,⟨⟨Z1028,(R (R Z7148 u71 71) u119 119),Z1028,Z1028⟩,(R u98 (R u74 Z2182 74) 98),Z3456,Z5597⟩,⟨⟨Z1338,(R (R Z7492 u83 83) u99 99),Z1338,Z1338⟩,(R u48 Z2408 48),Z3763,Z5870⟩,⟨⟨(R u32 Z1582 32),(R Z7773 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2795,Z4419,Z6394⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),(R Z6500 u99 99),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1648 96),(R Z7829 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2933 113),Z4746⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6967 u83 83) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R (R Z2029 u71 71) u99 99) u119 119),Z3260,Z5336⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z7409,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u112 Z2274 112),Z3539,Z5701⟩,⟨⟨(R u32 Z1420 32),(R Z7542 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2474 112),Z3852,(R Z6126 u71 71)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6596 u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u98 (R (R Z1760 u66 66) u97 97) 98),Z3006,Z4796⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7086 u71 71) u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2076 112),Z3321,Z5407⟩,⟨⟨(R u96 Z1229 96),Z7442,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2339,Z3620,Z5775⟩,⟨⟨(R u85 Z1503 85),(R Z7587 u83 83),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z3876,(R Z6168 u71 71)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z6668,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1887,Z3074,Z4902⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7121 u71 71),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z2162 u10 10) u34 34),Z3359,Z5561⟩,⟨⟨Z1281,Z7471,Z1281,Z1281⟩,(R u112 Z2377 112),Z3703,Z5836⟩,⟨⟨(R u96 Z1548 96),(R (R Z7629 u83 83) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2680 u114 114),Z4221,Z6337⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6937 u99 99),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u118 (R u98 Z1962 98) 118),(R Z3152 u117 117),Z5205⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z7152 u71 71),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,Z2203,Z3488,Z5649⟩,⟨⟨(R u74 Z1347 74),(R Z7499 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2428 112),Z3771,(R Z6030 u71 71)⟩,⟨⟨(R u96 Z1602 96),(R (R Z7783 u99 99) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2803,Z4509,(R Z6406 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17334 ok17334)
