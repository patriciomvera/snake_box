import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29770 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3539325) (lf 2113542) (lf 2113542)) (node (lf 10846928735012546469894) (lf 8043555114444149587984) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564270277) (lf 7305793433487435923464) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091565) (lf 8707809048879858073636) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835723) (lf 981891931620196380) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819226791) (lf 88521021857818) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 9076689873965052117004) (lf 7583965261) (lf 7583965261)) (lf 17114833115)) (node (node (lf 1243039680132513813) (lf 981880387217866798) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825655849) (lf 738678859909857306) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 945838390622994452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297)) (node (node (lf 85837127537679366701088780) (lf 963883583041880142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 1062964968028782625) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 7453376400973216923670) (lf 14832738461) (lf 14832738461)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 900809545336029200) (lf 13221798021) (lf 13221798021)) (node (lf 11879653543) (lf 8043483061248158040088) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 7305550241306580729868) (lf 44535388921925) (lf 44535388921925)) (node (lf 17047339182) (lf 9076689888258703278118) (lf 17047339182) (lf 17047339182))) (node (node (lf 43431850270727) (lf 963859941058854942) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702673) (lf 945844441561317384) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 7453160223793056235534) (lf 50033618231379) (lf 50033618231379)) (lf 2072797)) (node (node (lf 100615582834835) (lf 981883685752750132) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 1157533966891794468) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 1107976775717404692) (lf 8120901657) (lf 8120901657)) (lf 3326235)) (node (node (lf 86441664234464075638292494) (lf 1144031964036055126) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105533) (lf 7231763262812585050120) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 7305658335394219212826) (lf 17114587355) (lf 17114587355)) (lf 3408207))) (node (node (node (lf 22541666230281) (lf 810737553325326360) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 6051225687487578062860) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980287669) (lf 945866977925742642) (lf 16980287669) (lf 16980287669))) (node (node (lf 927837191354318991) (lf 963862690173468712) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 29140480991253) (lf 88520215658510) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 8707601871202370748430) (lf 119311307530437) (lf 119311307530437)) (lf 17114783935)) (node (node (lf 84628054252200188107210772) (lf 1144014371850010678) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 945847186716147745) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955625000986) (lf 6125012669280108625942) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309861)) (node (node (lf 8191210140627843104918) (lf 7600743184681767469072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521466949) (lf 6051207670890045292552) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 8707755000186771390490) (lf 1810641) (lf 1810641)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 1144003925751349272) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580074636) (lf 7527046288075924013086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 7748380185467472363532) (lf 13893198023) (lf 13893198023)) (node (lf 136905775308983) (lf 8707773038774536716358) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697043081) (lf 963864889196724268) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 10804936724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 7748515294555805351950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3318163)) (node (node (lf 1270064574955225115) (lf 963880284506996808) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 945863684692525124) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 7231871356900223533078) (lf 8389369947) (lf 8389369947)) (lf 3309875)) (node (node (lf 160531650773029) (lf 7526983229984559317008) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 7453223270889304653832) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711753897) (lf 909817289648783396) (lf 16711753897) (lf 16711753897)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 100066833784994) (lf 7527055287578597376016) (lf 100066833784994) (lf 100066833784994)) (node (lf 7969930299079227113608) (lf 7748524298456525225992) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573168812) (lf 909818389160411174) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 112711552868493) (lf 1144003926019784732) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 725157614459142152) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 9076743917160580661260) (lf 14027448525) (lf 14027448525)) (lf 17047716058)) (node (node (lf 47830836387863) (lf 1116988376039227438) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 891801247240732698) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 909811792090447892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293461)) (node (node (lf 103914386186381) (lf 1144027565989544014) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056831) (lf 6051162634893771505672) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 7748542320551616135190) (lf 6376087639) (lf 6376087639)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 963877532305375248) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 7895918115857467949080) (lf 97318121808009) (lf 97318121808009)) (node (lf 59929625469003) (lf 738667307118788620) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132188794928) (lf 8707809049979369701414) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 25840603750407) (lf 1080953531370700830) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174686381) (lf 76974471151628) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 693632411296284686) (lf 185823505596499) (lf 185823505596499)) (lf 16980484317)) (node (node (lf 819742003801809042) (lf 1144013272338382900) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341811) (lf 91262820859937) (lf 4228341811) (lf 4228341811)) (node (lf 14564384921) (lf 891820483057057812) (lf 14564384921) (lf 14564384921)) (lf 3473693)) (node (node (lf 87421577519247) (lf 1135026963804553306) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 8707502788712033533960) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9076545766473557393434) (lf 14967038111) (lf 14967038111)) (lf 3227987))) (node (node (node (lf 9740061028098951421958) (lf 900809545872900120) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7315234853) (lf 7600833263271384809500) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 8707556834106585333772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16913170612) (lf 1108000964973576242) (lf 16913170612) (lf 16913170612))) (node (node (lf 44531361898509) (lf 1134999476013858856) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058213) (lf 747686058359308302) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 7453232281387094294542) (lf 14295916741) (lf 14295916741)) (lf 1056889)) (node (node (lf 119307280507017) (lf 954865386523361338) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 1062940782329954342) (lf 8389107741) (lf 8389107741)) (node (lf 14832853147) (lf 7453178242589612261398) (lf 14832853147) (lf 14832853147)) (lf 3424553)) (node (node (lf 270367) (lf 6198808649475800924176) (lf 270367) (lf 270367)) (node (lf 954873085387358340) (lf 7748308125674411048968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1777825) (lf 9076707896060143026202) (lf 1777825) (lf 1777825)) (lf 3514795))) (node (node (node (lf 13624270987) (lf 774708756574732316) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7896134291938117009438) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893197967) (lf 891789696731332620) (lf 13893197967) (lf 13893197967)) (node (lf 136356019486902) (lf 9076861042636729712710) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7674638256168252850312) (lf 1116987276527599660) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 115459526115348) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 7748524301755060109326) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 120407060603027) (lf 1144024267454660680) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 909835981346619425) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 8707610882799672016918) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 810742502202319010) (lf 6346436645261274316816) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661570228418) (lf 7231871349203642138632) (lf 117661570228418) (lf 117661570228418)) (node (lf 16644636840) (lf 7305793448880598712356) (lf 16644636840) (lf 16644636840)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 734173610343907344) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 7600977371862391160848) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 8707773004689676255240) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114734799) (lf 7305793449980110340134) (lf 17114734799) (lf 17114734799))) (node (node (lf 7526974222789667537028) (lf 810737553727979550) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 738678858701897736) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 891790796242714638) (lf 14027432137) (lf 14027432137)) (lf 17047437498)) (node (node (lf 30238650327047) (lf 837768497676632116) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639157) (lf 1062938033081122842) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 891802890870751252) (lf 5973401673) (lf 5973401673)) (lf 3326231)) (node (node (lf 990879889489084556) (lf 1117009266760155220) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564861) (lf 7453115184498247565320) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 7231862351899992031258) (lf 6376054863) (lf 6376054863)) (lf 3539273))) (node (node (node (lf 4764852231) (lf 1134996725959720976) (lf 4764852231) (lf 4764852231)) (node (lf 11342749833) (lf 7822338305145354944536) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114897932) (lf 891789696731086860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177937) (lf 909834881834975282) (lf 16175177937) (lf 16175177937))) (node (node (lf 96216999387275) (lf 774711505823563816) (lf 96216999387275) (lf 96216999387275)) (node (lf 32439284441139) (lf 88520081686540) (lf 32439284441139) (lf 32439284441139)) (node (lf 981901281160872082) (lf 8707556835206096961550) (lf 981901281160872082) (lf 981901281160872082)) (lf 14093889002893308837950)) (node (node (lf 1253401) (lf 927841589735833654) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 882796795087323174) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 945864778902454292) (lf 16711885001) (lf 16711885001)) (lf 3408159)) (node (node (lf 122606218076303) (lf 1135043456478969976) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 738665108095533064) (lf 1630403) (lf 1630403)) (node (lf 9371950412022486253726) (lf 1107970178647736346) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 954852741401444376) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 7600842270470639566876) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 7453223273088327909388) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 8707755023276515573828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072136) (lf 819749701120606252) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 909815644944941070) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 882783596854001678) (lf 1761367) (lf 1761367)) (lf 2105593)) (node (node (lf 7969822190145161576584) (lf 981891933633462330) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 111061479538738) (lf 16980091067) (lf 16980091067)) (node (lf 14698569931) (lf 6125057705276382412822) (lf 14698569931) (lf 14698569931)) (lf 3244331)) (node (node (lf 1319071) (lf 6715317483540607893520) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 7305604282303086018568) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 7231871364596804927524) (lf 1597603) (lf 1597603)) (lf 3309933))) (node (node (node (lf 42333143965709) (lf 837759151358033948) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 7527109346167288709164) (lf 4228243495) (lf 4228243495)) (node (lf 14966972559) (lf 1107962482066341900) (lf 14966972559) (lf 14966972559)) (node (lf 13872528070710259286072) (lf 9076861049233799479378) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14161240211) (lf 819750800632234030) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 747686058896179222) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 9076707889463073259534) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 963882481382768716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 945864778902454305) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 909809593067388950) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 1368103) (lf 6641602564839673528336) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 8707610875103090622472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 9076680879959936892964) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)))) (node (node (node (node (lf 11074084997) (lf 878297594512916496) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 7896134284241535614992) (lf 101716168335525) (lf 101716168335525)) (node (lf 927853687049044106) (lf 5682236762817187397644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17047617742) (lf 9076680881059448520742) (lf 17047617742) (lf 17047617742))) (node (node (lf 7527046286980976582788) (lf 900809546275553310) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 882794046778015752) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 6124994650483552600078) (lf 14027399313) (lf 14027399313)) (lf 1711438235534327868)) (node (node (lf 10256632915856673923078) (lf 954862087988478004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416622761) (lf 90170758414372) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 891803990382395412) (lf 8120901717) (lf 8120901717)) (lf 3522841)) (node (node (lf 1302559) (lf 1080981571400237142) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 5534662808028219293704) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 8707601877799440515098) (lf 6375989279) (lf 6375989279)) (lf 3293515))) (node (node (node (lf 1122313) (lf 774708756306296856) (lf 1122313) (lf 1122313)) (node (lf 3959808045) (lf 7526983236581629083676) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849485) (lf 1107962482066096140) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177905) (lf 909835981346619442) (lf 16175177905) (lf 16175177905))) (node (node (lf 113811198828687) (lf 837761900606865448) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 945844441829752844) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 7231862345302922264590) (lf 51132995625029) (lf 51132995625029)) (lf 2089183)) (node (node (lf 48929945346057) (lf 981884785264377910) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 891803994342080550) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1062960569982205972) (lf 1794139) (lf 1794139)) (lf 3522847)) (node (node (lf 122608365592727) (lf 5829855753602429288464) (lf 122608365592727) (lf 122608365592727)) (node (lf 46734412161093) (lf 909801896485748744) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 8707745992987516633114) (lf 1827025) (lf 1827025)) (lf 3391835))) (node (node (node (lf 900803498022609028) (lf 981891931351760920) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460010125) (lf 9298077833243826683932) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 747674507313201164) (lf 14027448519) (lf 14027448519)) (node (lf 69826975031351) (lf 9076707919149887209540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697059469) (lf 918841537910636588) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 88521021014036) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 1062927584633176078) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 50029859676187) (lf 918844286085726280) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 135250735710258) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 7748371183765775745046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359023)) (node (node (lf 1351843) (lf 7895909104260166680592) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 6125057697579801018376) (lf 5839118407) (lf 5839118407)) (node (lf 581671) (lf 8707610890496253411364) (lf 581671) (lf 581671)) (lf 3408241))) (node (node (node (lf 1207006483456327693) (lf 927831143905607708) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 97318524477583) (lf 7896134299634698403884) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 9076680866765797359628) (lf 5436465225) (lf 5436465225)) (lf 16712130777)) (node (node (lf 46732801187861) (lf 927837191689322542) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 909815645481811990) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164759) (lf 747680004065902612) (lf 135804116164759) (lf 135804116164759)) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 1117004868713644108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1062958374515998790) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7305793441184017317910) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 2751782919) (lf 7527046280379342618640) (lf 2751782919) (lf 2751782919)) (node (lf 14027399367) (lf 909801896485994504) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441600868396) (lf 9076689887159191650340) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3416479))))) (node (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 9150359758868735950864) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 7453367386077380771848) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 9076743930354720194596) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112709673787525) (lf 1080953531236483100) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745419407) (lf 141298384551969) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 7748542315054057996300) (lf 7583965257) (lf 7583965257)) (lf 17114833083)) (node (node (lf 1237015) (lf 981891932828155950) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 747686059164614682) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 1107967979624251412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490065)) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 1062964969438281810) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 7748524306153106620438) (lf 16980353181) (lf 16980353181)) (lf 3260741))) (node (node (node (lf 882795696314450053) (lf 918823943845543952) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335497) (lf 6346391613663047041048) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 7748272099076415275020) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 7748542329347709157414) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 963877533244899358) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 1107974028146950152) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 7748308128972945932302) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2072765)) (node (node (lf 100615985504407) (lf 1080962877555081268) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 909817295487451172) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 108856349179924) (lf 14564384981) (lf 14564384981)) (lf 3375389)) (node (node (lf 86441664369572614550798358) (lf 1144031966183538774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 7305550239107557474312) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7453232287984164061210) (lf 14967070879) (lf 14967070879)) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 819744752580083736) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703013) (lf 6862963500321660567580) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 6125012663782550487052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16913465556) (lf 1062960569982206002) (lf 16913465556) (lf 16913465556))) (node (node (lf 927837191354310794) (lf 981877088682983464) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339638464533) (lf 725162012908371982) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368595) (lf 9076536752677232869390) (lf 14564368595) (lf 14564368595)) (lf 140204310257855)) (node (node (lf 84628054252200188107210760) (lf 1144021519950659638) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 945847192018108454) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955624935450) (lf 693636809342795798) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326245)) (node (node (lf 8191210140627843104910) (lf 7895891089861657165840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 6124994647185017716744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 9076689881661633511450) (lf 1810593) (lf 1810593)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 734173611149213724) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877965025444) (lf 7600833264370896437278) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813078204559) (lf 8707610877302113878028) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 9076707920249398837318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559501) (lf 981879287706239020) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 107762944606228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 8707745986390446866446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 1270064576834289691) (lf 1080973872671359048) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 1062957271447273505) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 7305658333195195957270) (lf 6241869853) (lf 6241869853)) (lf 3326259)) (node (node (lf 160532187643941) (lf 7600770206279531741200) (lf 160532187643941) (lf 160532187643941)) (node (lf 963883583378350274) (lf 7748371176069194350600) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16644964552) (lf 945846087204618276) (lf 16644964552) (lf 16644964552)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 100067236438178) (lf 7600842263873569800208) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663051) (lf 8707754990291166740488) (lf 1663051) (lf 1663051)) (node (lf 131957301805228) (lf 945847186716246054) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 112711552835717) (lf 756694358199435294) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 74775447896072) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 9076861010750892507148) (lf 14027448521) (lf 14027448521)) (lf 17047716026)) (node (node (lf 30238247673863) (lf 1135014320159031342) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639541) (lf 909815645750247450) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1062934181702746132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326229)) (node (node (lf 121506572230797) (lf 963886879429279828) (lf 121506572230797) (lf 121506572230797)) (node (lf 499769) (lf 6124949611188743929864) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 9076743922658138800150) (lf 6376087631) (lf 6376087631)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 981874338628845584) (lf 4764803079) (lf 4764803079)) (node (lf 11879653541) (lf 8043492068447412797464) (lf 11879653541) (lf 11879653541)) (node (lf 59928551710733) (lf 747674506507747340) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200477232) (lf 9076743931454231822374) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 43433863536647) (lf 1116982328389730334) (lf 43433863536647) (lf 43433863536647)) (node (lf 11879653521) (lf 725162012774154252) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 7231817309306648477710) (lf 120410953392339) (lf 120410953392339)) (lf 16980484285)) (node (node (lf 963857191877664914) (lf 837769597188259894) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3959840795) (lf 91270270042150) (lf 3959840795) (lf 3959840795)) (node (lf 14564368585) (lf 909834881834975252) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 105014032031895) (lf 1144034163059310682) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105521) (lf 9076437670186895654920) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 891797393312727066) (lf 17114587343) (lf 17114587343)) (lf 3277139))) (node (node (node (lf 9740205152083657170950) (lf 918823944382414872) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4094009357) (lf 7895981168451274506268) (lf 4094009357) (lf 4094009357)) (node (lf 8707854107422429315212) (lf 6125057699778824273932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138555109834932) (lf 1108015258624950322) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 82208726765350394861289480) (lf 1144006675268616232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 88520215904270) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564368581) (lf 7748380186566983991310) (lf 14564368581) (lf 14564368581)) (lf 1056881)) (node (node (lf 119309428007063) (lf 963872585778118714) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107381) (lf 1107976778603741222) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 7748326147769501958166) (lf 14967070931) (lf 14967070931)) (lf 3522857)) (node (node (lf 270365) (lf 6346382602065745772560) (lf 270365) (lf 270365)) (node (lf 954875284410613892) (lf 9076473698983914684424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105553) (lf 8707809043382299934746) (lf 2105553) (lf 2105553)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 878297595318222876) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 8043735266125826129950) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 909804095509250060) (lf 14966972615) (lf 14966972615)) (node (lf 1144050661371592886) (lf 8707809069770579001418) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252833928) (lf 1135001675037114412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 135250735710228) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 8707754993589701623822) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 120409073885339) (lf 927853684363739212) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 909835987185123398) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9076545764274534137878) (lf 8389369933) (lf 8389369933)) (lf 3391803)) (node (node (lf 774711505958748292) (lf 6420223621556246741008) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 7305658325498614562824) (lf 1646665) (lf 1646665)) (node (lf 136355549610152) (lf 7453367401470543560740) (lf 136355549610152) (lf 136355549610152)) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 756694357259911184) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 7896125277042280857616) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 9076707886164538376200) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114734767) (lf 7453367402570055188518) (lf 17114734767) (lf 17114734767))) (node (node (lf 7527046280383705464964) (lf 819744752982736926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 747686057956655112) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 909805195020632078) (lf 16174948557) (lf 16174948557)) (lf 2072701)) (node (node (lf 47830836371463) (lf 900818892459933748) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639145) (lf 1107974029354909722) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 1062939679260966932) (lf 8120901719) (lf 8120901719)) (lf 3408153)) (node (node (lf 990895282853224602) (lf 981902377450422358) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 8707493781512778776584) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 7305649328194964455450) (lf 8523604055) (lf 8523604055)) (lf 3162443))) (node (node (node (lf 2617434119) (lf 734172511369134104) (lf 2617434119) (lf 2617434119)) (node (lf 11879653513) (lf 7896134288639582126104) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 909804095509004300) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177905) (lf 945863679390810162) (lf 16175177905) (lf 16175177905))) (node (node (lf 96217938927759) (lf 783718705078321192) (lf 96217938927759) (lf 96217938927759)) (node (lf 168228903354419) (lf 882794047046451212) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380672499858) (lf 9076491716680959082510) (lf 981902380672499858) (lf 981902380672499858)) (lf 2089207)) (node (node (lf 13745439023113) (lf 954863187500105782) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222637210) (lf 1157532867514368038) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 1062958370958917652) (lf 14564270233) (lf 14564270233)) (lf 3440927)) (node (node (lf 122608365592731) (lf 1144050655733727352) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663171) (lf 747672307484491784) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 7305793443383040573466) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424597))) (node (node (node (lf 110512261177481) (lf 963859940656201752) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 7527172387765978988572) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423588720623630) (lf 7748371178268217606156) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528440148023) (lf 9076689904751377694788) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 837764099630121004) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 945844441963970574) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 891790796242960398) (lf 48934106488855) (lf 48934106488855)) (lf 2105585)) (node (node (lf 972878685320454280) (lf 1116994973108994106) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 115459526115378) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 7231862349700968775702) (lf 120410684874907) (lf 120410684874907)) (lf 3260715)) (node (node (lf 1319069) (lf 7379400270195359711248) (lf 1319069) (lf 1319069)) (node (lf 43435608825863) (lf 7453178234893030866952) (lf 43435608825863) (lf 43435608825863)) (node (lf 1589410) (lf 7305658340891777351716) (lf 1589410) (lf 1589410)) (lf 3342701))) (node (node (node (lf 42334217707533) (lf 878304192388087836) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 7527172396562072010796) (lf 3154436111) (lf 3154436111)) (node (lf 8191291231262545068174) (lf 7305793435686459179020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1693423836756377656)) (node (node (lf 29139004497941) (lf 837765199141748782) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552431766) (lf 88520752775190) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631447) (lf 8707809036785230168078) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 8043618172539944263826) (lf 963882483530252364) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341855) (lf 945864784204152902) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 945838390623223830) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 30239724216359) (lf 6715389541134645952528) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 9076545756577952743432) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129722466349) (lf 7453376408669798318116) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)))) (node (node (node (node (lf 13221568645) (lf 810737552788455440) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 6346382606463792283672) (lf 92919941079177) (lf 92919941079177)) (node (lf 981896882577490058) (lf 6051171644292049518604) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17047617710) (lf 7453376409769309945894) (lf 17047617710) (lf 17047617710))) (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 891801246032773128) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 675618012786769934) (lf 16174948497) (lf 16174948497)) (lf 14020102025498287898684)) (node (node (lf 10256777031044749778950) (lf 954870335466537012) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622745) (lf 882795697723179044) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 909818389160312852) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 17044242358287) (lf 1117010366271782998) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 6051171642093026263048) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 9076536759274302636058) (lf 8523603999) (lf 8523603999)) (lf 3342667))) (node (node (node (lf 13745036271623) (lf 878296495538143256) (lf 13745036271623) (lf 13745036271623)) (node (lf 19998818348) (lf 7600770212876601507868) (lf 19998818348) (lf 19998818348)) (node (lf 130305886871693) (lf 675616913275142156) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980582613) (lf 945864778902454322) (lf 16980582613) (lf 16980582613))) (node (node (lf 783713206245908618) (lf 900812295390167080) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579237) (lf 1157540562351046668) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 7305649321597894688782) (lf 46734814781461) (lf 46734814781461)) (lf 2089151)) (node (node (lf 48929945329673) (lf 1080963977066709046) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 1157533967026012198) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 1107996566926999572) (lf 51133398278219) (lf 51133398278219)) (lf 3178789)) (node (node (lf 122608365592719) (lf 6346364587667236257808) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463857270853) (lf 945830694041583624) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 9076680874462378754074) (lf 2105567) (lf 2105567)) (lf 3539291))) (node (node (node (lf 900812294115631236) (lf 1080953530968047640) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304812884133) (lf 7896134290838605381660) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 7231871351402665394188) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986667575) (lf 8707809066472044118084) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059465) (lf 927836092177694764) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258007) (lf 91262015512596) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1107963581577969678) (lf 65426781003799) (lf 65426781003799)) (lf 3252619)) (node (node (lf 50031738724379) (lf 918844288233209928) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 891820489163980868) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 8707601875600417259542) (lf 1810525) (lf 1810525)) (lf 3162419)) (node (node (lf 1368227) (lf 9150287701274697891856) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 738665109035188232) (lf 5302181895) (lf 5302181895)) (node (lf 16712081609) (lf 9076545771971115532324) (lf 16712081609) (lf 16712081609)) (lf 3457393))) (node (node (node (lf 1207006484530069517) (lf 954852741669879836) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702695) (lf 9298113888429124780108) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 7453376395475658784780) (lf 7583965263) (lf 7583965263)) (lf 16712130745)) (node (node (lf 1243022086335823893) (lf 954870335063883822) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1107989974220062870) (lf 1062938032812687382) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 82466727706644) (lf 122609976533143) (lf 122609976533143)) (lf 3375377)) (node (node (lf 1286173) (lf 1135019267223158860) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 945866983227408458) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 7748515298953851863062) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 3691372583) (lf 7600833256674315042832) (lf 3691372583) (lf 3691372583)) (node (lf 14564270279) (lf 945830694041829384) (lf 14564270279) (lf 14564270279)) (node (lf 1639371844329504812) (lf 7748542328248197529636) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3441021))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 819750800968704162) (lf 9371720687753653223440) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14027399305) (lf 8707745983091911983112) (lf 14027399305) (lf 14027399305)) (node (lf 139104127393965) (lf 882796790993535014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293082253) (lf 1116982328255512604) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226767) (lf 725156514947497992) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 8707773006888699510796) (lf 5436416017) (lf 5436416017)) (lf 16980336827)) (node (node (lf 17044108140551) (lf 1080959579020197934) (lf 17044108140551) (lf 17044108140551)) (node (lf 8120639543) (lf 88521021210650) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 747682203089190932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178773)) (node (node (lf 85837127663781805736280076) (lf 1117005968225271886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 1108000967859552338) (lf 17114325167) (lf 17114325167)) (node (lf 9298154428528259072156) (lf 8707754997987748134934) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 1006706695) (lf 1006706695)) (node (lf 12416524455) (lf 6641539518842936737816) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710789) (lf 8707502790911056789516) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706640) (lf 8707773021182350671910) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 43432789811215) (lf 981874339568369694) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 725157614727577612) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 9076473702282449567758) (lf 185823237144659) (lf 185823237144659)) (lf 16980484285)) (node (node (lf 118208171548823) (lf 1116991674574110772) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 1157536165915082788) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 111055640870932) (lf 14564384969) (lf 14564384969)) (lf 3391773)) (node (node (lf 86441664369572614550798350) (lf 1080983768276009050) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 7453124191697502322696) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 7748380193164053757978) (lf 14967038159) (lf 14967038159)) (lf 3539279))) (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702989) (lf 7379472334386467536924) (lf 3288702989) (lf 3288702989)) (node (lf 8117504253868195217548) (lf 7305604284502109274124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16913465524) (lf 1107996566926999602) (lf 16913465524) (lf 16913465524))) (node (node (lf 9346855575561) (lf 1080956280485314600) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608782372) (lf 725164211931660302) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 121510330785989) (lf 7231871352502177021966) (lf 121510330785989) (lf 121510330785989)) (lf 1056895)) (node (node (lf 84628054252200188107194376) (lf 900822190994817082) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 945847189870624806) (lf 4094009373) (lf 4094009373)) (node (lf 14832853203) (lf 7231817313704694988822) (lf 14832853203) (lf 14832853203)) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 8043465042451602014224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 675614714251886600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777873) (lf 7748542322750639390746) (lf 1777873) (lf 1777873)) (lf 3473761))) (node (node (node (lf 13624254603) (lf 878288799225069596) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 7600977379558972555294) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 9076545758776975998988) (lf 14966972619) (lf 14966972619)) (node (lf 139654621749462) (lf 8707809067571555745862) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674566190327676371080) (lf 981891932693938220) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 108862456250388) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 9076680867865308987406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3350935)) (node (node (lf 102815008792731) (lf 1117002669690388552) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 1062957275004371012) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 7453232285785140805654) (lf 6241820749) (lf 6241820749)) (lf 3391797)) (node (node (lf 160532187676709) (lf 7895918111459421437968) (lf 160532187676709) (lf 160532187676709)) (node (lf 113263121064130) (lf 8707601867903835865096) (lf 113263121064130) (lf 113263121064130)) (node (lf 16644964520) (lf 1062939679261081636) (lf 16644964520) (lf 16644964520)) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 734170311808974864) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 7527091316375616405520) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9076689871766028861448) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371571884) (lf 1062940778772709414) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 112711552966797) (lf 774708756708950046) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719401) (lf 725162012505718792) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 747675606019375118) (lf 16174948559) (lf 16174948559)) (lf 139654889947322)) (node (node (lf 47830433718279) (lf 1144009973803499566) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825541145) (lf 945844442769276954) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 747687700647411732) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 121508719730843) (lf 963886881576763476) (lf 121508719730843) (lf 121508719730843)) (node (lf 499761) (lf 630578717978099720) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 9076861016248450646038) (lf 8523604059) (lf 8523604059)) (lf 3424585))) (node (node (node (lf 1543626759) (lf 1080953530431176720) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 7527046284777389129752) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 76969169551372) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132188794928) (lf 9076861025044543668262) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863667727) (lf 1134996726899245086) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 725164211797442572) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739748034) (lf 7305604285601620901902) (lf 981902380739748034) (lf 981902380739748034)) (lf 1720445434923499582)) (node (node (lf 963870386017198226) (lf 900819991971561526) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11584834534455804051482) (lf 91268122558502) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 1062957271447273492) (lf 16711885013) (lf 16711885013)) (lf 3522845)) (node (node (lf 122606218076311) (lf 1117024659922944112) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 675614712372822024) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 909811792090644506) (lf 14966972575) (lf 14966972575)) (lf 3293523))) (node (node (node (lf 92918464454789) (lf 918841536568459288) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315365933) (lf 9371720694350722990108) (lf 7315365933) (lf 7315365933)) (node (lf 8707854109071898083468) (lf 7231862344203410636812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 7453376426261984362564) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 783720904101576748) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 882794047180668942) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 8707610878401625505806) (lf 14832804037) (lf 14832804037)) (lf 2105599)) (node (node (lf 828750302635278472) (lf 963877535123947578) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 107762944606258) (lf 12685107373) (lf 12685107373)) (node (lf 14967070923) (lf 8707556839604143472662) (lf 14967070923) (lf 14967070923)) (lf 3162411)) (node (node (lf 270361) (lf 6420169578360718196752) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 6051225685288554807304) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 9076743924857162055706) (lf 1712289) (lf 1712289)) (lf 3178861))) (node (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8043744273325080887326) (lf 3288719399) (lf 3288719399)) (node (lf 122609439662223) (lf 945832893065084940) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654554370230) (lf 9076743951245441122378) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10403111059) (lf 1144008874291871788) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 725164212468531222) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 9076689875064563744782) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 120409073901723) (lf 927853686511222860) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 909835985037639750) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 882787994900512790) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 810740302977712260) (lf 7527028265980833103888) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 40136939708425) (lf 7453232278088559411208) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7748515306650433257508) (lf 1941613) (lf 1941613)) (lf 3506553)))) (node (node (node (node (lf 873787397950750852) (lf 774708755769425936) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10920724719606218145800) (lf 9150503874056812068880) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 8707809033486695284744) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174932143) (lf 7748515307749944885286) (lf 16174932143) (lf 16174932143))) (node (node (lf 7527046286980976582794) (lf 837759151492251678) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 1157516372826439688) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 945833992576466958) (lf 14027432081) (lf 14027432081)) (lf 1711438235534458972)) (node (node (lf 47832447049751) (lf 918833290969448500) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 747687708901818404) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 91262820859924) (lf 5973401625) (lf 5973401625)) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 981902379597906006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 9076428662987640897544) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 7453223280784909303834) (lf 6376054815) (lf 6376054815)) (lf 3244363))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 4764917767) (lf 4764917767)) (node (lf 12416524425) (lf 8043744270026546003992) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 945832893064839180) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974481) (lf 1062957271447273522) (lf 1974481) (lf 1974481))) (node (node (lf 113810124972175) (lf 810740302842593320) (lf 113810124972175) (lf 113810124972175)) (node (lf 168229171789875) (lf 891801246301208588) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (lf 17114783967)) (node (node (lf 31337759301653) (lf 963870386754863158) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 891803990382395425) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1107994367903711252) (lf 16711884953) (lf 16711884953)) (lf 3473695)) (node (node (lf 105014031999119) (lf 1144052854756982908) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 74770146295816) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 7453367395972985421850) (lf 1827037) (lf 1827037)) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 963877532842246168) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577765) (lf 7600977378459460927516) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322848423588720590862) (lf 8707601870102859120652) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8523800663) (lf 7748542345840383574084) (lf 8523800663) (lf 8523800663))) (node (node (lf 79724190736521) (lf 900814494413422636) (lf 79724190736521) (lf 79724190736521)) (node (lf 65425170161715) (lf 1062938032275816462) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426915254295) (lf 909805195020877838) (lf 65426915254295) (lf 65426915254295)) (lf 3162371)) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 129753177489458) (lf 12685058205) (lf 12685058205)) (node (lf 14698569883) (lf 7305649325995941199894) (lf 14698569883) (lf 14698569883)) (lf 3309867)) (node (node (lf 1319065) (lf 7526974222785304559632) (lf 1319065) (lf 1319065)) (node (lf 5839069255) (lf 8707556831907562078216) (lf 5839069255) (lf 5839069255)) (node (lf 974919) (lf 7453232293481722200100) (lf 974919) (lf 974919)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 900809546141335580) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243471) (lf 7600977387255553949740) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 7453367388276404027404) (lf 1712209) (lf 1712209)) (lf 2040055)) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 882794047717539862) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116164807) (lf 9076743918260092289038) (lf 135804116164807) (lf 135804116164807)) (lf 3244301)) (node (node (lf 8043618172539944263818) (lf 981896879892283468) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 945864782056669254) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1062931982679687190) (lf 16980353243) (lf 16980353243)) (lf 3473729)) (node (node (lf 3154452519) (lf 6862963493724590800912) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 882780298319118344) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 7748524313849688014884) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)))) (node (node (node (node (lf 11074117765) (lf 819744752043212816) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 7526974227183351070744) (lf 11342766245) (lf 11342766245)) (node (lf 981897982089117834) (lf 6124958620587021942796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16107815086) (lf 7748524314949199642662) (lf 16107815086) (lf 16107815086))) (node (node (lf 17043571204103) (lf 927831144039825438) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702701) (lf 1157533965012746248) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 7231799294908138962958) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 14020102025498287898684)) (node (node (lf 10256777044238889312262) (lf 963869287243235380) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 1157532867380150308) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 945847186716147732) (lf 8120901705) (lf 8120901705)) (lf 3277083)) (node (node (lf 34636696838159) (lf 1117010368419266646) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 6124958618387998687240) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 747682203894595610) (lf 14967070935) (lf 14967070935)) (lf 3457357))) (node (node (node (lf 40133315338247) (lf 783715955561054232) (lf 40133315338247) (lf 40133315338247)) (node (lf 19998916652) (lf 7895918118056491204636) (lf 19998916652) (lf 19998916652)) (node (lf 130306155323533) (lf 7305586270103599759372) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980582581) (lf 1062958370958917682) (lf 16980582581) (lf 16980582581))) (node (node (lf 927828394321764490) (lf 918826693899681832) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638579221) (lf 1062938032141598732) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200349672429731860) (lf 7453223274187839537166) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 17114587327)) (node (node (lf 48932092846101) (lf 1116992774085738550) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 909818394999078950) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905995) (lf 1108000964973576212) (lf 52232909905995) (lf 52232909905995)) (lf 3227941)) (node (node (lf 7010483411371519295630) (lf 6420151563962208682000) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178125984563269) (lf 1062924286098046984) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 7453376403172240179226) (lf 1826977) (lf 1826977)) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 1116982327987077144) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 9298113862040845713436) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448463) (lf 7305658327697637818380) (lf 14027448463) (lf 14027448463)) (node (lf 140204444672215) (lf 9076861041537218084932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114910844559503) (lf 954857689941966892) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161703) (lf 91270269943828) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 7305793436785970806798) (lf 65427317907479) (lf 65427317907479)) (lf 3260675)) (node (node (lf 50031738740763) (lf 954873083104755784) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 1157533969039278148) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 9076536757075279380502) (lf 6241869909) (lf 6241869909)) (lf 3227955)) (node (node (lf 1351717) (lf 9371648630159615164432) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 7231862342004387381256) (lf 5839052807) (lf 5839052807)) (node (lf 16712081577) (lf 882795691481907236) (lf 16712081577) (lf 16712081577)) (lf 3482023))) (node (node (node (lf 1207006484530167821) (lf 963859940924637212) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702671) (lf 88520082333708) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 7748524300655548481548) (lf 5436465169) (lf 5436465169)) (lf 2040025)) (node (node (lf 1243039678521868309) (lf 963865988708352046) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1515577) (lf 1107967979624341526) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 891795194289242132) (lf 135804653068439) (lf 135804653068439)) (lf 3408145)) (node (node (lf 15944730714125) (lf 1144026466477916236) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 1062960573539254346) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8707745990788493377558) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 3154436103) (lf 7822194185559232315408) (lf 3154436103) (lf 3154436103)) (node (lf 13490512009) (lf 1062924286098292744) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399271468) (lf 8707773020082839044132) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473789))))) (node (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 95668787273890) (lf 7379481334988652527632) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270217) (lf 7453376393276635529224) (lf 14564270217) (lf 14564270217)) (node (lf 138554573168844) (lf 891803990382493734) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 112710479126669) (lf 1134996726765027356) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780697969049742) (lf 630578723279699976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 8707809035685718540300) (lf 7583965201) (lf 7583965201)) (lf 17114554555)) (node (node (lf 30238650343447) (lf 1080971124630487086) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639465) (lf 882794047985975322) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 891797393312530452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 1135020366734786638) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 630578715964833800) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 9076689879462610255894) (lf 1826911) (lf 1826911)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 963859940119330832) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 7600770210677578252312) (lf 11342766217) (lf 11342766217)) (node (lf 42336231399437) (lf 9076437672385918910476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706608) (lf 9076707902657212792870) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 43433863553039) (lf 981891931754414110) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 88520081440780) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 6051225688587089690638) (lf 185823505580115) (lf 185823505580115)) (lf 16980353213)) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124083) (lf 945846092506480676) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 129749620244500) (lf 16711885015) (lf 16711885015)) (lf 3440925)) (node (node (lf 86441664369572614550765582) (lf 1117012565295038554) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 7748272096877392019464) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 8707610884998695272474) (lf 17114587351) (lf 17114587351)) (lf 3162451))) (node (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020201997) (lf 7527046286976412385308) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 7748326142271943819276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16644735156) (lf 1062964968028782642) (lf 16644735156) (lf 16644735156))) (node (node (lf 26939175854093) (lf 1116985077504344104) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 738678859104550926) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 7305658328797149446158) (lf 14832804051) (lf 14832804051)) (lf 1056893)) (node (node (lf 101715094462601) (lf 918836589504331834) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1157540564095877158) (lf 8389107757) (lf 8389107757)) (node (lf 14832853195) (lf 7305604289999667413014) (lf 14832853195) (lf 14832853195)) (lf 3309863)) (node (node (lf 1318945) (lf 5829873768000938803216) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 7305586267904576503816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105561) (lf 8707773014585280905242) (lf 2105561) (lf 2105561)) (lf 3490145))) (node (node (node (lf 10403045515) (lf 756694358065217564) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025420) (lf 7822338308443889827870) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609439694991) (lf 882782497342373900) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654621749430) (lf 9076743949046417866822) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 111061479538708) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 7453376396575170412558) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 120407194837147) (lf 1135017068199903304) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 1062957272856887364) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 7748380190965030502422) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661167575234) (lf 9076536749378697986056) (lf 117661167575234) (lf 117661167575234)) (node (lf 16107765928) (lf 1107975676205875236) (lf 16107765928) (lf 16107765928)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 7527172381168909221904) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 7748542312855034740744) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135039063399170220) (lf 1107976775717503014) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 6346382602072256233604) (lf 783715955963707422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719377) (lf 725164211529007112) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 78068681179150) (lf 14027448465) (lf 14027448465)) (lf 16913219770)) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 1157540563290570778) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 90163309215764) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 121508719730829) (lf 981901280086278228) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788214909369626001440) (lf 7305541231908302716936) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 6125057707475405668378) (lf 6376087583) (lf 6376087583)) (lf 3457353))) (node (node (node (lf 2617368583) (lf 1116982327450206224) (lf 2617368583) (lf 2617368583)) (node (lf 12416524453) (lf 8043555118842196099096) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 882782497342128140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974509) (lf 891820483057057842) (lf 1974509) (lf 1974509))) (node (node (lf 9961593105864873598982) (lf 1144003926154002462) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686353) (lf 747686058225090572) (lf 16174686353) (lf 16174686353)) (node (lf 963886882651390098) (lf 7453178238191565750286) (lf 963886882651390098) (lf 963886882651390098)) (lf 1720445434923302974)) (node (node (lf 963870386419851410) (lf 918834390481076278) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107355) (lf 882796797234806822) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 909835981346619412) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 105014032031887) (lf 1135039058432458864) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 693629111150739464) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 1062934181702942746) (lf 17114587295) (lf 17114587295)) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 927831143637172248) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 7527055294175667142684) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 7305649320498383061004) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 7748524331441874059332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 810742501865848876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 891801246435426318) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679573217476) (lf 9076545759876487626766) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105597)) (node (node (lf 972878685320454294) (lf 981886984287633466) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 108862456250418) (lf 12685107357) (lf 12685107357)) (node (lf 14967070875) (lf 9076491721079005593622) (lf 14967070875) (lf 14967070875)) (lf 3195179)) (node (node (lf 270353) (lf 6641530507245635469328) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 6125012661583527231496) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 9076861018447473901594) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 819744752848519196) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719375) (lf 7527055302971760164908) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 1062926485121548300) (lf 13893165199) (lf 13893165199)) (node (lf 2039929) (lf 9076861044835752968266) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 738678859641421846) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 7748542316153569624078) (lf 135804250415255) (lf 135804250415255)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 954875284275494988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 1157536168196784198) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 891795194289471510) (lf 8389369885) (lf 8389369885)) (lf 3375425)) (node (node (lf 810742502000967812) (lf 6420241635954756255760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 7748380183268449107976) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 8707745998485074772004) (lf 68727060930637) (lf 68727060930637)) (lf 3539321)))) (node (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 9371864802941729341456) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 5534662810227242549260) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114456239) (lf 8707745999584586399782) (lf 17114456239) (lf 17114456239))) (node (node (lf 7527046286980775231620) (lf 878304192522305566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 88519813251080) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 5682272792713718054926) (lf 16174948553) (lf 16174948553)) (lf 1711438235534458940)) (node (node (lf 47832446984199) (lf 927840490224205876) (lf 47832446984199) (lf 47832446984199)) (node (lf 16711622839) (lf 1157516374705487908) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 882796790993436692) (lf 5973385289) (lf 5973385289)) (lf 3490073)) (node (node (lf 990895282853224588) (lf 1080981569252753494) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 639585915219591176) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 7748371185964799000602) (lf 8523604047) (lf 8523604047)) (lf 3260747))) (node (node (node (lf 4765048839) (lf 756694357796782104) (lf 4765048839) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 1062926485121302540) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974449) (lf 1107993268392067122) (lf 1974449) (lf 1974449))) (node (node (lf 113811198713999) (lf 819747502097350696) (lf 113811198713999) (lf 113811198713999)) (node (lf 168229171806259) (lf 909815644810723340) (lf 168229171806259) (lf 168229171806259)) (node (lf 48933972369477) (lf 738668407570071566) (lf 48933972369477) (lf 48933972369477)) (lf 17114783935)) (node (node (lf 48929945346069) (lf 963877534855512118) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124085) (lf 891803996489564198) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 945866977925742612) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3490079)) (node (node (lf 122606218043535) (lf 5756068777307456864272) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 891787497707831304) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 7748515301152875118618) (lf 1827033) (lf 1827033)) (lf 3359067))) (node (node (node (lf 756688309946753156) (lf 981874339165716504) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304007577741) (lf 7822338307344378200092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 9076536751577721241612) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 8707773037675025088580) (lf 8523800631) (lf 8523800631))) (node (node (lf 97316511015053) (lf 918828892922937388) (lf 97316511015053) (lf 97316511015053)) (node (lf 30239992635415) (lf 1107974028549603342) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 945833992576712718) (lf 65426781003847) (lf 65426781003847)) (lf 3195139)) (node (node (lf 32437673631771) (lf 1144016570873266234) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 135247849472033) (lf 16980091061) (lf 16980091061)) (node (lf 14698504347) (lf 7453223278585886048278) (lf 14698504347) (lf 14698504347)) (lf 3326251)) (node (node (lf 1319057) (lf 7600761199080276983824) (lf 1319057) (lf 1319057)) (node (lf 4899528711) (lf 9076491713382424199176) (lf 4899528711) (lf 4899528711)) (node (lf 974887) (lf 7748380198661611896868) (lf 974887) (lf 974887)) (lf 3375473))) (node (node (node (lf 1206988891270283277) (lf 918823944650850332) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11142112670088899641358) (lf 8043699245025388494892) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465229) (lf 8707745985290935238668) (lf 5436465229) (lf 5436465229)) (lf 16712130777)) (node (node (lf 46732801155093) (lf 918841538044854318) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287310998) (lf 891801246972297238) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 9076861011850404134926) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1157540566243360838) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1107967979624480790) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 3691323431) (lf 7379472327789397770256) (lf 3691323431) (lf 3691323431)) (node (lf 110514274869385) (lf 891787497708077064) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441600868428) (lf 8707755005684329529380) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391869)))) (node (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 7895909108658213191704) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 639588116256112652) (lf 1679437) (lf 1679437)) (node (lf 139654084542638) (lf 8707755006783841157158) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 25839664226311) (lf 954852741804097566) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702697) (lf 909815644542287880) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (lf 2072813)) (node (node (lf 10256777044239291965446) (lf 963877534721294388) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416524441) (lf 891802896977936420) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 1062940778772611092) (lf 5973286937) (lf 5973286937)) (lf 3293467)) (node (node (lf 52228882882575) (lf 1135024764781297750) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 639585917232857096) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 7231871359099246788634) (lf 14967070927) (lf 14967070927)) (lf 3359055))) (node (node (node (lf 40133852209159) (lf 878297595049787416) (lf 40133852209159) (lf 40133852209159)) (node (lf 19998916654) (lf 8043492070646436053020) (lf 19998916654) (lf 19998916654)) (node (lf 130305886822541) (lf 9076473701182937939980) (lf 130305886822541) (lf 130305886822541)) (node (lf 16711852213) (lf 1107994367903711282) (lf 16711852213) (lf 16711852213))) (node (node (lf 927837190414786698) (lf 954870334661230632) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538661834789) (lf 1107974028415385612) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544200349672429617172) (lf 7748371179367729233934) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 17114783967)) (node (node (lf 84628054144109948558278664) (lf 1135007172595253302) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094074925) (lf 1157536166049300518) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 1108015258624950292) (lf 50033349713947) (lf 50033349713947)) (lf 3260709)) (node (node (lf 8191075032088930599054) (lf 7526956208386795044880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 178126521434181) (lf 1107960283042840584) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 7748524308352129875994) (lf 1810649) (lf 1810649)) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 1134996726496591896) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130304812884109) (lf 6420241643651337650206) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 7453232280287582666764) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672183) (lf 7748542346939895201862) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316510998665) (lf 954870334929666092) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 91268122460180) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 7453367389375915655182) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 1270046982769180699) (lf 963880282359513160) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9298010295745849426076) (lf 909834887673495620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 747680004871340054) (lf 6241869901) (lf 6241869901)) (lf 3277107)) (node (node (lf 29140078370853) (lf 6346391609265000529936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419398) (lf 7305649318299359805448) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16174882985) (lf 891802890870865956) (lf 16174882985) (lf 16174882985)) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 981874339434151964) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 88520216551438) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 8707754992490189996044) (lf 5436448841) (lf 5436448841)) (lf 2039993)) (node (node (lf 1243039680132481045) (lf 963877534318641198) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825655861) (lf 1107967980363235350) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 909809593067159572) (lf 135804116066455) (lf 135804116066455)) (lf 3440913)) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 1157554860163170378) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9076680872263355498518) (lf 16980353229) (lf 16980353229)) (lf 3195205)) (node (node (lf 3691307015) (lf 7895981161854204739600) (lf 3691307015) (lf 3691307015)) (node (lf 14027399365) (lf 1107960283043086344) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091597) (lf 9076707901557701165092) (lf 139104396091597) (lf 139104396091597)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1a073c1d701cd06460e98190832b074c0ca4419876610620e2c1d1038907060e881c0878b0ebc1e243cb875e0f2a257c3b5095d12b61da84ac9ce71b2c73943e787620f9a1f2c3b107c912c61da84b089670ed4259441d876610720a9c1d502a5053e0ea814e840f076c103441b8766106a104c1db041108160ed820483d707640f541e983b207a20f7c1d903dd06fe0e881be838707440e14f4383ae3de277cc3af1e8505a62bb81688ee70d6477c4749842a0e3c3b987e90e913e5e15b875f04791f2e349868e885310a43e54f958c46113c30e47cb88462b6c3bcc38f0b661f2c3bc476f8ede0e3a7c9c38f0ef61de276cc2b7047e1d7e76c875e9f2306a405e4f8f88de0fa27c6c06101aa024a7c5c68d0d2617e4311861a9f1303b40d48f289e8f035405d4a4380ce290a79fcf3f1e8d1d6640287589f0f0b3415b46dd8dba00027c2c0171eb11b5e36b80009f071b3c36685570d113e0629c8f7f864a3a7a746c0ed035204ba521c1a901852826521807113e91e465048a11015a278237cc19b005a02bc0008e8d0df11c660a283f30f221c627bec043052a01bc37f462d8d960a643164f7b8b4e14027bcc49b055e03a2782c4891e093dde24885730b9d18ae365862a9eeb075409281c4832f074c0cb4f73854e099a7b8c3490d353d0e00d8f429edf14942d2848b0b9d3db62ed85dd00b510c61dc847f08610fc628b83b907e13dae0e5834500de061a7b4c529029d3a8636986d11d411f7e118805a886f10dc03280908f231dec3c847038fbe1f2438147eb8536121c067470180c61faa34ec56f0e02293434e4f6789ee04aa7b2c1db0ba50fde1d8801b07ee0f1a7b1c2611ec307642e94f5f896a190a375c1cd061e148437581409ebb15bc1a4869d030629363ff872b8f921caa502c3b10ba51ce636786cd0d151bb6376873893bb29344ee807514092936038807314993d6e1d883f507911c5e1fb80588dd71c5c37587ed0ce53cde0338f369eb303b478647158fd21c527abc773071d3d5636686d31ea711bc30c4f1d8da63c7237fc1cd028a034c38a87e90dfd1d9e40287669ea3072c0ac858f1e9f3b9c0c24f4d8fda3d2e3e487169e9301a400a47018692061a374c6e90e011cbe402872e9d3b129474e82b2874f1b4436683a707320bcc17a84ff0cc907b60ec81ec9e8f1b4c36885cb0b8e10242f14f459e560ef27a1c403078d3d061e08f2b9e56078a79fc6d30da2089c2f24f3d8da61b4410e85e49e770ef479581e08e4b1c943fc87128fb71ba43ed47eb81e200523c7c7eb0fba1e3a3a5c6ed0e953ce636986d10bc53cde07680149e6b019400a4f338536121c3164f3186861a723fbc7f90fed3cbe1e08f2d8f0e1d0c0f24f2b8e821e163de878492871b344a089430ba53ca603381789e4f1b4c36786069e4b12a43d5c0010f561f5436e4f238da61b3430c47f1884e091c06289f88ddf1fc43774f2189ee0fa278fc6cd0b56173a787c4911e1d3c76366861a9db7122c00a8edb075e10223d8c0630125064e0e98192897f16cc3d884be9e3716cc75d88030f7d05a61aa81d302d2064a0bac1d302e93c661da850282eb15dc0ba4f179de61ac278ac1d3069e0dd41d64f13895e156273ac3a3072639d2788c29d04cd3c3e1e184089e1b018c00a41758b3e173a0b9c175001605ca785c2db05be31622ddc5bb0b7a0eb2784c3c30af21112783c5710ae60f2a782c41708e51dc63b8838e9e0711ac2e74f01801e01ac1f384729dff0ebc1e44ef39de60e3a77ec1d903b608da77dc2d71a411f9e031808e8f971bb43e546e78dce1f9a773c5b30e4a1fe43e0417f9dce05fa77cc1d30b0202340ca47b18f821fe43d847c78dd61f1c2d94ef78b6e11ca77ac38f1d763bce3b78803900a200a778c4170ab11c363f9870c9ddf08dc105c1db04151d963fc87648e371f8c38d4eed854a0d4c0f382609dd7020400a4ee986a60a941d6414d83aa05320dec1d103793b9e395838f0dd61dda772c2810d761882771c5a30ab13b8635d861a9dbf0cac7024edd86ea0cca76dc3b100293b663ea87529daf107c2084ed588223a26744823c82a3075429981509da707540a84ed1875e0052767c1d106f206f2766c4a71d97104c764c7510f513b1e3f186f89d8b0ec4230841c9d871acc33643e387620f8a760c62f1d7f1acc30c4ebd883e104a358c6c50b2e1ac275dc6c50d613ae63fc87249d6f1b2c3158eb5871e1f6c3ee87748faf1f5c3cfc8050f3d0fa61d883e89d671d343e6c7f10f991c3e3ea870e9d631b8411f4e9b84e608fa3abc0611d351b9637287568dc31d5436fc0010dc21b7a757c4151d1208fa756c53f0f2b3a3c20a46d98db200023a8c7e30f291b6e3a881e10db61cf23a1c6e50e853aae39d874c9d531df43d34e7d800239f40f247058fe21c12753c2b51d4b3a7425347ad8f7a1eb2751c7d50f553a861fa85e29d3f12a415b8e9d8f5a1ef43b04e9b803e005274cc17d02013a5e16c82b69d2b1d6c39dc7f10e751bce3f886f29d271f543af4e9188263a3e00087951d1b1f8c36c4e8b9d0a0ef2744c7550f331ef43cc4e87884a104a742c7930efb1fc43be4e8380c2035405f4e8183c639fe0008e7d8e761fc436a4e7b82fa01f273cc06100291e263f987889cef1f8c3a847458fe61d1273ac1db050d39ce24182990c55) (ReplayFast.packedGroup 6 0x40342524139928604e458b8b151fc6093c625902307ca0f9c22c846b200a409600f8eff078e148c2bc85cea0470fd4802cdd1084a3ebc6864fe3928604e48118dd1084a3f0c3c087a916620f9422784110f261e6c3e686e50f9614e42544b3187d63f8a0bac1e51d5608ea09cc249204604e41f283e71fa2113c22c846b02ea2cc411e8ed50eaa1d4c21287ad1d262ccc5978e05094a0ad416d84b50572358432484ed0d42173a598c32516622ccc5978e051b3e0b6c1588d611f9a13b40768c5b0b9e018c81241758492408c0ba823d1daa1d4c2128e93056e38120bac249204605d4598c249084a3f0c208901b0e7a1e043c981e503c20f043e68337097217ec2fe8e7308531a643fb87d882eb38147e08d168273092481183eb2036381409c874d0e7607941608d168273092481183eb07fa406c7028be916620fec1fc823d04760d9476f8d9f064e05d46b082db004e40147d486df0db21b7480082bb0e823f0c751813903c212a4146853d085105d61928e0502ea0ac40f287410f5a1b7c25480250a723e24662417581da2cbc59983b10ba600340ba84fb0b9e40962a483a682eb003449a83e908d605d2811c3f51d423df41f283e71fa200340038011089e11642358eff078e148c2bc841f0b9e3b540e981d116060c940b7494389b6135c326865b0caa250c6e98e07049240867e08d18a03f384480dc425077a405e7e187809fcb10947f18e850821250e26883e908de0f9c1fa83fd07d6250c7f2402382ee3b6c0c580229fcb2f646e88cb5004a3f8c7eac77d0001250e26883e908d6113c1f383f507f60fe44a187550ea61e143cc8e93082a10447ea85390a7e10ac7028c5b1ac2367c15b806301da0c941d34943849213441f4846f08d60f9c1d885ed047a250c80b85d300223f9480d8391072a1aec80ec26311d9406e0e182f520330c540954fe580220fa4237846b12823f9409750179abe0cac6a04943849208f4192846b07f60fe41d885d3001a00440ba8942874f1a4434781770d9a406a0bac3a7203215240ba90170b9d406634881771f66074c78f4943802200344a1894120321a3c0bb901b83a6160c2e750198a9205d478f901783a205ba80ac24903c9404e139823aa023035402d47cb847a17f419287caa01f00843d687990a7e104c253900d883e12d41e5500b841a0822804cfe91fdd401e01286e2a00b04cc80050038266009c800c11d0e1e1b727ffc0250dbd3ff636f876105653fee3718ff98f3610427fbc1a901753fd61058207035e3fce18982f69fe31f6c3154fe9865e3fa27f7c6910d1e1aec35183ac9fdb0b1c10c81ec9fd712540744fe986620eb23f2c7e50fee1a627f3c27b042e081a7f2c6bb03853f8e21283bc9fc3031403d4fdf896a0ae43234fdd89ae136c6aa4fdb8656377a7ecc42509760f027ebc20d03c13f5621283c10942104a7e9c7dd082a134422783e89fa314fc1f283e7089e13447e7c4151d921f727e6c24908563f0c7e64ecb8a7e3b2a7e6c73d03c93f2e1f287a9089e1d4420a4fc9804e1b7a7e3c283040d3f1623783e49f8739dc3a887c1047610442fd826b1f293f061608fa89f7f0b347dac20b041209ac1068fb49f7b3ea40f282cd0e7a082c73b8fbb84d608ea7dcc53f0fba0cac3d48e9f1cee0b3411f826b04153ede1f5844f07c93ed636d823a9f671a843474fb18506290a7d7c4bb10093eb601280c50db21bd403d4fab8e821d547cd4fa985663a5674a81e49f4f09247d2c4251f3e10427d1c32b1f2d3e863c087c10bf93e7e3c9879b0e763e763728f9b83c208ec7ccc20d04d6081a768c063003e3b427bec3af0ba53de619582b5047a0ae412081ee9ee30ec47b04f5d8f8e20227a8c6930c4617da798ca431f1209ac192823e9e03113c2084ee9804207ba765cecb0fb9201625287f99d520f023f9c42b08211fa629f832b082a0adc3b1879a8fc7188429c844f08291f7629f84a88fab1f6c2d947198a3e1c620bfc1cb02fd1f3e2428f7c8d3b072c34e47c98ac63d423e2c1cb1eb91f0e0338f008dd71b2437543f188fe0fc2218c56508611ef63638f708ef71b24798476d86323ba2339c6c90ce506160e581848307072c0c14181839606020c3c1cb030d1abe36286ae8d5b1b1435640cb839e032a066c1cf019919c636486708d2f1b1c34b40d3839e034a067c1cf019d189e36586268c4b1b2c3124145839a051209fc1cd027d05060e68140828707340a146998d8e1a6234ac6c70d291a6e363869a8c531b2c314472d8ef61cb239bc7c90e6d1b8e3b686e28ec71db43b147218eda1c82388c76d0e211c2e3b6870a8e3f1ef438f47098f7a1c2237bc7bd0ded1e8e3ee87a28f3b1f743ce47b58fd21ed23d9c7e90f651e363f4878c8ed31fa43b447b98ff21ee23b5c7f90ed51ede40287b68e3b1f5438e47078faa1c1a3e0c7e30f9d1bd63f186f48de31fcc37845b38f8a16ca3dfc7c30b651dde3e085b28eeb1efc2d9438f8eee0e3a36ac775071d000636a80008dc71b8c0004757875e1d5a0d0c1c90341068e0e481a2834b07240d240d1839e03420d3c1c9034d18b6241862c9eeb16a47ba4f058b3e3c1221bc01f086d3da60ea8f68879300841e447eb839e1faa799c6cb1e653c1e1d78f069e1f14ac7874f0989223c22075c1d701d503960eb80e481d3075c07443c7875e)) (q (ReplayFast.packedGroup 6 0x38442129041082202ac825cd191fab3f547ec422f845e412616381eca08b05ec03e50418f261df481fcfd91a3140c6011902d83b23df2814c3af083e10ac77c8c5d17d63d6468c8d631e43136c790500f8042403c7bcc7550ec23de2812c01d1cf1406e7b88022a02f090412781eb003a31821ddc3bb07d60f9c806c4d1202d3f6e29f84a70f521ebc73b87631ef13f36127807a9f8712941f584d107cd3ede01180210762175c750902d12860fbc1fa84d10b4a1e5c1e483c71d4612d42918579091212945a185ce9f3f08741034f8ba0621e6a7c3cf8704153c8616d90029e070cac76c4e97880640a2739c413178b1e4c3be83c096eb10941e04b71804e2d1e36c90070ea22f1259ac2b716633a4c36e4099865640fa04ac09900060252541c2031f690c9e19582b680470c9c01187d5876a3d92241c48301211f2e22c83f907c9093616d82b680470c9c011824d0046076c2ea8a051be90fbe1fa8b4707c909362fb85d5049207c481e8b7516e2393c2128fa71f863e7c80d873d0f02104c1f5847903ca07841e0858b041a0fbc2ae85170f8e179c3a687ff0c461f3412642fb847a1d7c15a42f985f60e4c17c477986563a5a193c5d7064d131629c8ebc89070d64131432789060c9c80644838bae0c9c0118dd7090613146e844e79faa0f02262c425098a104422783e51e420ff45988d5117b21e1c01386e2898b1e4c3cd877d16620f941f3846f09ee32d46a884c1805a1b8a241c0231bae2c5458b83f51efa001c77f83e5098a130422c8f02864f008c1248327084a17542eb84e716722cd47e1901b0e7a1e040f281e10782145c1f787550e9a1e643e68411082617ec23c858b0aba1f5473943ef8a2e0c1c2128249047a08ec19b836509060a343c987490822104c1f7858b0aba1de2273c4251dbe3e2c124823b047a109480d83eb07ca0f9c227845909ce10443c987cd09061f2c0e38a8307c13e2e124823b047a10945a0848320361e4c5e24edf8eaa3b5e3c28799077a2f167db8410874f0b645e243278bae008c19384ad074e175470843a7876a09242e98011074e1f4c372823d0baa381c1958da10aaa3b5a1d3c3b50ba6004400383a70a96107c20985391daf1324258454b89920f2a1d3c3b50ba6001c124879b0dca08f411d85d5064a09ac59d8e07065636842aa8f8b0f961ae420f83a7078d12b62ea85d71c390f862a2854b0b9d0c9e2568023064e13dc1f087550f32175c76b8d611dbe0f942378cc51e6300b436f4edf87fa3f245f44ed787ea3df41f28007168f113c76b83c687c3092411e85d7064a13dc27884e707c20f9422c846f168e2cbc59985cf0a8a1a4434786bb0b0607140b98edf1b3d2d1e7be800709923bfa1f0c4f109ce0ec41f083f907ea3c8c59785cf0ba61514008868f0af612c2193c3270eaa1e642eb8e1516862d1c1fa83e5089e169422c8411204a10ac6304327849208f411d83650bae38545a08b43168e2d141fa83e51c16169422c846f064e40946658c6104de10ac7e68fc305761cf47d6874903c112b6124802307d20f9c245894307f60ff423784ad0eaa175c6628fff17d112b611e823b064a11ac2378f310bae2cbc59985cf0a8a12b42bd868e9e6338541398ce08853035c0474139844a081a011c1390852008c7ed8f310baa3ebc0ed8a051a2140de3be83bca02f12943d487a70ea21df42088fb70775401e7ea83bc9fbb009c36c4f31885240dc7984fdba06e10a42128f31a08a17546f44d53831205ba5eec0270db9239615c82b28047008c26b9037085204e45ee8fdd11ca14fc7ed84130f2e3a4c32d82b71bbd23968238de903b617b42058d931aa601b4127826511ca405c1e048e58942174c46c88e50a92112a6a9cd9301da411c6f48b21163e313c0318d530822104c227853909423cc45ef8227040e082414082e5075a3fa40c481769e630f043c087871cee1b8c79880251975354e6f487930efa0f0425d8d1097bb008c81b842909a20fa422784110f361e4c3be83e707fa0fac1f4846f077a32e48038bdc804704e4214903709ae10946f484d107ce0fa4245844f09b6354c58e8b1b08563134823846b07fa0fec2e78ddd0046364432d87e88047076c03180ed0a92410401182e51fd140fe74982b6885304e412490370baa41147da8f9f0852092421282cd207e38ba823c27b0a7708841034429882614ec1248f9f08223f0c39e81e103ca0834103826b04761d343e685fb0bfa0a6423d8343085218aa822d03d0271410e0b881d30316173a820c209025a08940a94fcf8a7e3f3a81fcfc11a5140f61d88f64a0770c9434850399f3e104a81bc5f7027140d63d584a48bef076c7be424d8bf617dc126869889070d9439d877d0f9a07940f083bd0bf60cdc183828d09063ada819ce8b082140c6372823aa05f0c3c3bc502d87ea0f92815c21303c140a600d8efe8273175c09c502785b23b62811c44f0332030a80fc6e7100d3f8e3d185b2874f0ffc2008f7d0d1e0034003801107960e9c2bd8b090b9d250e1fa83e68273250c09c8fe3201b17546e94fe39fc6403412485d516762cdc70884251f861cf43c087a903ca07841e087dd0572083425a8da10c8e179c33f84a90c6e14e4804500d87d63f8c12485d5203d3f8e12485d51efa001c7038fe303ca40161608d189fc71d0439e87ad1f86) (ReplayFast.packedGroup 6 0xefa870c06908c6106286fc46908314376175820aa1b7136425245c78e161e1a10dc21b00323e7c0f685c7073308241be8311073143661c385af0385435e15080b701cd43561f283e91e7f167479f50d3884e0ef2868c5a920e5433e2c08196a19b15f40cb50cb803208b40f550c9803208b40f650c78e421e6a862c2830415430e2bc85cea18307ac1a981ec889713fc09644478896170422350bf869e023a85ec551096542ee11382069e7f149479f4ec9882a3b2425450b9862642c285bc37f024e42d62d481c4a16716b42d78620a1630a941a683aca15b075c0ea90aca15f2c0c0be8adca15b006410d8056a157429c1e050a9883e0f02853cea9094d42961f5805ea147075c0e880ba946717645954a2983ae07440ea8a331386029451450a18b5206fa84fc523213b16942e7509b8d66199284cc5510835425e2128410a12b018406a8017163a0244849c35903254246034841aa11f148c25585048ee30d8c17f8770a11b1fdc34d508b8ade01d42fa9089830a293434d5087861619c2522c0c1017e16a4093837f00ce070203cc03b00f127de29a832302a5274e4e9807100ea27da4e9ca4500e6274a842c2af01d5420e29a85290cd5420629285330259410e29a814e8e4b1c940a05009880217a27f7c62f0bc618f43044fe98c5e3e341c286189f1b18bc30e4f8b8ae615e42584f87812e024415380e89eef18bc3054b0f844a0b9c104439987322c3a7b7c39920113d561cc8fee9ea70e6482143e187320f827a7c3991fd13cfe1cc8f769e7b0e647b7476d87321db278ac3991e29173e1cc85ce875b0e641d64739802e052459f43998e720e62795cf2b077d3ce6127823a9e4f232446285f111613c8e2cd83731e3528f61b986ae82332f743878118943f28f40838a1e9e3b03c42aa81709d4329c4523815714c13a26255855896ff29844fc8b6f814a028c7c14b5d8d1205b43454b3f81aa01623f5c1850fd62c9637487288e030c9476c46d384d63e1a368c26b1db11b3e3d684a68d9b005c380439987321b4c3668f23089e186c13586ce874309ac7c143998da61b3430d83a116fe0e6436986d10bca3cf41018b25167709247da439987323d5459f43ab80ce3e421ccc3ab07320a1c78e4b3389fe0bd2590c2cd0ccd2c7600b8f8c962f3a4c1594a9d9d12104a2e3c0190b8d2a560e5834500ea3d3a367c6cf0d9a1a2434585cb8a720c9475745c7843607aa1d0c3a107d63ce21d0cf1d04d61b4c36886cf07560e842e38ea10bc6100c3048607048210fc1308f3d0b962a7459d823b00521b822e5c5d9152a08ec01586e08b8f1b4c36886cf0b96171c2f285e3041a2c7479f840904623c9c304841f04822ccc79d8b170bb22c82599cf3f16ba17645994b1d9e4e107c36886d30bca3c747a982031e7a1b3c5b78b1d1f163ed25b7c6d30d9e2dbc7c5c2410c112dbe78e826b04760ef43be874c967f2dbc2ec8b3e9f073e2c2084f539e3a1b4c36683ab07323d4c143473987420e6439c8f83066541fe106824103c141f6192868aa0f7090411d46db8db608f283cc7f70eed41de79987030fd53a9675282b2a0eb091c39d81e0a0e70e0c0e1507180aa0c7c0a9506f8aaa03c4258506d87d6179a835c37d062a0bd2834c7ad0951419e0148033178d41960f581ed04820ae417d50278656409a831c7f70ee1239616688e4a0ab0b3410450318dc208f280bc21d0411403e13582cd1db13ede1bc833287df0fbc1da8f6100453ebe2aa80f109653b7e1a583328e030ed43804b77876a3d820b0c6dd0e3a05825b8c5550d212c3e1a9829d07590fbe2eb8faf201e0fbc01181d916ee087411884ad1c2a2fbc1d88425161e3b7c127823f18c2382c00e832b1b4a2dc482a4b77804617b42058b77208e3e7c140903096ef12b470a9017161f109476f823a87df3ebc80780230baa0fbc10e8fb709590fbe01081eb048208ec3aa879907de2dcc5bb90631c392aee55d8ab907592c365878b0d07593b861408ee0a0c73f9c01081eb03da081c104835305020c441d650618c821a3a7d7c5d51f5d4146370823aa0830b641594faf8bae3eba818cf3d043a07642e9800f001207b40f58fed06a63c441d685c30b9a074c0eb8443012140a6280812a9f5f008c80781d9206241448308faea03710ac2128c66a01b10ac2128c5a9f5f008c80d8faf1c0e411c10e8f3d050208240f681eb06220d4c5a783ac9f5f008c83180232052384482084130a7214fc6d08faf09a2136c32d8d631db21d7c076832504563e24143838306fa04ba1ddc3bb0f021d44208844f201a0fa2831c21d04120b343af50518046076482890618012174a828c0231f3e40c4807901b1c22381c0118f9f20523ebc0118f9f2052196c76c875f065608c46d08beb20a241046638413004a128482fc0010efa2dd282ec6bb05e91d7e0f681eb05720904159875f0475416e297814ea0b31b9c3395057848208f282acc611eb2359a829c0290dc53bce77986aea09b1d44209503f8c3a0abc05f500f84d6008c7cf901b0bae175413580231c3a4134663902920a6368429f84130f261df4807903f1c21403e8078e06a0a717542eb9051804638748168e1120524104208844f1486358c26d8faf9f5e3462814c02303b210ac2128c5d1c220074703900f20523682827c4bb1a3141362eb85d52062))) (q (q (ReplayFast.packedGroup 6 0x2c4e2448b1281fb076407e508b868e422a59fc017167d1f1636387c4a21b15bc88650e5806243928aac52121d1423e2ce908e8f7b15bc3de512586fe455288ac0692249439e1c390e6843742b410d508589364212821c323208541c62999070a05f0c7c0a74eb58c5e1792592c2c903d12c4e24583c6960b0e541d182f2960309ec1054a8f85e2082a540c29d050d18ae00e825d03d50a46148862a8dab0cdc17f86d494ef0a7c1be8203050d29c61d1839d0595280627f83e693fb158434a403ba28a00ea4fac065083527c631785e28d1b185c34648658d661a423ddc4510f291e26317861a8c530a6c2438eb50c511d7e234841c8e9f075c0e8800d017918a614d86288e5b29340c247238a4240ba064c0650876106a04ec3b30ba500ee0e881d302e6219404e803b0482075c588824916020074047806501922c2a19dc5cd0b860ecc1d78442807700ec1cf83a904c621940e881d302e60cec585854187663d8219dc1d103a605cc4328b11019345b4348403b813a01b401d886503a645bc2e485bd03ae07544dd89f51402272c1b3858f0ac60cec0c287230e5e1edc0d185410206042424f89ff0d221acc282409d807621940e881d302e62c440eb839f0b9a170c1d48aad04ce093c04e844922ca27e204ec1d103a605cc432803b07520e7c1338b11155a093c0eb89f51402272c19d856322de163c0ea89bb0816150c3dd872d030603cc07a89f120c227f201dc86503a2074c0b9916f162200ec20f809d16160f2403280c9155a2a3c2168ef9160d0f2620f841a819301940348aad018a2b1204ec41f1622075c0e9839f0752102c2129165160e025400f824104c6024403083c7158a028c11d874f0f122c140308ac5014a027405183eb0016007c1fa8b0907be17642688b03222a087408a875e807707440e9817310ca2c448b781d70b9a170c01d82410492093c5808aad003a0254047806100ca2b145858443014a07ac20887971d4608741d2839f07520e5c58185d91612175c1fa894316260f2426884f5096a1294586403b90ca07440e9817322de075c2e685c300760324585844916de45ac562487392a208ea3bac23100ad04f659280d2819307440e9817310ca45bc064813b80d211a489340c9958a028c04e9050818f08c40f5403b90ca07440e9817322de2c4454081c7073e0ea40ea9177155a099c5238a2d14ee29c42b1858f06ce0cec01d8b0b2122150c56287bb0f72031c064872d1f261ddc09e818280772a040e38b6f034a1cc439a872f1d721ba40c1803b08fa21cc3ba823b02761d3406887cd053617ea01dc4111f061e4c3cd828f0f9a1b8c2fd803b090e03428bbc1d703a60e7c1d4809504c644dc0308065158a2dbc5854f57861a3d5a8bac6750bc545ce33a85e4a2df21940e881d302e645bc1d9839f162207441d485d31ec22c041318249111945be0e881d302e621948b78690a2e309cc7c1516f96222c2c8b6c6b307de2c4a8b5c061224e113c4a88f8290e709ac0eb81d1089e0304439516980c2449a4a8c26b017521ce0538ac490cb21cc0e8895102ba056c0e9886510c6174a439c1d110e6225444b85d290e7074c4a8815910e621c42e94a3d8b3628f23f2c7e50ce525468b4894f12a2174a8b4d16903a2055c45288a70ba53d5e02082971eae05128b4c1d3110221fc2e951678dd21b528b2cb0b155a10ac58851638ae63eca8b0c5770325457e1f283e907d61344871515d8aee424a8adc3fd1fa1456612381e0a2af167428140778396073c03b5155824e16a40e05153854e03aa265c4cb099a173a8a8c2490479453e17890c4a29b0f9c24583e89d573aac0f2514b86a60b2a8a4c35b053a09828a3c41b091210728a2c69f0d1d450e127842b153945063cd841481fb099446b407980f203f285cc643063a192284fc37503de42e40f64f8b89123e2c259909f096144fe25d84a6a27b13d41f443c9875e0f2289dc0171cf144e60eb81d3073e17342e183a908860254131913783ae074c00e809096670e940e8839703aa04a4599812aa26b076c24f810309b20bcc28188a110a6041c49a513389b63a7a898c4d1025544be2ec912d8baa2d2a895c1d103aa03b41788128a253136416b8e9ea24f075c0e880bca24b075c0e884630179448e2ec8ac8a2430fac02c511f84263cea74ace9505693d9e0e881d501de3d9a88ec6750c89446e2ec8b6aa2332d0c2ec8b72a22f0e941cf83a9072e2aec25d8ab2a22b07440ea806302562bb2889cb090baa2c4a393c18520b21c9a888c20d0bd13d5e38a8f56a21f166c1b981a4a21b0d2434c510b8012442600385d2a20f1df439d83bf01ee078a882c44f0179440e33a85e8a20302ec55250d7891e435a87fc3190622082201fc7090f0a1b7c07f803f077d43f600e825d03dd3a262b8859d1d11279603381a91f1203b40b78577032d270e1fe83e484d3279408389c284cb09941ce8268a1f700c42288ffaa1f3017402b85250932173a87bc00f05560a7c05f50f58536121c315450b8c86191c1ab83190759141e28585b70a0d43ce1da83b10766169423985c50a0143c61da83b121df149428050ed81460dc40d350eb87620ecc2458472a1d30c3c33850e78b5e0712872c02f004a2faa767cecf06f2070c27985a30965095612d82550759096612982590759438e2528ea99d52) (ReplayFast.packedGroup 6 0x3dda938c62f24e11fe625d8419083a107c29c87f8a5331a7c32447f98ff244fa94bc55900754a5610e81eaa4b700cc92d529385ae48ee16082b30ec649727eec6df0da53336019802d19993f4e3b18fd28f1f00cc3c746d38ec21d54369471b804e3f7436e8f250e363a4c91d5291805247b2947c57d099d438601290e0a51b14b426751d5854e475239ec73d03c149a616d9268a51719d493b927c962f2c5c0f150698a7241a2941c02d03364a0c36e4fa384923e8a931c24924060cac3aa92631f2d4a2615c927ca06f00b40cd90370db91f0615c87c0a50f11bc7e392710bbe0f92942cb1522d54a0e387811ea50339dc1209200a4ff069c376c6ed101549f633a8646a4f719d433252798c8e49de32286a1099d49d623789c2864f0b5c019832687333e7c10e81ed073207aa0b1c16302220ada5f6c02700662fb2939c38105e544e610e9138a4e311bc141861ca4df0b240f7513983da07ac8608209040e43fc14e826706fa44e412c526d885a0f02935c0110026174a934cd4f05ae36a2193c6df064d48960179224a4cf155c432504d8a7e4132809c02f202546c617291b0a4cb1b8474d526383fe1b7a369c32b0da5498619282b6a4bf00bc371525d89763f0a92dc2d71ff91e3e16b8b34864f1d8419343f38ce21e3c1f94eb39d6617ea8edc43d23b5496635d868a9daf3b5c7d55255826649545ee5257849208ea2e3c4270b8d3a1684b8e8516e9495638380fe9daf109476b5253883e0ef2908c6df24214946268924f88c20fa2236c46d08b6173a762c5391d8949361f58fc4a497107c91f524984d61872863c413218e058a923c11705651c7e38f82b6a48b0e54131524384823eea7e9c53f0f5e1e6c7e9410b81fe042c1595241949a1ef291fc55708353e6e1248f9a948b38e425d8a44a1c312ec87050138dbe404a7e8c4251fa148f606a8090a2bf0c1c3a44a4588de457a029cf8f08de0a0c8628fc7148a014c1f2523b82c6464e08a82b6a06f1c740b14fd1a3263f443c983eb206d48e6143861ca46f0df41434463a22a118a870c6e31f871ebc3c38fc287930f041e484a6a1ab134479244eb87f613ac1f34463a1c2118c86a52358b7e171422190949d0f14fc74352338ab21a428a0c451240a4502918c379038148be3ee83d908293efe1248fbf1f81408e13590228eb3188c75f42778eb209da8c8d1551e9a050a3d9c7ad232112f63d984bc8b8f171c74c51778d6645da1e8c7870f36109420883d1077948b6127823ca457091c73e52298b5a0702913c2f11f69489621684e69d2b12ec1ebd18b07ae1b8a3dbc7b70d350f5e1ee83d721c51f8629c841a8e97091c74a4215842a1d2c3f047b78fea1edc2a152238976462a910c26b21751c7e0b1871f0ec1487e295852f167d487636f9190a43717646eb52198aae10720f1c2c103c5485e01b802b17dd485690792108f831a4c3e046d38da608fa7d5c2491f55404e3aa9012a42700c401b8cc4a4230b048c8520f80621b7a80ac2c12029483626c920b806a3c92904c7b90e25481e06a808ea40b00c437147ab8f5644fa901c24924030cac11e51ff8976139a8fec22723e547ee195900f844e0824807820696770bc459d51f989de426a8fbc13101fd472601591c8a3eb016402b83eb041a3cea39ec73d0bf547ce17882089e8312ec1608f40a3e300d426c9184a3df0fb425d918fa31e0efa8f6c53f22c947ae1ef86e30f1540be817805a8b8f171c1e051e9829a015a8f3c2a10759479625d87ab094505360a6814f0a66016a8f1c523099d47862da85bf0a05477e04780930b02064a8eec3ad0b76172428151db8882173a7e1cfc3077d476615482af0125475e31b86189fd7023c7f58096a3ab0d4c13151d383a6075c04751d1806a1b7a102c2250409473e29f8ecc9d53436c1f68ea88f8307942fe873d8f821cf20b4c169012d32ee2ec8cbaa39b0cac3b186e3022e0ada8e5cb31056947261f69006a38f0bb4140820aa38b0cac12491c39f6a0b347cb51c186563aaa8dfc017044e0384202805aa37b0e1433351bb84923ea221cc375075910ce21984389fe7082c7f98206a373089c10450938122424c04951b586ea46d28dbc34f0325427620e9147213946d61bb820aa3671acc34451b1844608228d7c787077d46b61c18620a35715ac3e351a999360cac64b4a25822a043c51251a781220d6404951a5854203a28d1c3fb07cd46865618a8920062b028cfc78707813cb61248f2ca33b078c58bcb170e7d466e12f8257075946663a1876320a9465e29f8fd1094e0fac7544ea78a7e0cac75351958d66199a8c9c53f082546463a0876120ab41540f1518f8f063a8c86d5055841a4154159518d844e01728c5c7af0f0e12941ea83bea3130fb41df51878ae215e420d51858dc61ebc3ee51838a7e10528c0c13100953e2e2a890991f1610728bfc3fd07cd45f629f8e90a09b2dd4212904d0f013aae1248eab22a145ee20f84e6a2f3134484d517784d6188221cc4390b9d45be31b8286a2db11844e1513d88c244f21e4c539079145ae230841921ab435420e5035806a136481a51658f56129a89ac3cd22691c8e0e687228c53073c3144f57839e3d5a791c1c91e452a562b68a949ea7018c7a94719839a1c6236ac3630da91dc619b87709eab00ec7aa47cf8a3e1f3a34ec3490d39)) (q (ReplayFast.packedGroup 6 0x1a72366c1db0d990a4623d82908e1f006c38b44b780d648fa0a2c06b2431047600b901080ef01dc013811d0766051400685d2828b118420e84190a72107c25b411d82c6051408e44b980d63ea225bcf25200e13441f583e2828b01dc10982d7004e3f243c787410e8e40ac11c8200823f1b5c92d874504e608040ef9012822f175c640407782c6045c035806500ee36848b68bce80ef058c03b8d9322da2f3203bd25b0816058c15d82c100ee494401986dd0e1e1b8c3d782d702c63c9480084a5023e12e425b858f0a8648240a2407780ee311208bc1170e224a146e94711822e058c388811d9b261e3c2eb832524ce37e208bc117023a49443888b49005a3b147924711a4a200cc3c78f25064a14e401d916a823b0474663802d0dc6413c1e4411d8066047426884db0dc60f2425a84bb02064b4469a411d85ae00cc0b1926b023a12ec16b80330f1e1b5c79283250e1a14e408f819902f2341a03bc03300ed045e08192cf0e36134426d81171bf2437c38c841f07821e0c75192d2822f136c26892cf02061c4471081170e3312d4968411787921d8c38c81170dc51c6680282b28e23136c967803302c6496c37182b9079212d493e8fa91b8504761e490e3100a1c443b1847f023a0acc18482c10e311c6e93583b3002a1d249678ea50e36374a752c3b324d60054967849f0e3631745f58fd1259e19d482783c921c620143a183eb083e17a459cd07f16391c6e019871b1e491d269678ea509b63ca437192cf204212d403b8dd31bf24a2492d407780021cec36c8e770dea091c915915900ee08ec11e82bb057e0a340fa836516721d22810c7af25a53ca601981171ba6091c8104ea5a59e058c9358ea500660b5c3c786e30dae3c9419287af0e1a14e4252811f03323ca425d8d069d4b01b496781630206127c6e98da1048e3a947e84fa988d24862752c3b71d4a12d47d44fd18206141c17c8e2105b624d27d4c49f256249f433a82b903ca3ea43a082cd0f5a19a425491e10a72451c20d869f08993a9692588049cf30ec473c4ccd869a0cca664c69f0d112fc61f5925297db1184359916b0c420e5c1d4828691cb0ae425a8ea689d717546ff416382c64b1c8f884eb11ca40d425d8d3a91cb11b44724b4b8baa376a472c4eb02c6176496391f11c4e0ecc81a832b23a212d43aa8761056a0ae4324869f1c5a480c7b08dda8ebf0cac15a875d1cee4802275c4eb02c51c6e29c875e89d719d48e890350ec212d493e82b905660b348ca446397ce2a8c1cc416388c640f423181630e36136c275929f004e23947dc8c0691cb136c0818227040e46e41be82f721fe19fc2f483eb0c8e12d4871471b88c6058c19584eb1cc614fc38d91fb181913ae231846d83b60272231c16309d62394231832b08da136c16d9283226614fc664929f24ea2fb2231c46d09b60b6c94183b10ba600342318b49959245aa472c32706562394713853f0e36456c5f948e596960ec42e9800d22d51f862278f8c8b8f39fc81544eb82c6040c17c849f0a0e13ac26d82db126e24d42e944eb864e3882236c033253d058e23681db02c614fc08187e10b8e281427545c78cea009c7e4918523da1d8426884b50cd2239493e44eb8b8e13ac60547e18a7e109474390a722fa1e5c25a8e931d4649f43ee82b9248d13ae33a849f044e081c1049173161e0b3417682a309d6426c35191dc8b8f076c24f85d30d3e002495884eb096a0b3496a8209044e2a6c1cc8bde89d74ac488e84b505723a92236c163020641a42e384eb232e12d4958869f0d423f440138033199a2d245f8846d1385171e081816320d2009c01680330cea1f846e98cc717d608c400c81ed209217a415c84071a32053c25d85c700ae035462e50698cea46148f684d1096a49ca3f0c163020600cc827849f209a4b5470f416382c61f841d88f65093e41a492e83271a354716118801903d941a63b184eb076e0cac15a82b925151f860b187e11be60c9c70d821b180e009c19586d91cee08fc1358f9e960b00241cc47e182c6040c24f83271c364714730869f25aa12d495847218cea426a232c6792135058e23283b302aa174c0b184b50d6611848eb906882c700347e187210ec60cac8e686e3083e1f840b14463801a118a232c3b302aa040c24f86750ba600340ed86b32136199c58290690a46455c2818465083941a633a86b30cce0b3484d84d124fa4ac415c835706220acc76e8f5520d21d8296ac6750d3e4ac488e82b925420b3433386690d6a148c28152a185663ea43b082410f0a4a828e6c3c1100a47343c343c98f5e1e1c1e452d388d2129c29c841c9e93076c1d98f48a5a319d4939d27d0cd219941889272a59f01a423152cd880e1ce2965ce951a490326002800b01914b2629c913e8f671ecc89f52c7806a4a7a962c5d71cc54b0e36f8faaa58317546b552bf9ac603b46d052bd8a4619a295dc1ed03de086412c427f85da09fc10552b984920782853d0a716e94ade26b84a4a56b08740f647f988d21fe2959c2831f194ac633a8642a55f175c71f513385b644ca956c62f0c0d4aae23480c2a55347848f152a78bae176469a52a58baa358a0b4c69f0c0d0326064843b04ba05a487e52a38c5e179a950d0a90c194a363248645230e4a3294fc4db05b61b74792870f1d26047c0ae824ca53b2cc4126529b883e) (ReplayFast.packedGroup 6 0x3e0657182c116353a760e881d302de3e040b84b2783a20754094812b059a134474e475b8a724a0a380c1d103aa2dcc38082cd24d604a2380cae925ae2d8489c83b103ae074495a800325b21d843ad873b164e2b4c88a80bb139a09ac3804b278f0a0e941cf92e5164e0b2c1608fc103c6083496e83a503ae074c1cf83a9072e075402f801707d62aec1de807300ea273a972c01925bb3ffc55052d985660b047b08b26a56b49ac0ed83b1002a4b6456992dd05660ae415982c1256a2c9a96ec1d703aa1d843ad86df0e7600945508057215a08340f18b26a5b344540339296a5af17dc89c4b35864a2cd289cd26b16652bde0e881d5025204ac17884ff2231294604e92e093f7091c16088ce939b001400185bd03a2074c2e1803b02de15622e5c1d703a2172c4fd89cd00ea277c05689ee939b075c0e881d3139a02b44e349fb83a2074c03980a500e228da2e5c09f00e2294204fc1d703a627ec03a89d68103020404f8af70b964a1257bd2dd0b7a1734239809f15ee02040ec85cb0ba63afc00483af0c5e44e2969c06702e12a8e2ea8aa2a26f2a7c0998ae695ef020404f8af725a63d8257bc081013e0e941cb8af696b317545ac512d881a3c9288dceb504cd2bde17b901690e7176457b45cb801e3d8204fc09f001e4b6204fc1d703a2027c43980bb224e113c135911b03a644dc96b929702de172c0b84873a5ba21cc8969137252d44b61d2839705e62cdc1cf83a9223e4774761912c90e74b7404f824103ae07442ec8af700661b7c43952e3807614e47925137876a4b62891c0ed02e1027e04f911b967a4b7488d409fa5ba16f42e68473072e2a04040809f22462b3a04fc241013e11448098b36813f090497191371f06104404f8e8ea26f0e7c1d4913694a307440e98a51014628ea971c1d703a20e7c1d48a0b13c602a47fd9137883e44dc7c68266a5c303bc96b52dfa0a61e6a96ecf71010111be0eb81d108de02f296dc06701754a5e2de839f0b860e5c94b511f83a2074c78e400b801616f42e18063223d4b667b08080a5af16f41cf85c3072e03b494b408181020ea41cf826103ae074c885809125ab003400785d2a23f15648364eeb846e179a045c08107520e7c13082410116002c0308acd20da2d7c29c901322822cbc81e8b5a8117075c0e9910b0121020692483a9073e098c130843f0116075c0ea808115323bac7acc22700ad3bae59781d703aa01641fe85d916b5020692483a9073e0984131843f010209040eb81d11eb23bac597802920261b7c56688738eaa21ca7acd2490482107c1cf83a904c6098421f8af516be009c37186df0f361d5488f4eeb83b616f41cf85c307520e5c1318261011610ec9698eeb1eb203bc94bc333252d4b4e2e485bd03a207541d88013076a04a409582f10a013bae0458eeaa5a300bc0168af09faf075c0ea900700020fac39d8fd700bd171e01485c6a58f00ec1cf92bb872e0cca94fcab115562ab41959036a4930e7c1d4833b0b8617341db8445224315041304f3b82e20cca541c1d703aa01621d0d121200d0cee1d0808104ba0cec04581d924d600521d0c08b0742107c1cf83a904c610ec3018f3a87430edc120841f0b7a17342e1840b0886111412e8603011602041d0903d15062c7c9428ac708e611449248f82a50b075c0e89170950740f40eb81d123ea2a0c8b8c28301752a0e2e683b70b92102420585bd08e6187454185e6a23f104c11e90a38a720c9401d506d8b9216f40e8839f0b9a0e5c01d8f5306650e862e185cd076e102c222808b0886180c12e8241083e0e5c1d08a810c3a113c8368b1522e22b1a836c3a50752447c11b84110f261df483683bc8743170c2e683b70816111404081d703a202f420f85cd0b860edc20584450102090422783a12145447e12091f49e77090459191f51646447c81e8f3aa5070ccc01d4f3b953e0edc2e485cd08122dac1f68f3b041a179a8fac1d703aa47d288fca9f16460e941d48237167a41b488f5273884e39ca933c5290a5e12ba929c2ab01d549460f38648a497148c2bd85cea48f0dfc09681be9deb165c362829b1de948fe09681c0a4530f1c2675219881a157c904c77723cf1ee42a1483f879e115241dc847107620fc00a51e383b60bca41fc839047220f241dc83b047220fa423c845108e005244bc37d23cd225644a88970029187e150861ea3af125404385810891416682c87fa8ddf126c37751cd86aa0b2a8cbc02f0dbd464e86c8620a2fb0d540cb516b898e12c28adc371034910e61888438a28f464c79250dd8d3e451434585a10ae21562598cb310ef10a0614090dc9d673acc11d51338ae216842e751078a0e141429283e4a18702ec91480bea0ff0cdc83f50a78ca6357283fc3070edd1bbe15780e680971bbc1099107009541a61be82a30759413e0a98128a05715c425591e2a04315c4291859d0b9d404677685e69d8b3b1432150058926178a800c42708253f460a4814b1f5317a4794c5e3055a3bf2791c37f05e93b161ab82ca9d4b451c78f841c979f0c4418b864496930d2c16549178c7e17a23c1c5a70d211d2618c831d0bd11d164898917079e247238dceff078e148c86146bf8d7e199a38cc1db002901de2a08077000e027208fc2d70066047a03bc1f10bb201da38bc01d257518a636586288e231b14791469d8d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a145488427048e21ca53ac00303ae07547ac4a6f8dca00b40198ac9006a40f45674a61804e00b45444a5f93d22a9252ac19b159928ce51989ba946f075c0e886e31d621e6c1358415089e03024efc1d703a2074c5308a3700e2277a528c0ad1d6121ce37281d103aa08f45168a6110e61d52508c1d703a6284453a806f14a928ce0e981d5143601c451649ff96e6154c58449d3848240c24dcc1d703a2075405680a7137126f63728033006a2cda0b0c02d03360582439c1050dbd21c627c929f15491b9693584f910e22be4372841f03ae074c0408095155610ac7bb8afa90e313e4579887313a62aac37281d703a60e7c1cb89eb15da3df4199832b103e01c4438487390e6003404e487389f2274c55586e515ea107c4ff887308d22b0a439c9d30766174c04d84f915560e7c1d4839703b2076c577826115e20a1c123827311991b9627c8a3315561b9457c83b3137a2b0c4398af514a23eb45468a5f1fae3d949684a5189f2294427c8a33048e2aaa439c4f914662aac52f824709f229bc57889bd158613e45198aab03ae07547d688731519154e078855294df13e4372846d15f1297e27c8a518dca2be41d98f6115dd293e123823a937b13e43728af903ae0744034917109f21b9457c91151379290629c90d4946713e43728af913a7019488589d28dcb102c04086e512a325442e989ef801a001c8e94951801e00248e946e58dca28cc205808109f2075c0e885cd0b862b0c4a881db1efa11145bf495189f22b0c205808103ae07441d4839715e20a1c13989ef16de297a372ca3309f22bcc0eb81d1148200ec29c8413153a1e6c19586e515da08ec03389509483075c0e8839f072e0c941998ed500ce4412519c4f91556102c04085cd0b86091c1278aef15f6076434f860d1efa11124e9c4f903ae074c19d91d313a62bd2503c20d07d63caa4ffc4f9084e106457c49eb83a2074c035855702e121ce38788728aa707440e9855293d301a486f45538aa601ac0b849d981021f9a4e9c437010126f64398af08fe313e45838acd206e2bd23bac5bd0b860ecc1da85588e03107c7fd44f98e0213e44ff92e10eea41b4558477593fe4b8427c803b073e0e5c3ba833303a2074c96947758e022b2c1d48775074a293c5288237072e0a1c51987f113fe020427c803b064a075c0ea89d3162a2a442ec8273018a2c7c4f589bd008e0fd450349d383ae07440e98247047a1d5437b89d3152609cc4f78a5f148201c45b749d3848e16f40eb81d10b9a075406289d91fc2277c4dd89e9015a107c04f804708e60fd44e94a518bee1fc2527ca0b0fe128ce4ff870116a1282e00d840315051fc62e185cd13fe01b4222877501024b8427c803b0e02075c0e881d3073e0e5c1998b51169a2c6456581710fe2109c123800316b11dd64ff808125c213e401d81d103a60e7c1cb8775066605c400192948eeb075c0ea8a0b00321dd2505c1d103a627fc97084f9141605c45194a0b83b2000c0078a0a94670e7c27c92bb0075284e5848ae502fa2ad2505c9ff25c213e401d87010b7a075c1cf85cd07520e5c1998b5120da2cac5998a971e6e2ac42398b4f15960a1c2288273018a282a4ffc4f9007607440e9839f072e0ccc593912293b3031412389ee8f2327644ff80751425172e0eb81d103a6172c3c88a3314de01bc5274a338146029c53249cd8a72104c20a844f0b9513e60e881d5146603b44e684f9025527363808a330aae29445a6902d1466155c3808a51169a2d440408539163239cc00f89cd15620c94342824722862a745aa841f0c1939ce3808b1903ae074c3f38ab1048e39cc20f842b1eee2d52739c5390e02075c0e884130f261e6c37986e500f608ec13592db0a72104c3cd86e504761e4c37981d703a207545658fe116de2a5c0538a610e1e3c145314a518e0228cc0768a51156214e40e881d516a2109c20987971d4604ac26884f91ce52d668fa8a9689f31c047b384f916b22d3a739cb5315c212ec2514a738b86173452883b7088a2d440408ab10a7207440e9816f064a1a148a1860d16a9294629c81d703a6018c88f8b530aae2b840408b510976025420f8e728677075c0e991d306760242519ca7322321c045a7926b2052294451951198e0229cc5a9926b252e14e40e881d5222a04ac56584d109521ebc371802522da2a5a7e0c41f200d29ce3808f67169e03bc0e881d5025613e45ac4a53873e0e5c2a8803b06662c9c88f4a0f80ce447a4e9c1d703a6274c5298a0f00de29ca581c3b50ba51c0638080ef03a20754581870101de0ed41d281d1072e07540948f6505e93a760408094964f0e7c1cb806b06652c5e1608b16960713e40954af79e4a1b7c29c876124c200ea528c1d103aa076c1788a5102511c0638083cd15ee03b48148af722561c041e6911903a2075407681290256134416692d51d392bde38083cd164e40a459381d103aa04a417881d503a22c9c09584d102520b34380839f072e0ccc01d853915ee176474f832b16053dfe77e85e8964f00445284701a4d607440ea81291efe0ecc7e08ae50e020e940e8839f03aa40a409586611ec20b2c58f82c1164e44c625a8646a05317242de81d103aa40a27bfd131059a3dfa898c1d103aa04a27bfcfc125aa1c040e881d522622dac2de85c31d3a2c242ac853f1efe00ea7e0d03d1665) (ReplayFast.packedGroup 6 0x31a1d0c0030dca00d4002841f03ae075420780070741058604583b30b920e942e683a9081205842e986751efd05860b08004881f0274045416182c20fb455141618dca00d40028fc10005041653086e4811717342e185510005001600280030dca17342e18033006a009c0168b2f16b62a6456690ad222a022c222801700c2474a002c1050a72103c2278161028a000c2e485bd03ae07440e985cd0b8611140408f53000a1f9a0b0c0030b9a170c0b08551888a02044a84161960e103c22781050a721074032806902c22aca207c5c30b9a000c20784450766041429c803b064a1b945a6878f1eca2cba207c40f16be0194082853900760c940eb81d103a61b6473b87010aa22c1c0b8800520ae1f9a380c46922d115462078b5f0db239dc082853900760c943728acd0336415c001843b16ca019437281d103aa474c00e801715c62c6c54c81330492288a207c70100050416372879715660414566806100061d6c04091d3002e2a640139169089e2d7c20f840e820b1f0c0828b610aa6026c3f883250aa200ea3e1c6e5005a000c20f8e9116bd1e5e2e185cd000601b4222875b820a294c5b041058b861734001875b00da11143cb8acd0eb6170c2e6800300da111408286e5005a127c01d8325137626dc5a6416182c22b323cbc6e5222a48345ad475b8b9216f40e885cd15661d6c3cb87c30102271c00289bf1ea62c1a4e3c6e503ae074c3f391d3160e018452a49bf95661b943cb87c303362b34030875b16be000c20f81d703a2005c05e8a99089e009c207ce8f081d1e5e2e180030eb62d7c559849f083e16f40e881d30ab2018c5a689bf02de0c94040841323a61e5c00e8e931f020ad24dfc1d703a600144ec47c3893e26ea3adcab30eb6127c3e189bb83a6074451f81d5145617242e18ae3099e03d453547c3969a1b943e18acd005a1d6c01d8325136f1b7c3b091468f871d6c01d8325093e1b9427c85c90b7a07440ea911516b6140c26c8a3514da041c74f8b4c8eb7000c20b875b22d22b323adc003020b105c372802d1e4a134426c83e916b5000e3728003020a12dc583875b159a1f0c55980650832113c37c827308da2cba3e1c0030eb62b3408284b702c22c1a3adc9e902091c76439833b00e20f8e03a89ba8677075c0e981d510e6286c03989b682c305840af4105810204120b0c17d15c5057e372802d0dba1c740af4105800605845598b4d03ae07440e9839f072e0cec0828b0706660cac5048ea0820b000c5af816115660cec0298b4d0dca075c7bb8b65085621cc4fc8107020a04245b78af7159a283c5b0433b8006093c7bb8b6482c3075c0e98e9c80071b941cf83a900060584036833b07c6066c890805287c7000c5298003096e1b9419d802d074a0e7c1d48397161a1b8c3d783e315b212ec25243e38dca134426c924f16110cee00184b70dca0e941cf83a9072e0cec5628069222a424484c8b090a724834586433b80061b941f1806914a60cec56943e3800642641f189e915a50f8e001841908c2000c37283e309b227a456743e38006106c29c81610dca075c0e8920b159e12a479287a9004e26f473b80bb153642b41358a4f163d0cee0b18aca82c3000c0b08a5f0dca0e941cf83a9072e13043d7833b0a72154455d913f154d0cee01d8b270835058600180650676001c04e800383ae074c001816107c63a7455643e382c217242de83a503ae07440e9839f0b9a170c1d483970102025455b8aa70eb62aec267911724d626fc55e89c70dc61ebc3c39223094e12941df8ab50a7213441f581710f860f8a4e3c1d703a602543728033006a00b45578ab524e22a924dfc6e503a207542128fd514620414533475b8dca075c0e9809503a23c748378067096a2a947bb802d20be2af20b0c161084e10b45be80811eed058600186e503ae07440b0808110e6014c0828109020e1b8c36c879b1cee26fc58584111eee113c588875b018126fe0e881d300ce3c744df926b15ee29cc0b849bfa24e113c2088b7a80a7014c4ef487383a607544398a1c82c305840408f7701021b9401686d91cee000437989bf16fa093c11d8fcd0146277a4dfc0810dca00b4371879b0822104c22785390b9600ec13583251d611d6e1278fba82c3058456886e501021d6c019802715922a248568873158e041412389de90e7075c0ea8a2d00de26fa3adc6e30f36104c7bb853915aa00ec127832510e5058637281d103a6075451c8a1d020a0004379807d04823ddc1278ad482bf066c0af90a302c1014e0eb81d103a6014c51c806f13c1014e0eb81d103a601d403989c68007000c02980811eee02040e9875b15ce2df40be842d049e291a3adc6e30f3605541cf83970eb640023bac42709cd014e00181d703a6014c0408095156e075c0e9809502aa0e7c1cb8775154a1d6c51b477582aa1b941cf83970eb640da029c1d703a60cac04080951561000e0eb81d314de020404a8a330006014c1958ab080a70c940e881d3084e3a840aa803b0eea1b940138035048e29d40298f61152129d6372803314e9014e8568053163d28ce0eb81d30102025437280270066075455b8a9f167a42b4591824713be0414519400383ae074c04080950dca00cc0018aaf137a109c43983b1048e29d67b08b14800729bc942808100064a540eb81d301020254372802714ea)) (q (ReplayFast.packedGroup 6 0x75c0e881d30b9a07542a98473156e2a9c22880c50dbe1b8c29c87550f3605cc20883251d6208f405189c113ae022c09b834508fe1f2204fc43b00a62ad453e804914de04ec0aa86e50b7a075c0e881c703a617340ea809f0aa602042398ab7154e11445328a63018a278c51d86d9052a0d142af8ec7030a02bc513872b04ea04d41c7409f8876014c55a80490dca13e42e485bd03a2173455c850309b20dc42398ab708a229a2029c43b009204ec25b805281171b9408491ea80a71b9427c85c90b7a075c0e381d30b9a0ea41cb808108e6014c04f85cb033e067405282870676041c27a85090c9a022c10189f9139627cc23b856d0cc2198c50189dd0d9214847ae86b08407193427a80530dca0cec08381d7038e074c1cf89d5141a0d1410186610cc627b450a8a17061a0a4c3648f16873f19341d281d7038e074c1cf807513a2080c33086631392276c4ee82cb061a0a4c36486b1139e202c19f8f9289eb1b94029833b0212075c0e9879088770124537813b03a2074c1e6800b0a7205cc192843b07c63ac41b8808100a629bc371879b0dbe1d5405180ad067607440e9813b079a002c29c8173064a075400181d70e1e1b9411e913703ae074c2088075101e15421f1c6df0eaa07440e9813b079a002c29c8173064a3a6c20b8aae8677075c0ea887307c60cea237c00d1ef910ee1e6800b06e2075400181d70e1e01245528a890496103c5694371896e04ea125ca6f0dbe1d843aa8a7f03a2074c09d853902e60c940aa81c715a2020429e80531d6208f4145837122b6092c565872f0ede0ad417f82b6881f04ec37281d703aa154c0408ac102661c720afc6e5004e00cc00181d703aa26f43878a92809304ec03381d103a60124082c5f702e1027e0e98a11013e01cc0388a48809304ec50785bd0a72002c1e6813b00ce4a1427c85c9074a0e5c28182f31d8644ba005c049001604143718b4f0f5e000c005810515ca057c20782b905822c7c0408ee8881f002c02486e5074a07441cf81d51ffa289404582ca82bf002c082813b02aa27fc253800b020a1b9400183af15ca057c92d83a19eca2cda0afc13b02be074c0ea80f90aae28820afc00b0092041409d81550dca043c5a7815f13fe1b8c7fe87af094e03dc572415f8016012408286e500062dac3718ae50f5e1e6c0998a9b00363af400183cb0a9612d42538b72818b3a3c0624105800613444a140c5882a2ada024c13b0006075c0ea815f0e1e103c082400b8092057c09d81550016012479289fe8093002c00181d303ae10dc88a81d50e1e041409d85530dca3c942378ad315722ba406281330aae2712005c13b03ae07440e9800b00ce3c7402486e30f3602f42278f25082a2dea024c13b00ce000c37281d703a2075401380bd089e01243879285137901265508ec9153d002e005804915ca000c0eb81d50e1e04141d0404982761b947d7855515ca2b0427a803b15c200b457583252539002e372813b03a2074c0058acf005a3c945b98f1d001a1542005c13b00061b9427c81d703aa1c3c082800b23422b2c79282db15a62b5c27a8fae8017075400181d70e1e0414040813b08760c9401d80490aaa007c00591d288771b8c3cd813b03ae07443a780f10aaa10ec2e184151d62029c4f3443b8dca44dc21d474f8dca1b5c386846f0266046c2e18f2516f5170e371879b14a21052024c6e503aa000c0eb870f020a1b5c37886e30f36020409d83a9072e00ec2aa846f0266400c1668f2516f62ae44e680c5050e402c024446f9e4a2a8221dc13b0b9216f40eb81d103a617340ea8f5314422714517806f156d103e033846e87433c94574415f8006282c207413b874210ec88985c30276057a380d22d16f1057e2e1800303a6075c21b815f0baa1c020afc00303a6075c2e184370742057a383c4510821057e55f8ad715d605f40af45c38b86000c26492968b87170c963470188762c24509815f159d170e1d085c909f216f421d85090b86000c1d78f130bef00442a8443b800610ec1cf839725060e8400184f91286423c7ad45519efa000a1d0c003075e13e41d281d703a60e5c20b82f3074210dc2a885d30bee1c0489e8a128e030e5c38084f9074a0bcc2fb839f066600ec29c800303a6075c21b88710bb242ba380c4690e9d17de37281d103a607544378833020e218a2a8c3a109f20e941cb841705e6000c1d784f9074a0e7c1d483970ba63b0c00691dd222a2fb21d0d297082e000c2a885f70796107c1d0839f072e0ccc01d8539137a1b8c3cd87010bb2104c59e470188262daa2fbc39f072e0ccc01d84f9074a105c1798e891d851546001843b875e442220bc5f70005103e3728035004e2a6a1d0c00309ea250a045d02d0005017e3178608800749ac04589eb000500167b28adc8007001402f808b00060e7c1cb833307ca105c01d40058116000c02f9115000a107c1f583fd020a401a02fc003000a49242e685c300be11344f7840e82c304cc5ee870701f5017e02f81d9081d017e0b08b1f0aa2017c1d0840f03ae0754003805887430e941d48efd081d017e02f81610116000c21d8ab507421d048ac405f8aa205840eb81d5041a017c54d8213166e076c2074551800a000c20f83eb200e103c0ed89bc87430014001841f0dca075c0ea87851f920ef48528a9a82c30e840b040c78032) (ReplayFast.packedGroup 6 0x1c446b44b783b212f42bf85830d5212da25ec35308df0b540ec8643063a0b2a207c1d9081e099221dc5890942143c25e87be85ab07642bc857b08de0b54036843b04ca0d4c207c6070552098216ac40f0ae215f42bd857903b20b5430686070c7e452c1a9839305fa0c6c265887f110e20cc442852120b227f2265c55b039613d427c897b135226c436485211f660ccc0aa84cb0d1113e62ad83490d361ffc395818502aa0ccc7d944f58022001c006885710be0d2434d87ff0e5606140aa815b0666211a207c57d0af207642f6840f096f12dc13244cb882e18444c344178b1611dc90c42d58afa15e40ec84b704ca105c16a8868896f001c00681d90122475404b44178ae212dc2bd800d230e12d42ad81d904ca0b544758349082d12de008916a88df17042da819e88770b542be88690af2235c0388815081e15c4471857b0c1a001c00680970022076c21d8427081a385c46d90d7119a09cc67180b5111a05c40ac8db88877076400691870af615e4306840f05aa235c21b84b50572395c0f287410e7e1c243c28e93077e15ec2bc860d001a461c2078e4303b638942be82d510d223ac1a484b50572156c31f869b1a7223a43fd80ff0a3a410437390e8881f15f416a88690af615e446b8007001a025c2b89187057200440ec863f081e10ec216842b1a5637ac0be8eab1b6a0c940bb443b83b210ec2378c50887723ac2f788e711c6103421d88da88df3aac192868e8877184434443bb87761764627443983b2091c21bcdef084e37f220bc2b905bb490420b42d58ae210e421d863f0af615e4306857d0ab6076c0ec82cb05fa0c6418d8311086e221c4428867106621bc36383470d360a4c0e687fb10023e4c373915505ba0b54706443783b20b2c18883190876131c31f857b0af21834003800d0afa025c8c384b50572156c1a2846f0d361ffc395841700ea10dc4bc446f83b625ec464893f00ea07dc631443b8c7e15ec2bc857d0ab607642198345087625ec4d8807508c20d2c165839305fa0c6c199885f02aa148439344618ae23eca21dc5790af615f421983450c7e15c42ad85f512f210dc21cc34b1f6510de0ec82cb05fa0c6c42585210fc910d60ec8a708867221c2fa8876882f32146438c6f1d4e0612207c5c10b6a001c0cf83cb0afe190a1f1c3791dbd0f861c0866481a30a6c06843c387d245342cf8080800b04ac097852f00090eb60d4812a8753091c0f2422385e213fc1f483e7041608242f086170cd5087e10f822300a50e962c1835d03250e862918500873f368c2eb8dc88733122c24b8ebe872f25644ad85d2871f0d2c02940038006225a1b8c0030e350cee001924a861b000c834427580063a92134c00321390966001913284ab000c810424d800610e2125c0031609080e001871683af000c8ed41d580060e620e9c0031f1507460018432838f000c8cd419f8006132a0cec00304b105ce001850a82bf000c12a413b800643e209bc0031e7d04d6001909e8243000c858410580063dba078c00307c103160018f4e815f000c79e409f80063c7a045c0030ed9020600185ce80a7000c1d64049a3724634090831520b500ee0449152803f005c7864005862a054a001c13b0006074c0eb8005086e018c00f8081011d002e20f8f00800b000c23780050dca00ec024800b006a1b8c3cd8053083e04ec0e881d3013e0c94057808b16a102be27c85bd079a172424f85030dca136401a86df0eaa075c0e881d303aa2bdc50f826900de08f204fc0050dca00ec26c803525c500ee024800b0dca001401a86e30f36107c09d809f064a00ec29c855508262dea04fc049083e001400586e5006a1b8c3cd86df0ec204ec0e881d31e3a2dec5a9824d08223ac45c2844f22ed002e09d809f064a002a04fc13b0aa61b9420b809f16861e3c5a9409f800a1b942e485bd074a07441cb81d5226a1542005c557007500160eb81d1000a057c8b88a6e800b04ec0e881d3001614e40b983250092000c1d786e5013e00145a7878f0741001609d81d103a614e436f8761000605cc192841f075e1b940eb81d50e1e0204057878f056a0ae477480c505820012062c003075e3d9458a40af827607440e986e30f3605cc19286e503ae2d445708eb1152e10441358133017626e4565409f8dbe1d540018049086a07440e9813b001614e40b9832500a61c04057813a80a704ec04f8ab700a62ad4057c4610289014e09d809f156e1b940298ab909f217242de81d103a607541e6803509b2140c36f87610aae05cc5588325206a2bdc15a8aa701f2287a04fc049083e04ec04f806714de2a9437183e30f361c1c55a409f8dca04ec00181d703a2074c0ea809f00162ad429c870f02e62a1419280271d620f8c1359100813f1b94024841f027607440e980350dc61e6c045c4130a720412029c0030276154c55b80f10092107c5078a6f154a1b8c3cd8413082214e4227845109622ad41e183e48093000c024843b00a62a94045840f1df22a22045cacf14de1b9427c85c90b7a2b4c28184d90dc61e6c1b881d301022b4412584f5082601cc0388a4a80a710ec0248a6f0276055437284f90b9216f40eb81d30b9a014c55a8a7d013e067c0458ab90a0613641b886e3010211cc55b878b1452114487d83df14f2296c50c84850a3e2a52045cab514fa29bc09d86e50b7a))) (q (q (ReplayFast.packedGroup 6 0x61a265c211000e00342ba857b08360f2c240860109951206619842d1a55074610885ed001a07642c281d1090215fc2ba857b0b060b7420d82651a4a09242a341d185aa13e410885ed05aa07640e882dd04ca092446741d185aa24542c282110bda001c00681d9124e17bc2fa8923119e0aa4132826307360d641a6886d01221a3c2b88f07123217dc0e88d248bef076410885ed05aa233c13285bf03b603d4420815301aa014448983b91c0a404c6684585842217b400385850bee092407e901b099a0f2a300c5ed04a210ac07e45f78b0a08442f68007001a076416e82e10b9f15c42be80970b93024415385c904c50b76003800d03b2160c04b809106b60b722c2c2d509f315fc27c454791ba03e4434448185aa120427cc5790c91120610885ed05aa001c00681d9090213e40488097054e098c1a685850c9113e616a857d0c91120610885ed05aa17042da800d0c92067c263928d1c6231ac124842d01f907462df85b5001a07442a3841a87e3024416ec2a704c5084616a82110afa160c324421185aa08443508648842308441f886a105aa12044938007001a15e42b8868f08de233c04b8247001a461c25a83490ab6131c16e421189020fc435082110af215c430684f908df0d34344837b08dd13e6350858504230fc43508481042217dc2e784f9255a15cc34745cf85aa246449385bf0b6a01b40eb85cf0c0117de16a848112320fc43508927119e17dc1238601908203d434e44f983b20a9427c45f785aa12041089071122616fc18f8153009e206c242803907e21a8449383490ab6233c123824301a6423437e45c383b213e61a6826089031a8410884f90902001c16a86a1042217042da800d03b219248c385790ae2067c2e18097054a098c1a68fb28b87170c1608d2d1a7230dc123842701f9173e18f8007001a025c04882a5009e3bf2240c5bf0b6a076424045c398de091c2e180fc8b9b180c13244f98d42084416a85dd0c890fc610882d50ab621b41f886a1110e17742ef888510ea147418590590ef5120630386090ae6075c15285c904c10fc616a886d0d42221c1a188830ab619242bc88770902173c31242118d420842161c35b03b21804138c2a904c5084616a82c305c215c41f8892710da22d41a481cb041e084416a89270d8e156c344869b0ffa20043ed8f9304e223bc3098627124511be199815509f10fc62e682e10ae215e4161855b07e2083c10881df08de23ac43488d711c6072c34483430d8e156c2fb88e70c26184446688db04e609c42c58477081a3e4c3d284528bef0d0c31385cfa11a1f62237c007001a07641a6840f01220a9c956826287e32324433834307e211bc2e7834d0d121a6c1bd87ff06661cac0aa81848b9f001c006860d012e31ba237c06d048e11bc45845cd8b0a0b821f8c2c107e1172e23b840d08a50fc60ec88c910ce0fc434e8155065601b412388b91162142e1a68333072a0982161c2d50c920b5416188b511920d0c43385c10b6a156c0ed800d230e15e42b888bd11861a6c3ff872b0a160b04704819f098e381470584270a7e0612285c2c303b6142c1f844f985aa245449383490ab60cbc84587bd119e1ffc207872b00da0612161c4f905aa00440ed800d05860b842bc85710b960b046ce8e0d0c8a05dc0b8860d0c0e0d341bc82a90a89172e16a855b124e21b41a4869b0ffe1cac0c2806d048e233c20785c9869a1a3a170c2d50c910b0e27c82d502aa0b0c160832b10da24440be8649000e076c00685790ae21a241bd8333069a025c3068c6285870b542ad800703b600345968e0d1652192432284c7230e15e42b88e0b1c121834303853f055221fc4d48921068205f416180f30d36316442b87f51002024482189f706461d9c08180d5038e0d847c982e1051a24e491b890089f30b540ed84f90c92142e68a850b03b6003425a91870af218341208d1b098e3474900853f0d9e1d522c2c5710d1d13e62df85b5000e003428584f903ae025c12f858523b2181a2c2c2d50022076c0068d050c9219142b8817102ee0de42a2c67f00a5142e0ed8d1e89f30b5400881db001a341432485790ae218340bb846f869a103a1f8c8c90f8a219a16ac2d503b21a84321831d08de0fc225bca4d221911be5a4916287e3142c35084b705aa001c1e585850c1a11bc27c88d711a60fc42a385490a8a170c1958db9084e371a2e1ce35084e390a2a2c42d085638c41958db487e312dc35084f911d6142c434834908de234c16a88dd11ae1834003800d012e190c18e85bf0ab61a2c88687fb0ffe1e343958185030e055c2a580f5111a17bc41c88e72086054c09285db0c2200e447088d511b60f3c1f844f988de12dc350860d000e0034285809705aa16141e58545110e25ec4aa807509f2151c2dec1d90492154e626842518a115460ec84f5188113e62a5854909f115162378545128e142c43b82d50d42001c00684b7012e18342c2868b0a92154c2f889770c2615422a9c4f902ae226c86c854b097a208c0598551847223d22a5c32b18dd151625b86a10c1a001c006850b012e0b542c283cb057217d42a285470a9210e46248c6f0656152a237c34b0d4211ba2a5c1db09f231bc6318c85190e176415a8fd318fd142e35082d50c860c7427fc1d9239913e60ec8d9909eb091c1248c488997109461744bd80de) (ReplayFast.packedGroup 6 0x20fe3278eba89eb13d4620824f1b3120ee28c90868c970ae433784b50c951fee19185351da51fc61bc81c48fcf16bc0e0403b892a00ea3e4c01700c22c741ac80908f8b196475d47c38b2220fa068c48701a11efe3078df7049e313a307c249048e31fa185c30b0ce50f1620f85f50772183c1e28c768f6f0d2c1bb80528f4b18bc30c4797891e494a39fc53109160202387c73f01011a76387869d10191c6e16d8efa874f1c6c1d38bca8f230044003800d10751c6e0ed871b05be2ffa3c6c93103e623e2313c62710851dee4048737221d1dbe31a85e68edb18d430e4767835204a23adc6350c311d4e2d386188e9f122c39fc48d0bcd1ca624d86188e4f0b6438ecd6f09ae35ca38dc2db05ae2fca34ec045109110e630388b5119222f446288b110ce17bc21c869c8e2f076438d82d90e2e2f9a38dc1db03b22f641608bb28e2f0b0416c8bbe8e1f010402388208e03169c344451b8a36147c4ae469d81e61a7237ec1571a851bb616b82d91a051b962d485008da322dc08788c08d9f236c1e788e08d531aa449a810711411aa6084810f11251a6e43a887d079e21e2335c0f701e621ea2a9c5a50aa5198e6b18d6b09ae359a313c83703e620f2300c5a90252141a194c3290b361802312c1db06264172300c32b0bef068c3768eba8b9f16542cd89a08b93076416544f38bb213ca27dc2491f0513ce279859f0b7203f42db809f0b5a169427d80110b9204bc21783e71b0d172600881db05f204ac18a858585ea15ee1ba869089f713cc2dc80fd0b6e027c2cf857b0bb2161427d846b1c7d1616139846b19d915ee23884f38022076c2a384f307d215ec2c285a30b5e06dc0d884b305f2172416b89351272173c6e1853f1ccd173e16b84d91b9a0cac36886208b93151c2c281b709e60fa4230458589e60fa42a3800d0186120421b81db09e600342a380c309020be4135857b0136161c16b88931db20d9c19581a50e6e202475d86b9128115ee27983e90b0513ce2a3800d03b216742d485a7018609ac27984fb1bce1a44192823f0d121d3430c86930f9a188c3178e4b0ab709242fc44fb85ae40ec76c44f3801a151c2d480c304d602f415085a70b3a1a44344832506ee0d4411f85bb0eaa1d4c3d68e930ab613ec27982cd0bb20adc71f455b885e0f9421bc4371b0d13ce2d484d1002213ec279812906360c8c2ad857a8b07176471f457b8bb2399a2add1310949151e0ed85470b3a169c2ad861905460a1c1bb86908ab7151c2a9c5a70c41151e2a386b90c41151e2ec83e919da09cc71f85b703b639d42a382f91b0e0b5c49a85530b46224c084814f1085154e71f8ed9064a1ae4348454783b613e42d781b922de1862265c011099513e600881db02561204097862109e30c5482e44cd853e0a1a265c52b0a4a12ba263c0fd07ce0f942d284590101120600881db025641ac097446f8a7e0cac863442f83b635ac21784618bb2361a21bc1db0bb235aa217c42f01fa10dc6c5846107f20202230c01109e20fa42cf84b2886f076c6b5843700520ff45e5443787ea35fc371925d1a0510be0ed8d6b0bb20fec6c3440f848e41421ddc489012503e607c80f710650b862a388ce85bb076418d8ec485ab124480242bd802204b40ec899113162144499810f214d08461528efc830f26141e7896482fb491c0e140fd800e00340ec818705ba15e42bd857d230e0b8410880970c1a05f407e897b11d601d462a840f0aa505f616e857b0af20b84108860d000e00342be8097230e061c0ec887710d210cc62a84cd086d03f61dd82dd0af615e417082110c1a061c0ec84cd01fa10bc6f240fd85ba07641dd84cd05aa0d0c2bd857905c208443068007001a15f404b9187030e156c21784370d3603f440082451a26076c0ec82dd0af615e417082110c1a061c6ec83bb03960b541a186c70afa15c4008800d057a03cc0be8d99109605c47c982dd0af615e417082110c1a0c940c381d90f1e356c09182d3125d10be1708211001a0b748c38579030e076412788d7085a10ac6f543bb85ba15ec2bc82e104221834003800d0afa025c8c384b5030e076c0ec8c4b18a231542078c4d0aa6131c1dd8c52881f133416e421185ba15f42bd85790ae20b542ad8211069a17b4303840f0d1201b41bd833302aa1184308842f10f2221c43b840d0b160d0c3db442f88c20b742bd857905aa156c1a081850e521cac3ce87ff0f7a25ec4c3840d08ee10ba230c2dd0afa15ec2b882d50ab626a443f834321110b8623082dd8d420b82138c1d904e10b5635082d505ba19221f8cd13049e30a216ec5710d1e0b542be886d0af215c449382dd0bda11bc30642dd85aa15f44368579122a061c003800d03b2084446780970bea01d462a4211800e00340ec8265069a0fc20c3c2d5000e00340ec82110bda061c16e8249119e099424085710af215f42e4448185aa192416ec187042217b416a8007001a07642bf85750af60b7448a841b0796099446782510b7907465268182830f0b5427c82110bda061c16e8007001a07642e782110bda061c16e82e0830f084412481d1058217b416a81d904ca03f426588eb0bde239c0c3864903b217b4132857d10d200348c380fd186612f440a90851df212020c3c1d9042217b4132824901fa074416084cb11d60afc16a855b0c0219242be8869096e)) (q (ReplayFast.packedGroup 6 0x20d44ef8891066e0bfc1588b571c1e379c7c982890486083c446888b058611ec02788a9053620421e1c0fd078520ee008800d000e22540ed82f9112635dc158864111211fee93d8011000e0034240812f0256223c18a83710d16225411c888d0acb0b0c30d4369915e228493d801103b612d4257856506d21a4445284a10f8a0be43e3d01906e11f16450801103b604bc44986591c9218ae71582d71b1515963458f5f0cfe12d40ec8b490c910dc60ed862a86d3004445088af000e0034342889506d20dc4455864f0f8a201c373883b112215948aa88348acb12d416e4371915e004400680070d0a2254450927b03b6076433f83710cb2224c17c82f509020e441ca888f0d3e098c11c888c86e318f44488011001a001c3428895096a12bc450927b06e204bc44982b11aee392435484d9106a38fc27cd17f0ff50dc645788a10b26004400680070d0a22541b48ebb1012143c362927b03b60be4095853509f2167c07e83710102226c23a848f0aca1f1c40848b391de22cc4fe82990526241416188cc93fb23cc83f88b293f323b44fbc2391219139627287b50e6517de2e783730bed17d62f985f5135d27ce20289f68f17117404047778d961b244d646bd870a0ddc345431d8b460de40b681c2811b1a7c321808d25320c7435e46ad8d1e1684345431d86a60c743c5462b86ea0bd20f3c5910fee079a21dc55d0875166e0cc84d10d520454421443d8b7e1714222438f8b3649fc356408d8c5e02320f3c1cf0a221dda046c69f2532190c18e86bd075e0ecc303808d24a2057c31585e7092211142b9916306f63322046c69f0c8619f404686bd25320c7434f860703ce071c12b81d71fd2167c1c741e78d3e181c1a982611dda0e5414e85e70c363e34245809f199a458a046d2990d7a0d4c34f8643063a27cc303843d13f202344fe914a811b0d4c04581e7011927f6009800f02be18ac867837b070e05ba046c013001e0e541bd838704c202340b749f9875e0ecc34f868b19920cc42b981c7088910f634f864325320c7435e835313e6181c248843d202127ce34f82a9018a496402949ef8ae6167404049ed801e030c05e82a10f6d1af634f805e871f33248a286bd071d27ae2b9859f1de1279e29a9043025e168c040478b9ec20b2a0a0d1550a423d340a043dfa5623d448ba42ed8dc61e2c3cd83df23150b9e17682e700a5278e00b8e7893c3306c1278cc093bf0c6c82d49dd83b2276c2e940c980ca00740ec80c90029276e1d88d63075e35844ee8d690baa35ac1d98d65084a276c1da8d670cea49f425a9179100927764ed83b11ac617546b5869f2239276e1d88d632582276c6a88cf913ba35a416382c90cea0ec46b183b31aca18bc75a823103ce08ac5e1860b00a600ac20f8fe9089e3fea4eec3b51ace0ebc6b084bb0762358c1d98d65084a17544028d6b0cea45e24edc3b51ace0ebc6b083b11ac617546b589db097633e24edc67505720ebc6b089db1ad227c45038eb493b70ebc6b082b9076635947968b7493b3018406a90c293af00ac36f49d58d3e1a8422449d18d3e18224e7c3832169272667e89c91a05273605a81c48eef12143bb49cb879e029467649c989ae34022b3c9c91396159c2b48a589397272452b856f14f527262b2856b0ada29724e3c32f0d1527161d883b3016a11ca4b4c0b321a106ee007847103760a1406147c7839e1f1a4aec57f12b9257e2cf86208c030ed400983b10c0125762ff84428f3b03cc07a89188ddb1bb467d45b383b60be44b4895d122624b4424895f01ee043c32c8d02897f11fc2b284be8a2f1b1477944318aca145c2d9879d0861270e642824918a127061b98eba896f12dc0c249bf8a4a149c4f849bd8b72171428149bb892602024d8c34b236a2c044d849b9884a3a2c209413d852a04f24dbc09122ba024a4d8d0ff00a51c3624584990179008601081d4816f123c05b411b839a072401a84d90dae1c3408d4267a182099a4d4cebf0c420a8c91b498b97a610945ea49858a7e1e643d6922e92b717546094095812a18343d883a488530184214492387663cd23b5cce319ca0fbc66f47198b8a3bda024c2270091035e03081a901da035c02980c51aa5035e030827d01ae02ea1efc3df09421052196c33705621dc43b5832c88070c0c087814087ef0ddc090424d869609321b8c59f09120202125c5a506e1006e00d917f1d2e0fdc4e185230af2169458980808163076412585d280ff14b495e4049840e0ebc201801b1d2e3be4024805b092a1c64058807f12452566213903292a30e441ce8286816f02dc8d2494382e21fc40bb492787da084c7a2483f81b602f23f3c3e9229a027a3ebc3870fcd1f162c9883e8f87164c3e24725855a0c4c029462d81ea15a43928182827b3dac037813c82a31acc30d405180a2054223cc4790f85085605a90e6808b18b4022821488f70c7c11b429188f60a443eb84548b1b16341b786511d76407c33841858ade0d240c249238542039a38dc6ed0e3633e2462c6072292182a461c52501011c0e1ba81208dff121428f8043061203cc37f40d1a1ea1c0c0684897802616b42d2812a910f003c7c8487f8bce178c14f887b8642014a439c1cb0ade41e43de44bf8a2e0ee425f461f855e187a200c4011dfd19e633c808090e32024357486386ce0692423c4690891) (q (ReplayFast.packedGroup 6 0x440ed81d902061204097812b062a0dc417a868b06c20e441ca869f04c6047c0b582bb0c7a090c48842bb82d6072412188f311a60a2c19f8a3d0a2e20241838737117243b477e804f103d090e19581a30e6e21c20b5c9f912ad047e08f816b0c9e27dc4ab416b92a608e448440fb8152175407d411f91da193c47440fb81f602a40a1927b01fa076c08f82f902d60f9c1f4820f0342042439f84f90d121a7c22f859b1aea0fbc6b8420f8c9e194c4a041a19366196449e416b83b60be46b781130b36250432790431279047e93d801103b60764240812f02560c541b882f50d161a441c883950a720aec6ef811f0d3e38f413182491199047e0ed8e0701fa09cc669862108e211742278469010238e40a4841525be2fda07dc0a924f6004407d811f090204bc09588fd062a0dc4345894b04721594470411f934203f40ed82f9126a1944089899b07ce0fa4235873e8227076c6b782df1c0d04261f38531078503ee2ea80a98286173c93d801103b602a470780fb025e35dc3548109022a0b4442989a11382201c37381131076160a089c50d0a6a19c44cd4109815249ec00880fb025e35dc0a189350b3604246d88faf1c92136471f83e70a6620ea084d27b028602a407d8011025e35dc0848941126a166c0aa811110de056449c8685057624fc71f856f09b2134c3888e4908ea499c078411181fa46da084c9350b361a2c348892b057638fc26c8e491f5e36c40ab83a510dd03ee93d80a903b6004417c812b062a0dc4348801102560aec71f81db0bb2383a054c14324f6004405480fb069a076c17c8935041e044c59a40fb802205ac257814324f603f400381db059a04bc31580fb020e045416b88530212058c0cd8e19199e0f2c77f841f092214cc76580811c4e153423385b08213050c2e7927b01520c9400882cd025e03ec08a89a11382202439b81d903b60b5c6ed811106da072488786dd1d623a4c1378243056902a693d801102d6050c05482cd025e04244a5811501f5042615880fb020e0454429891d20860b7207dc1db085e35ac1f3846081531a2c93d811f015203ec084869f1cdd04260ec91bb1bfd03ee08f927b015207646ff82c11a7502a693d816b0d220afc29c81430b9e03f40ec80a901f613cc084876105660ae40d086470bb237e41f3873f07d10aee1f38533078506862e786910a7204243b082b706ce0acc19b87d10eaa1a2c34981c905760b040d0808d1a7d068612492570bfa17e413684231d6d04263d686df0952129c019802f006e143c27281a081f749ec0a1801102d61a4405482bf0a72076c00681d91bb636a40b7817b1a420b0415987610e121eb407d84a9026204240958d6a857f004425781db1c56176473383e707f60f0a08fc6910aae050c93d81db03b202a46cd8da9057e047c13985f71a9e120448642bf8d22155c93d801102d612bc6e681db1b5214e40a185cf001a32cc9678dc3057e218c39b88091382250417c848125550afe4ab91290bed02a62e781db065624ac4ab82b705f20dcc4e087610206120440486df11e61cdc05481a682d7050c2e7801102d60afc3458369025e250449a89c11012202c401873712560ca42cd89df121e0cdc1b986c503920cac887809b20b60bf418f8e751f2609bc4594369857e1a4429c868b02d612d40a1927b0022076c17c8103090204ac18a82f50c760d841c8839506d20fdc195895711e609cc1c743f783b607646ed832b0d3e38b4131824911a50da62e785f7034626844d987330a261b9c3da84e3094e1ebc3b1908705650afe93d8011057e0d363e3812e857f0c940b5814324f6083c0b5927b03b60be40a189350b36277c48781d90f1e376c1608d2084870aec15f8516841f173c0ed82f912822704404873706e635ac2fb81a702aa026c139836911e105ae0a181c924f600440ed82cd06da04bc10789a1022a35ac16783f702d605541a688ed03b23574124824315fe100c4da834720c61a5a1a6c1db1ad600340ec834d199a0e4c1ca837704c224340f98273119632947a38efc880707646ae83510d3e0ccc6c68395049240720b5c9a10b9e353c0d187310e661fdc373816b0c76100c4d9416b8d1226d40b5910d11110fde345895705621904494420f8b9e076c4e088070dce0fdc6b5820f059e0ca4345894b0c76254c201c5130ce10fde0ed81d9020e045416b88531bb6277c3e2891c841f173c4e088090e6e0db40ed81d91ad635742fb81a702aa026c139820f06d21f14477436983b60ddc4a88332841f07641a5833307260b2a0a1d27b03b6076445088af06d2227c3fd82f911260dbc32c87c3100e1c5423d8593041e20d435485150606100c0a18d6b1aba084c160888b11220c645a4420fa4f622bc1b4889f0ff611ec2c988a103b60be4449836f0f86202c32c86c513be224444a81db05f2224c17f81d915fa35ac6ae82bf1f2609b4121820f111e2234445831f07ed225645081db05f2224c32c81d905ae376c3e2c2c10e35164e19288a103b60be4449836f0f86202432c86c50b2600445ab8d770d5220d4297883b1c7e136426987c51f5e42f425980f11b62391429c868508ea431c8d588ac9077076c70780fd229a0fa404084f308be391223dc8a1115e49ec0ed87fb05f2224c1b787c3101619641b4889f0d8a0044003800d03b21a2c44a883b0d52) (ReplayFast.packedGroup 6 0x2b4052881680ab02a435982bb02d605040848077229a171407d81db05f2090c08f831f1da600e402a804f02260454496881d0bc612344e589308227044c44988ab11320c142f18475091a22741e783f2857701dc054800d0e1a07cc30985e285331acc05441f3801a02ec24780c282d701dc0548141021245343598436828302a4008816a8227144c2888964821302a400881db0c9a042409784f1025504263268077229a11d407d80a90022076c17c8141093e3ebc85e84b3095e1a0434381090486137c26e84d503e60a640898dab112624ac0ab886e8533076416d8893127e24ac363886f02ae21cc0118dbc83e745841cd905a8213193432d8108834f122424686068213076c17c800d112624ac08489310c2e123c478881d0176028c8d4410991260d9c0ed81a7235202b408441a791261654006809b0e1a069c49687330a220f3c3da84e0828319340ed8077229a0a6407d4109814a23c440e838501ef0a84143407781f600440ed8109025e03dc0f983e7028214d4933866904de175c03b42998bae09ba03bc5350cd2076c008926707ce09bc003852f1dfe076403b8d771aba362c6bf89c905ba12ec160891880ef001c2978eff0022499c01985d91cce394c71f807705ae398c496893307721284748426f8cc609bc71084d91c5505060a080a884df136c26f8e1c84db0b6416f871c83e703dc05480fd0a6609ba0c3c1db0cc61c9c21740f7815203f407b83e707f61f9a07bc0a9021209b407d8243002204bc0f982bb03e60a6407b85e30152042413680fb0486004409781db057e0af40c38d62857f0a6407b85e30152042407d8243002204bc0c38d6e857b0b646c381878c22061a15dc1db0ca611846b541f38212210c14c893d01f603dc49685e90bc608340548243002204bc0f98611126107ce0ec83cf1ade355458b86ea828303f413740f7853202a407e80f70d021684040852b0c8503de07d81090486076c054826d002204bc0788663053203f4003800d03b20aec13a841d083614ac20084070c2e107c07b82bf074e0af42508857134e2404181865303e635dc0a08d5c857b264415e88510ca60c141098d77028305047a08d7e81ef076c33181d9112624e449980f709420ae46ac8d831af6249c5e442bb83b6198c07e800d03b210bc38e82d9112624e415d809f0c2e16ac30884730a56101c2f280bb01ee0c641558eee857f362c16c8d728577076c33180fd000e076444989310d7202042958401080e24cc07b84a1057235646c48d831af62f242068926853302a407e867d04df1ae4040426d81fa1ad433c866881e3004425984cb01e1090e2cd86a910690426054801103b6090c18a812b0211090e054838101fa00440ed82f305ea04ac35a865f0102068e2998fd081f702a400880fb02d704bc0ed838102560c540aec6b305e9047e2f484970bc903ee05486b3034603ec4a5801103b600340ec82f9126a047c4cd815d02d60ac448e832b048647340b7416b823e266c0ae81db1aee175c6af415d83b60be40b5411f83b60be449a80fb129622840548011001a09b41378681132605e408f815d24d109be33786451142076c17c8935020e214c33789df0c8509b60d180fb129622840548011001a09b4340826f053213fc0b786fd10f90a66337864484df076c17c893512962284008800d0562247427f816f10fa055c121426d83b60be449a894b11420044006899302f2047c0ae82439a820b646a741a3914203ec4a58367039202a417e867f1336090c42981a3123a0c64460826f04da0ce419e88e1133e0a4e16185e484df0a3414c88fd0c26265a136c5210d923e4c3f78672834702a40ed8109057219fc07d894b015224d433481a2848719fc07d894b01520c5418d89350cd224740d1c2b1023e050e3408644823f252c450801103b600344c9817902ba36c46a182df1b3903ee45080a906f61a1c4c981a30b1e1a0c4cf856101f6266c33f91e3126a0db40a1891d06860bfc08f41438696172207dc0fb114202a41bd86871326068c2c78683133e15840a189350d520db418288530486047c19a83430b92247208fc6c70392076c34c87f510021cbc7c981a50512026c137811e84871b1c0e481db06360c7c48e88c106861a643fa88010e5e3e4c0d2828d0526026c47e8a8111c105ae354904310a503ee45080a906f61a1c4c981a30d06267c0a1893501f605aa0d1c15502b20ccc1a7887c82d70db42c7856103461cc439987f70f721da434c86950a860e2c1f782e28287076c084c6b305f103ee1b682cd0d0e264c341837b01f60424167858f133e15841928143123a0d2c199815503460ad4398875d0fee39dc34c83470479050e4cf86c70392076c15c83430c8a1a6433f87f510021cbc7c981a7051209b404d811f80a6254447e410983b63b0c6b540fb85b2076c00886870966359c0ec8d510d060c9407e80fb05721924322852d0fce4a9207dc2b50ec21d743d68e77094a454425a808d1ad102a693d80a9021203ec4d081db05f2195c49a40fb828604244d0837301f6173c93d8011020604bc095831506e2090c4a5410981f602a493d811f0caa076c17c820f034200444a082d905b605ac494863d0c7e1a2425781090cc505ae0ec81db0f8a354207bc1db05f224cc487859b108603dc4e4411f81f602a40a185cf24f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264c4bf83f112e110060e681db04de1e34162893d127224bc1f8c6c9082d061e008812d030d0e5e1cd80fd0325083e0cf839b0726015400883fb0626083c1c58fb7074e48fa107c67f0632191c07d805501fa16bc040852b0bc5061e41b88b711821b440c3419f8cfe03ec02a80fd072e067c188820f0b5a0fc404043fb8cfe17921fbc85b107217c442f43f187e2191a1f9cb9107de2e52107c19f06220e5c1cd867f01f6015407e820f1f6e191c1d383cf87e202021d3c5a30b5e1a4207cc0f90cd62142107c67f2136015433f819f06220e8c1c981db05f206a4143820f0c41067e1cd83a3072601540ed83cf072e07641cd83a304c60e4c07d805501fa0044003800d010248fc1d3814507e60fdc295805d01d6025c0cf844287ef0044096839300aa07141f980b3247e0e9c33f864305a218821f9c0550726004491f83a7028a0fa47d7812d038a03ec07e80810cfe0e5c0ec839b0746098c003800d011e015c05f844905360fcc29583cb0cd2179430981a1187e30e46448b9518f247bc64043f38cfe17a21d3c39701f603f4040867f074e190c1f8c52b0bd10e9e0ec83970cfe001c008812d072601540e280b500ae00341cd83a304c6023c05c923f01f603f4040866903b60b440d083a7089a0a6c6328c3f18722e540998626874f19fc8044397872601540088313025a0e5c1d385ad13990e9e1cd83a300aa0e4c0ed83a7079f168c2d7869106660f1e0d8828721650e9e00381d907360e8c131800d00aa03ec0088397074e025c189839301fa020491f81450886067c20043c383b62474487826d04dd0e9e1d1823501d50e5e003801106320c4c096867f0cd208340ec839b0746098c1c980fb00aa076c006808f074e16b40e283c305360e5c0d08c7118ae319461f8c3905ae2c5a1e1c0fd108d0e9e006800703b20e6c1d18263011e0e4c07d805501fa0e9c224841d028a15340e043a787d2003400381d907360e8c131808f0cfe19a402a81db05360e5c0d08c650bb232021cbc7d7041f0b4432240fb841e123407d875a871f0e6c1c9868b0d1205b4199420f81f6083c02a42cf859e213a1c6c38b07490d360ec839124890a6e1a6829b11ad0d860ec83608717059c0b28690841f076c30d861908ba0e0c2458287053e179a0d0c20f0342266a1b8c2c10e89083e10789a10ca224d207dc6b301f50b3e0ec885310920b3c41c434390d2233c0798838865b31241a3854b11710a6e1a6834310d1056e47388d110d2234c40a88cf11c61b2c14d83630396056c19643698c160034003808f002205dc0ec84f5069a270c1b3853f190e0924629436792ea253c4d285f30a950d361b3806f06990d9e407807310ed0d861f88247049230da1afc81d0562207a14cc16705310d361a18822821317d4084434783b607646318c5504262e4a1a1c4bd00ea205215dc1d904ca0aec4c3433d902a010c41c432983b221a434d87be857707644cf88eb059e259a14cc1650d1d042647385ef11d503ee02a838701f6126c14c40fb81f60e6c02a914d000e0034084848d0926125c309863104e2106404983c7017e43647d78307057623844b8897f11fa01cc05385bd18490aee006841903b20aec46a88db119a1b3c0538ced19d6008c67342bb800e0f1c006841903b21efc15d8397079e25aa15dc0730b7a0aea183c1d9104e20544128821059f0f3c3df42c5821e061a084c0fb0212004434084b30cfe17142f285e306320ffc93c4115822a17cc4a384911289079e0118be4822b0ce414d81cf05621b543b887db0eca3ccc12482c4821303ec33f86450632047a07dc5b900aa0e1c00881db05ea18d414c80fb21b248fc04d845d01ba014c08486a3059e453423a80fd03b6076424885e7046e00e408a877303220d541a7806d03ce034406689971306258c37d879f08f1079e3048827103a20b44188825103e208440a881b079e17c41588e3c822b04540f3882d101e20c441288210d96072c2b7910d0b22144483c41e781a2220c4d7898312c615bc88686c703cd091640784b7106103ee02a83870c6a0a640ed82450912124416a861d0bce0a7c14381a901f5091602a83870c6a0a64003800d03b2091417180530d460d64303809104c90b8e14e82a50e9e1db2122c055070e18d414c80070f6209140b3810501fa0e740cb42df8bb2318a167c9f30939091602a838705a2091215ec6350bca178c14f848b0ed90916003800d012e18d43058faf02aa015414c914d08ea076408a82bd048a0b6c43b880f10d210cc16742db896e443425e87fd1fe220b2122c1550c6a0a241c68053018a04241af863f0ace1a643fe87ff0fb61cac16d8185097a091440a42db910643d44074299891e0a64059861c85a3004400686830d0205da15ec60b03b226bc418897b057a23aa167c7bf00e60aea15fc36306590af603985f30f7e0aee64584d7190d0a660ed848f01ee1872121c6e90f461f6c067845308563cca0e8c2d322cd05ae2e5855f1fc5050622e800d017e126c30e40dd88ba003413e80dd017d04564cb8827133e43d443e87d90fee4432084c63503b607642f285e3080a08da07dc00703b607642f382372086016203bd10d0ade074202ac1db01f601dc8a681090282015414c82f9086e410c121411383b600340ec829f046e20fc14340a98152223c05388108153) (ReplayFast.packedGroup 6 0x43e02a85a9037e439c3f88b7081f701542d480fd01f503c602a85a901fa076c09382f901e203ee2928399010103c602a812703b60be41bf82f3062619842f4407588b60f9202ac0fd03b6015407d80f1021e02040a5853500ea0dfc0e74075834201d4087805501fa00440be812d0fae48c40d184692465052e02a80f12136052c0d0807501f603f40878081002207640c3820f0d463edc16586470a5e05f409684690fae48ca107c01103b2190c322852f05960e4491f4187830e068e3eb91ad0381068607d80fd021e020400884c3095d04f601c8047008622d440d82ab1df901d602a807507160e1c078813d06b2014c1528299058603ec07e810f0102068429885e68343015403a838b070e03c409e835900a60a94149829880eb04f407d80fd021e020407881d900ea14c4295914b0c8d01d602a807507ce083c07d80fd021e02040d1852d034208e405a80f1027a001c02c826d842217a20d0c0f100aa00440ed81ab034204b20d1c20f01f603f4087808101e2015400881db0a6e068c0d5812d039f19dc17a41a3827a03c4107800700ea01541f38239016a016410885e70c220a2a09ec0fb01fa043c040813d039e14d40d141cf8022043c02a813d01f606ac07e808101e2076c096846505e9068684d82f4827b03ec07e810f0102468c07d80fd021e020407881d9027a14c4295815d9d8a191a09ec1db01e201540ae8239035e0bcc761820f001a001c0ae807500aa08e405a808f1f5e03ec07e810f010203c400881d9029606842968eff058a05dc19782cb027a0a6c25c843c827b001c02c800d011e076c0e7826d027a0f0c07c871b18590b1600380fb01fa043c040807500aa057411c80b5034214b477f80f10296083c02c800d011e3ebc0ed8557088a0a6c0e7826d058a3c2c09ec86f11a224b4499881d090a03d42b4804302790b162ea8c3c847301d408780fb0022003423985571285068602a823901e2052c0d0820f01f603f408780810a6e12d40ae8faf000e00340ec808f00b20b3c165826d066a0b146ae8d7713f6340a162c2c505b90cd6419883900de203216ec1db17e6176460642c5826634f481a8d3484db073c61f8b95026630e211cc37100e9083e07d80fd021e0204297853505ba191a0aec0fb01fa043c04080f100aa0aec0ae85350a5e1724323415d80aa0e2c0b28167066a03ec07e810f01020574295853100aa0e2c1c380f10576014c144816502ce01d47d781db035202d405c82f30cd23e3c308820f0eee1e4413682c511c2252c11c88fc84db24d4468892b11e224ec49c881d12660ce41b285890aba121c39141cf83b6214c421826d04dd07360e781cc82bb01541c5807501f603f4087808102ba14b41b8c6110bc5057607d80fd021e02040ae8536839b0734406433581e2015400890e710ca052c0964329833e014a183c613017d0aee1ae829880eb01d40aec0fb01fa043c33e808080eb076c02a815d035e03c40d482f3028a3ebc0aa80fb01fa043c040850d000e0c1c15d838b059e014c2148b5d0d3e275403a899b10fa26844bf88e106e225c2167c6a3138d0aee18381db00aa05740d780f107d203ec07e810f010214340ec819f018a014c08283350d46059c32286430a5e14ac1c782371fde178c59f82cf06520aec309856f041e0c3c3f2438f81f6043c02a815d035e03c40cf80530d46190c07e83ce860f01540ae81af01e2067c029835b06a61912145c2c30552031434541cb8d4a1a2a03ac3e903b619a413781a10a1a001c0068097071e0c1c14d80b3039623a4442807512f1072e003800d012e0fa40ed826f060e143436483050516236c43488cd11ae23b42cb81cb06d611dc2b68f1a85170fa40ec87bf05161a6c29982c510650a2e0e5834500ea25ac47a897d0b2e0dac1458516871f24f4498894110de234449783718d92165c23b8a9484db09b4183cc3f05ae31c2107c90912a608e4474419f801a09f481f415d81f603f4087808100aa067c873815d0246061a0aec055033e439c1c380f10022076c0ae812c833f076c0cf89a90cd9071607c879d1081067e02a80fb01fa043c04080f10296061c8d681c4830f004409690810a6a3f420a5c1db1e45043e07880fb00aa03f4008800703b600342d685a30b5e0e9c1f4841d09661a241bc8351066605942dd81b1035a0a24179866d021e068431e863b0d3e0f0c82186190bb60abc1618eff0b66023c2218329060e0b3c14d86fe821f186407e8007001a0abc161808f021e0a6c2ff8448821f076c2a38c6481e303ec02a80fd03b60e4c1d180f10296061c299810e830f03c433f831f0bd1052e078839b072603ec02a80fd1f6e0e9c040814b0381043e1e3808081e303c402a810f0d3e0e3a087c0f101f6015407e85af0102043c295808c821f19fc4f880f18cfe0e6c1d1839301f6015407e8011001a0764131819f041e426c0c385af0c261844078808106260c642ef850d025a48fc87381551f5e059c0b28145017e475c3c881cd06e2043c1f84371927a24e449786c9082e24c2087c3e903b609bc0ec826d021e361c6ae8d7706e21bb20c3c055071a0e3a078c0fb0cfe083c2f480f12136067c02a80fd0022076c2d786130c2202041f4850d0a5640241cb815502ce05142218647062204b40c3840110a6189c137440187d2073420083f19336)) (q (ReplayFast.packedGroup 6 0x1dbc12a4045808601040038059039a03c402a85a90ba2076c0ec8843109220344198047107209942f6806f10820bfc1a080451ec6170c1cd86a5108a08dc42f8363106e1b1c3de829720c5011614482a5053a0aa441b8627008a216a037c1d906a610d41304047909220342428833000e01640e6806f00e2033c41b869d0602011a067c1db03b20c6421a823680e32034419806f052a09044248485000e01640e68841022a1a7441b80711dfa0e4c1cd867f03863edc42e809b108a1b2406786e90da901c61ce829f1f6e1e42021c041000e016407881db03b20554038867f00e6010c421880d1066210417f834101a6090414a806f022a1a7441b85dd046e0a7c42d883d0d960dac0bf862901f218ec1fb40d38086001c020807100e601640ec883901a6099434f8b5c8087001c020807100e6015402c80f10086034c5ae867500aa149c0aa80f10b52076431d869f20de146c132850511a2233c43488dd02060c0c1a0862c81a701542d480fd0a4e020423a867f02aa010400881db001a076432e82d1098e19243b786350dca084411b860903a6132443488eb0512111c16d407380aa149c2d4863d0c7e2d74837865d098e1402021c5a901fa149c04084750cfe001c02c81cd0086244c487886d103604f4181806f008f2a1c06940438cfe05540038059008e010c43a806f1041010e2d480fd0a4e0204120829b0912124c19f830908ea07340d1851f00e6010c037818703421c5c43c888305a60b6432e8ef5111101ce19f8155101e20b441280f30d9607141af816d1056158c2c58ee70305011e19f8309000e01640ed81d901f6068c08a80470086204c407823701e60a24039411583b2061c5c482c1170d03ee19f830903b624b443a882101e60a54039caa9038a30ac169817e80e30554020800700b203c42e881db00e604540388f29055a0e6c18c8f63028603ec4b28849125a21d4410891300de03cc0e2811f185503ee078804102aa01cc08a8071000e016479483190ba20ab41cd8f630286049c42e882f110a03ec49282950dfd049e0788041000e01640aa8073022a01c479482fd06321744156839b1ec6050c0d181cd0d9214740ad81cf101a0cd44208295057e21140b688570b1a21841688126839f076c0ec8043101e206c07981c5023e30ac1238d0c838b076461682471a1d068e421881d10de243c07987ce82b706840c3851d0d9207340ad880d1066121406941a183b607645ec82471715061e0ec8bdb048e2e320adc2d705b246420a1c00700b2076c46888e911aa0d0c41c833d17662ed408fc2d70dd501c60038059039a076446388b7117620dc40988670d920c3c021848501a622c4038826481a7076c1a2829500de034c5c581d1171901c62f682c30c06232445e856b06921ef4038872c822b010488840fb83b220bc442807100de25e42e688e880e7178c020c05501fa02bc2d485250102125c30e80550b5203f4292808101f601cc0d481ab0082076c15e828680e706840a1807300aa16a407e85250102125c0208777030e03ec092800d015e124420c847507d603c40ec811f1f6e1a3c348838721b2026c05f88c522920a6c0ad864709ea270c1b483670992083c0cf82390516014c2de82fd125e045448a411f8b5203f42928081073a0e6c0d18efd023d068603980fd03220aec0cb41438082061c0a181a080e7015400680fd0b5214940408491092e001c04880730c0e0e34003800d00aa16a407e8525010212440498073092e181c2f6806d00821ddc07d8125039a11d405783870d0207140e1809b039e0a2c83b89ad10b6260c122897685170734417880d104a208c122c5210b1605aa11cc20f20ee20942068822841f260c2068976839f20ac83b89a4838b0e1c0ed81a902972a0430e4073800e003402a85a901fa14940408491012602441ac8497015e07640394041801a03f402a80af0b5214940408491092e001c0ec80410122024c1ac816900e7098c14e861c8083015407e80af0b5214940408491092e076402088c50c39010602a80fd015e16a42928081092e18640a5839d03b209940c3805501f6049400680fd015e16a429280810922106424b865d0c3a037420283ff0f961784839807321de0554837863b032e0a6c21c81c5008209120a5c1d904ca19fc0c3805501f6049400680fd015e16a429280810922106424b81db03463bf40d0865d070e014c30e83ff0d46254403981a903220a6c21c8347029607120d0c0550b5203f42928081092e02bc30c414b8cfe076407e80550b5203ec09281a31dfa099400680af0a4a02042488419092e0e1c02983ff0d46052c039418780aa03ec092800d01fa02bc2d485250102124420c8497000e076c0ec81870cfe18f430381a1012610d48be82cb0c7e0a6c1a583cb0d1619740d1861d1dfa0714039895103520cb40a5cf270212052a0e2c3f31725068e2928405010106860ec914a830f061c02a800d01fa02bc2d485250102124420c84970c320e1c0d086431d123b7c83041a180aa16a407e8525010202bc24b86191d7e0044320868109620fe4372418781f606a40d5805501fa02bc2d485250102125c0ed8435247101ce0ec8265107220dc4258073101903e607c81c510d901ce03985bd068d03ee02a85a901fa149404080fb07f214220a5c0411045049e42f84b71065) (ReplayFast.packedGroup 6 0x25e02a859d0f05011629385290cce04a4883404380aa03f40228043015e149424c80810b4e02a404540438086011404b80e100aa03f405985e30a4e034e04080b78b4a1d4a059c043008a025c02a80e101fa0b0c04580dc812f025c10880d3073619fc4f88270812f010c0228097016e02cc06c805501fa179c2f482c30a4e022c0404097808a038c020805501fa00340f980c30b4a025c04040e3854e3d0c074848f0c39034e108867f0bc5025e2938096808b015402285250a4e001c2948059012f025c2f440b383b62a0435e86bb01530b0c30c40978a4a149c10889bf0bc60e6c138404583b20114161835b012e0a7434f8262812f03f40ec861d0c36027c24482e302d2098a039c0bd08e21e2a022c04301fa001c00681d901160204022849323b202441ac863104c5011607e808b0102010c02081db001a01141a68073091202f40a54073801a0764021808b008a001c048835904c603f41718080808b075c3034043808203f40ed800d03b2099402186030c0a022c03980450102069c05e861d0d7a2a02039c04500e5022e02a859d0e0101ce0ec82650086181407e82a7092a170c3568080808b076413280430c06011402a404383b2099431781d904ca015446280430b4a1872038c0a9113a209405188f88087015407e80430102011629385250bc5010e0ec82650ba2181c1ad82e31ec501060228041000e03f402a85a900e601c4072849907ca171437780430116155475f850081171bbc4b4861c80e301140398043008201542d480fd000e00340458081092a01c404b8167016501c6022804100aa01cc0598041008a01542d480fd0116020424c83e501c6010c07885550a0614040d580710d020d6c2a2866680e3015404585a9008203f404084990086155424d8b5d00e2178a045c06d008a010c03980f100aa16a407e8007001a171428685230a4e14a406981550aaa059c07981030356039c04b8f87007204ec04580f901ee0b442b380fb027e2174420864b10a103ee3898f4b1d721fb40c0886d0616221207bc04100e6033c022862081e716a488390e70ccd039e06980550a46001c2928eff008a051407e85c5011a110a069c055008a01cc02080b392d2464a022c07300860c7402080550b5203f4003800d091e02040728045214225a40e190d909d20e44345819313d6159404b4045800e03f402a85a9008201cc24780e5015e092c0408043001a155c0b3871909da085402289cf0c360b0c4ae8096808701cc02080550b5203f4021848f015e020429380b301a63d0c2f140b3800e03f402a85a9008201cc021848f01ca0204059838b010e08544fa84ed0e31034e00380fd00aa16a402080730086123c07280df010214a409d85270a4602cc008800d02ee034c06240dd81ba0202072c0810a520392021c07301ce01041c380551eea02cc2d480fd000e03cc7a182af027608d402140f381ce01cc0208387019e1872073c04100e61a441bc80cf0c41039607380e5055604ea067c1db01ed02ce03980550b52070c86c83790d2101ce02a8073016614a42928b3f0a4e148c067864681bb148c29386428167015403985230a4e02cc32140b5846a04ea059c0dd008202d4059838701e60d5c19440f380aa01cc29385230c8d0376020805500e616a400385c501fa14a42938523074603ac09d80d38632191a059c041016a02cc3104073808202cc02a85a901fa050404040438022003402980c5057605da020c0f100aa16a407e804100860494294808100e6034c03a91950a11034e0398055008614a409280f10b52043c87386670a0901ce02a8043024a410a022cb5d00aa16a43eb92310d15010e02080550b5203f4021804506aa034c33f852700e618f404083e30d160e1c86c80dd00a5034e020800700b20114067c7491f51011e0ed8c1d183e0b6461340458086010402a804707160114837864700e3149c32e84c70dc9011602a80430b52011419d835d008203f431d8197000e003403882d5012501c616185e2808f010c1d2804580860104003805900aa16a407e81db03b20a6432485230102191433f81110d16436406e82370edd010e020800700b201542d480fd001a07640218091011e011415486030926098c040839b0a4e09b2022c047054a179a021c0450082001c02c80cf008618f42f4404380aa16a4021804507c601040038059019e0034345868f21b2179c038864304aa3a242468493083101c607e85270102184c0a04047800e01c2022c045008e001c020807180b2076c0ec85e30cfe3baa022c0070086010402a85a901fa0034022852301021234249841924523a2403886450d463edc348830721b101c602a800d0b5203f429180810926123420c8e89002218ec3478689060e3b3a022c04501f202341b040478086010402a85a901fa00341ca81c3008e0ab415180bf091a020429385e8808f010c02a85a9072a070c02080fd0bc6149c06e8080808b01040228047054a0aa42f34045808a010c020800700b203c402a85a911a2235440a8869067a147c0378071019e0ae406980f5122e2372069c1d9175e2ed45d891c1177901c643481db03b20d0c4678bb3176a2ec4545834105a60ac47ab86da80df015407e869f011a3ddc30485231375011e020800700b217440ed81d904ca3d8c2e1839b0d4a08dc3478055011a))) (q (q (ReplayFast.packedGroup 6 0x87c10780d3042a36f2110c12d041a460210ac21104362f4c1f68215043a08dc8f9918f1a91087e1078211042a37242ea8dbd043608745e98fc7195e4384684420f847236541078db501a636f4126824b1b8e084410a8675043e089411092b90e86462c25a807105ce014c8de820a849b08340698dbd043f08448f98d49042a19d42f483eb043e463a125c2030422034c33a8227044a088431789f1238e05cc0298f0f0d56181a122c22707fa4a8a107cdc9042240f41074243836a02ea108c2110473001c7be42119b460e7c11c8d95042236d410a926b1b5a342416084bb252648ec92e8d49059a1c2c8fb844a84733dc41084237842a087e25d8d08843301c4165927c842f101431a85ea842b07046e242118bb236f2107c5d51b790276003809d140a364a04ec007009246e411382f11f8e080c6cc8ca71b2242ec1e68675013a45cc2f48d95092e184c30a8451084a174c93d896d076a478422142038c5e45ca0f9c0071606027434f867522ea02a488e85e90c7209341a583190cce1adc0294127800e049a0edd02f00b10766297852b00b101062ce804083a70b048e541d18b3a230a0d8c1b10179073e246861a839b32cc2288dc882fb17646ef412b82fa04aa0e4c45123d5071674485711dc604ba0d6c25d1eed03ae0d680808107122c04f404d85561254041804d01d5070e37b8e7a8383001c58141bf8af2133a0d3c0070139069683a874c83470b0491541a1842e0864029419f842e086410181978592014a07cce7f01f1065612387431f3906461fa8fc4830f03543e44185a4fa1f0495841838f7a29340c241818d4619120bfc2a510f505d600c81ea82d714fc7e584a282b70aa430d411782b6176408b415b98ca175462e4159824602ea0abc24902e9054e8238052829718cc30d414596ea10947d04143805e00dc6104141800e174a09fc2ed0772462a09ec3d30821049e00b8922823f12ec29f90aa822b0d2c76e41138b5204940e0411187623c62087c3190f6d030e03380c28213149428140fd8c92183425a90a880173e340058f7681f7087c10340f9881e3e648ac40f3a16606fa078c0f3006603c2079c0f3193200a45cc40f3805e00b407940f78a522cfa079c025178503c60168027173903a6012921081cf0c94072c53910c903662128b75077a12d41f583de81a7001c50240cf8c6e1792064c52b04b102ce14e82a123bd02be178812e81534374046404b8052012a03bc34900ed028e1d980c8812f16b44e2408b89262572043c0ed075901d6189870280e319d4321835724f901be11283fa80ab09941528482808f26f412a40438cda199c8f089bd0b52010629380808023175470c400d87060df4094400780aa001c29385230c8e190c351852503b21d241654007801a18d400680070136015407e8081012e154c0ed8042801b015407e80d3008e101400685b9000e026c30c86bb03b63afc02080711cea0bd402a80110f96413c284404780de179a006c06f00aa03f4006400780de015407e8007001b02bc2d2870e800f010402a80fd03b600340038047092602044f785a7012e03642a9826919920ddc8eb82a300e60a1a023c00700de015407e80b7010212442f3400780de010402a80fd001a001c0398047016e02a42f34047801a010400380c3050a03f4039819f00aa126c30980810b0e167404b808b0666014c0aa867f01e1001e02a80fd03b6001c0408097016e154c021c37722dd001e0218f77001a010407e800703b6076423a86351d7e186430e86bb1cea2544067828705ea024c1448075111a236c40a88e711ae23442cc8243008e0db439a829b034a05540ca407593c2091c1248c2480e3187424d807080df010402a80fd001a01d404385a501ca0204345869101e6123c246848908ae14e430d826b015e001c021800d01261a8c037805501fa076c26385e322ea18ec31e850120de065c14d80a3016617648a08c5e81bb0cac75840b383b21efc1708c308147076c6138c1f183a409c60c408780ea010402a80fd001a188430c829f0bba1d6c04085870b3a025c04580d901ba0ddc1998053013601cc0aa823501ce494c04380e880eb010402a80fd0022076c00685a70d761acc312808101460a7c30b828702261c3403a831f02521422051c0fd00aa169c040876d008203f402a85a7010207cc021806f0d66189435d8011000e00340ec80af0c22123c244845708b2024c7bd850902520c7c07b80530d4603ec14d8f1d01460d844e187bf01f21a1c1a580b30212306c1608c1e8213076c87d810905bd03e6020800d1e3a010c02a8f55095603e2051c8d1119a028c02340fb81fa0d3c0c885551ea903de00880410c4a03dc09440f98aa203ec2a580f90212226a07dc007128a25244aa83c5128d03e60ab84330a9503de18f823302a5039607e800d010203cc07280dd83b60372079c45d0e5201ca06ec3770999036602a85a50116037406c40f181ce03a644d897d0ef628f2073c0e901ce069439a87370f46202435789890b9626aa074c89d114a157c2e5840d23ce1e82073c1c907120dcc1b68989136626ac4a0847702d60c54290886081cb186c071c48d0c4103660208055002200342ce80d881bb0ddc310408b81160d4404b40d99e76025a059c891119e21b449081590aa1028e44680a3102902a629284990101) (ReplayFast.packedGroup 6 0x34c18341f9a4ea38e20b5c2390bb208040b581a7013a034c931832b0a7e175c0fc82d31cd21344359867516423a7a0fcc2c50c5e27440fc82410db508062ec816b034e0274931820101a6301c73085c70c5e09044e842c9a4ea3932100c1a7013a05ac9318327093e03c493a8d811cc218bc1648c7b259a127c10042c980da02a428589d082d717640d3809d01e208e4164816b05bb034c717416b8a7e0b74855842702d64a4411bc0d317ed05ae29f823702d50b7625d80d31a4508de0038d23097642ac20f823682d730b463484bb02d50b266928a451c610aee227841f1f1a490c7bb416b87fa45fc268816a851749d4697423780c2005c06a829b212a26dc048857d131d0806046869f0c5e133c2208606839b176469740f1a4d603c20a1ce4d18ea0b7460140f18472176410082c9034e073404e820103e20a2c11b80290066050c1d880f1003e069415d40f1974e0bfc07842bb98460bfc60b4143806600a46748ba3193e0ed414c81a5028508de145823704020b0c0e08c948517069c0e6809d046e080418482bb00c60c2c014830f19220a2c5cb430f83fe07e458b430b8586034c64842bb81a60aea0fac40f03ea456215dcc21048e109c15d41a583fa07e40d28a4e8613034c2ec8ce686030c043a043078382397a180c7850f5a0f041df84a50602129a181cbb9051634ba180c5890abe144423f9208840308dc139802f232e404c758874703ee077c158820084a3000437986e30fa610ac12885fd00ee01f217fc4f71f5d0bf635987e310c90b7e8a284c51eed08de2ec82df01a608da16fc5d90c5e0b7c359813685c72f1420841378d3e49ec6649175026e181a170c08d0d3e3c2430342df81a64aba16ec06305150b6e0d380d31c7107360e081cc81c71acc071815085ab109c8cf42d185de3b0a0e6c5d903990a5629f9140844b11fc21841cd844a07340698ce8844b0734069802f04e6037471d41f38e320a520e6c2d103e6034c6758249039a0892168c1f3034e034c1688cd30bae33b4046869f11ca4472168c0d319cd07ce0f980d305a10a2e1d8828a85a71c8473442d1805e08dc195926483e7069c069823905a200bc000877d0dbe1d847268e3905a60fac0aa877903e6398a169c215077d0b4601782c48593034c66e421f8dc6087a162c08d096a47b2161c2c103ed0afe03487f885773244159c4bb05823cba157cde902c635520ecc0d503b10a9e0148ba2846f38f41248225a026334a111c029180108462eb8e68841f175c72941cda4c633aa04ec239013a034c6d982371b22073411282231b7209249138d45006a40d473e84b52511027604e8211039a08dc11282af0566083c15386df0dc6462c25a87610e820aec944905485773eac6d7420f841e0abc35991f305e22a3c113866704d6177475f844f05762f544c584fa85670f3424f827f0d6643148a782831f8e054431085dd0e4a11c484d91e10ab21a241a88864855f1acc3c4862f238e09ec58780530d4a1a2c6668608813b08440e68225041e088c04e8d98844708dc11281cd093e0aba10fc79b2001084610f8237039a0894107821104450aa63c387d301b1088e1118dab1b8210941248fab1f6a1e64166841301ce3e5a122c32510c9088e11182b3250e0aa401686e3168e49742128d0a8423089411b849f043e07340698dab0422351c1228cad005a130436f87870e821d8482a80a90d3e0ae48e38ccd01f9091613f90c505063f1c1668151041a1c948ce82b90bba0602108c225043e073493580d305e22a3c7da8241048e31148a782110d663b0c84184fd03ae3dda10fc0d31b25073611b821f048a07342ea8dba839b089410781cd0baa373c21291c917ae089c7d58fc7241e32ca13cc2790a7507362ea820f039a0aec5eb82271f8e4a8c65983eb057b00c417642bb805609861f682ec848b098410fc21f048a370c112820f00463704107862f208e0aec29c806f1dc2014c3528609199a3d5215dc69f0c0e182420f824120710ace76b8d4c85533b5c6584245a07a089210fc2371b22364c6cd820f043e089410a8fc30dc649c41228ca7004a2f3211bc225046e07046db8d97041e034c6df82910552372a157c67501521a7c32291b51dbd0aa658786b305521e248e390471a9609ac02980351d621a9483e42a98d6647cc1788fb51d86199c1208249048e13f427785dd1b96311c0eb860a854f00d40188c96813b109404e91c917990a2e00b8014839b113c95981cc846f034c0e082371b9909862ea8d9a844b098411282391b3d089613082251b1e0a2c24f820f0522369c34f82710152447435b8ede851709840e08da484c308e4130426985820aca130c26101a609a2130c22504c2083c14580d30bb20a446e04007800e278a00fc007003d0a8600390248537001c89d4299800e3e1214bc0071da10a560038eda8527001c3ab4015800e0052148c24902890a2e3598270851307e40ff919c83ef3a040fb8ffc84e302346648e8924f509b659c811c84c3034c130418580523f520a2c425030a12d40a28f2f0d260ae488e42698bb236ca130c5d91b25072601881c884ab4a8c5f88f76849b1094383424b8b160a4211bc5d51b7d089606982251b8617646d4422581a6175c2ea8da0843f008c6cc4215896a0232108c12921a204b2107c215041e008410842159b6a)) (q (ReplayFast.packedGroup 6 0x11c3518688815f38e47218de104923f1c106828303c21d044eb90bb17f101f62ea8e4a80eb013403e80af0266027414190c5059a01d43f087e880eb3f1c86282cd013a0cac15b87610f0a08e4054869f1c9a045403a80fc83cf14fc04684b5239e129c20f87a925023dda099c0af0396431414181391f8e019c0728132815f01f402681e7013a43141668207052609e40574293813a43141668207051209e6195804b1f2e018430742079be63e8c73040af8a7e37dc1958fb9228613446278293055e37a40578425033211ba0f3c07d009a0a0c7e3813903ce453c0a886b3055a0314023886483cf3f1c10690c5059a079c1448b170185079e6f98b171a5d05ae72880231ca5030e69980231a6901f6026807d018605aa005c283001505ae16e809c8187030c0b581cb84fe0a0c8628fc702a21acc09c86330e4a03140e5416b80ce030c14190c51f8e039409c813381760aac145803b8f1218bc85d86810c1200ec303407d81860134141807d0016027486282cd05060cac15b876113ae42ec4ad411181521a7c03a805e80fb3f1c8628283018601f413f81510d661c9406bc6a5138d01f603e804d218a3f1c10682cd162e0b12061c07d009a0a0c7e380c3229e054435986211eca1774238909b0222148c09940c38186027416e80c3013a43141668fa30baa39ba061c28301ca42ec7e3820d218a0b3458b82830186035c2ea816b1a7d0766015918502e70f64756416b9f563efc36f91d100562eb204cc425239101f6026809900f903961418302813343141668283027209e43c48f8d0c5e42ec35986bb089e014c352860904be081c04e87e909d501f61418fc704f23d9403e827f229e054435985dd0cca154c088852302e501f6026828321760c140f3802b218a0b3404c804d1eca003c0728279218a0a0c09c80c500fa14e406b920d02d5035e14181390502035a072c305050642ec13c90c5059a04e47e3830904fe453c0a886b303b242142ee86650dc6430c26887af018a03942544309a176079c103802b01331b7404c809c860b00247b241e797c2079c231430383523fd2180cb0f00a5082e2ea8e48840f081c0d480c2840f082c7f9837f0185011e099804724f5030e03380c301761e5c103413384fe09e4587807180e2014a08cc0270266046217fc2c10f650bde3cc86d285bb261436942db8baa39b2169c0d5002e47a2164c0d5002e015a162c5d51a7501360268f4885870bc46c140698c1e470a026c06908d20a0c4f480bf009a081a145c1791e2a05c20a1c143198505ae0b58d56851337e40118df684db05242778086848b089c881423d80561b5c8f586f109a20886178822123e508de018802b1735084e195853f1d5d0806370922c83f3175470141f78dc23ce20ecc02b006a2f0203ec0671f12076201fc4bb007d01de12381951f5610b43c387d30dee17f403e83c1097601da0fac2451db10286123823c80f7028403d41e380c215cc2bb923c831b06340bb41dd845205d20ecc2f7035e05e20e1d0d9037a0dfc33641a58582346a0d1d1fb013905ae6ae80231ab503ee029827b01f5029e3f9842b1e72029c7e6414380463302059c39d0165043e182858c808f12ac0234101853e043a04bc48f012d001e0ee8006808b16dc02240f18082279a06ec32b0139012e29f832b1e061fa4811871e803f090419282de800f49ac0e08006800b134400240078472001a005c6b30f11001e003800b0096176406e801f01a634c206ec1a31775012e00585d901a638ea005c0070016012c2ec80dd003e034c69440dd81a63002025c00b0bb20b72005c5d9000e002c02581a301a62edc01485c7049209c4699404b81e20374080823700520004926804a82032ed401485c7168e0904124841f1eee349a06ecd2309762fdc01485c71faa139c120929b1c79007e01482c28017001c0058155034e0b6c0698c071a5e2db45b4821309760c040f1401b8aa60442003c5d901e2007c06e80f10036068c71d800718d9037606e816b24ea34c206ed2751c75007e06e8143003e068c07881a502020a220d2c1f70203175c15c81a5000e040469a41a5a4ea30c200fc0f1003e319c0038e2e803f03c40d2800b00ce12ec0e1803303b2007c003801701aa35bc0d48887089e0b8c20f92cd0122062c03941d998d230ec1fe8a010bae31c20e1c4bb01e21b7c37184e70e821e1c20f83bf07d609b40698c68834b30b40038d2283470c3c161416b834a068a0a1c1a50dbe1d040fa40dd81e2002c0d385d901b9040600b928b03b249f206ec03900ce03740a1816b0582040472f8007190505ae63580071c71050e1818c32820300e40a1828b020205ac003830f1c7105ae93a8c7a820312ec73e86e309ce090420f8b1d24ba31ea06ec2c901ba49d472f40dd82d603740198d71061e33fa06ec1a901ba091c033828b03ca12ec3a087090f5a04040bd92c902e105ae91580dd85160b040fc401b9a62001c61a400b838217640d3809d01e205ac10082c50036002c01481911811002e0e186df0dc61d543cd920301ba480413582410016064473241c3832238ea00dc3af00363be414d841f18fa091c71d92010eaa070c69842c58322397a100c5d9040109c6317808d0d3e12d48bd86068403034c0e0820102d6393c0b581a70bae399c359829104e23992100c1a702d6) (ReplayFast.packedGroup 6 0x3ee0e481530472044407d806908160f342ea8e370d6649ac06b862f02821e943c4910b1dc221fc00781f28393070411c8069022207240d392cb1c8107260d38e3082a701a4088823903920704228803103b2054c71a82611c8d054e01881531c66175471b8249244e35b490681e181ce40c20eccbf517fa10942ea870717fe1e4c3be87cd01b107260e08239022201a401881a717f238c47218e410baa391412492271ae219d47548fdf1cf906565fd8e9517690516173820500a504460a2811101f601a411c87d5032a17540e48ce119ea0a443598cf3026f18bc09b41c980561b7c0e5806f0391072e01583ed05da47241ec912c83933eac6714195974e2e842ea8bab00de0a445d4414583820444034823908da2e946778cdf24d6051425d8c92828b0fb40158ea9077e438c650877f09a2135c378822119e104460e080690222051422880310dc6483c7fd87950f0e107c29c818d047248547d58c1517062e0472d83ed0842462421d81c8828b00c42288ffb083e1e5429c818d242205120c6d1451eee0c944e94145806208e42288ffb0dc604fc2ea87950a7a1f4c3d7920f0266046c0a287950a7a3fec7d5926b01f22d8c72e8d7d047a08941ea84a4828b3eac602411b89b2046c86d84bf039104ce36586c70ab62d9a088c06901f608e408880310dc6483c3a087870266023425a81a71caa4624607413388da39ac80a8d368223483c3b080310dc61e1c3d781110d3e023425a84a7256e14e48a28cc9064a0ad415c86450a5a04cc8d98e592312304a099c06b230e09d2088d20f0eaa1d0401886e30f0e069c7cd8e571822462425d8d3881f7044407d8069026611b466a81450faa335a0a2c1d9173d04ce0e0806901f611b49028787047204cc09c8145031a08548c4418d9c620a54719413382662fe20a9c45107da3f920a8cf77031a21920a2ce43052a391a09cc031258504ce14a8bfa822b11448c140fb81f604460d3809c81f703ec034846d03823f740158ba705ba2e9207ec5d519e903ee03481a7013a483c36940e980562e62064c17b02e101de0888f7680d301dc03480d31bbd01de0698069047238bc0d38e3900ee31a406481e11c79032612480c880ef069c71c80e900ee38f2074c247034e38e4064c023028a38fa061c44f0eb23aca034c0d308da01a40618df30192079c6c9806f811a12d4317904700de05a4082841f0a723b32064c2391bee0a2435980c91b26039616791c7161e054a064cde905ee3a1a061c1c11be902a613d830080f708e46f4406988da034c0348ce7026633ac046869f047212d466e80e501fa308415c86450cfe18bc77081ca80d349ac23680d300d2030c054807b009246e485d86cd1c9e0df472f80c903f23992064c0230522399a03dc0c9038208e4604807b1c9d032618381c1019102a6236809d0656403c061806908da034c07481c1028202a4885800f236a0ccc666839d069e3faa074c307038204e2064c1151cc9030e034846d01a603a48df8227032a403c19280c3011a1a7c8a2868b0192096433e85e8818701248dc82cd217609ac781809d06fa030c72880fb0ec209a469940c384923efc7d58f3102a205140614195a17646e41be846d01a606540fcc69f0c5e2f3c0e38608832b39847df8d2e81d301a423680d3032a03a40f0c62f1dc201bc0e5c1c713a103a608a8c0b01d234ca08ac0230229065624f8c07004a3ffc3aa8195052e393496182711cc1065604e92031cc21a7c31780a90c1206367708ccc8273399401182491f56399c7da8f31058503f604684b50d3e3ef48cc92a104821e6c3c382cd05be26c407e40fb9e6236148d880fb073a0cbc35181050d1614e435982ff018504561248fab1f6a3ffc7988c0d05e22f1a034c0d300d204540e08c7c822b08e4034846d01a60c1c09c81c1022904e613284470382091c727842711b2050208ace4f00ef023425a80e480d311b4069823900d231ec639807718fe023434f84b500f62e3c8dc82cd25420b04618407b804a09c203bc02305223202034c247093e3ef415c8069011a1a7c322867d1f6a0b347cb8325015245142a484ce80d3091c7de82c100d2055409c818d00ee46e485d80f904d600b452781510eaa109c08a86f700f506360128fad04a205ae2138e5082a305ac1788d7880ef302c03b8c008273393403b8e6080d30274195806882673efc6484099883e231203ac02d004e2e8a026c1c10015011e0d4816e80174a1c005403b8a9203140c6400ba4d6013403a82831f8e083401d8de31c7639041058239001638cc09c8e4680770a0c03a804d0132011c72f803b0d6608e400586211c9e39942278fa68077013403a80471cbe399c1f7803b1cc9011e023809900ea04ca09cc2491f4e10947ca873c82673f1c10690c5059a2c5c2ea8d3c81330a0c03a804d1bea37ec0fc86b3047237b43c490bb1c0202645f14115832a109c7fc41118482095c12f82e71f6903960ca82d4815f47447d5407d84923eac7da91d105e2362203ac04d00ea00ee14181391f8e43140a08111001e072c07280bb055600ec082407580ea01341418fc7041a02bc03e8ddf1c7a0fbc1248e3f047205447178623084a1cf203ec0af1f8e083411c8047022a01f41f782491c6e07843a183d0822b37941f78de6808f3f1c862828304fe453c0a886b30e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x744040909b0a9e08441f78dc2805f17640e08009003a08bc07785d70266072425d8fdb005e302c06e802901cd00be25d84251faa3a14855802901fa00bc0df844f0a722f4435981a901820412099c239038206b472781c5027219d408bc3252136290443240ef8012176411c8e2f003a08bc0998bf7018e08c4120825d202638f466980d501de045c71d4133847238bc01481c11c763f5471e805f8d3e097402f411789763f54742904d027e113c1d58daa81df03bc1694063818e067412e80610286035408a404780c6035423881b0801308e42ec80471c9a070472f84bb1c7203e40a9814102660024073404784722ddc0a28239088e011c5bb85d9022e05ac0a881f3018e47140a9814d0572037414e8185028207f447b41f38bae07248ff802903fa302c12780c301f907260f98e6482a307240a88c00808f2ddc11c85d91c5e38ec0238e3d028b02340a281698c5e05a2023d26b097631a42138fd91faa489482690ab0f0200a409f8cd31b5614e437a8bf7008e019c0d48241208a05c20f9cc091cce414c154419582be49bc0ca41f1845a41220f1c5d91a6503be1da80ee81cf04e4073916481df03bc15041d980c2481a0e4c153038906160fb81fb1ff90396127842b00021b647fd87cd1cee1d442fd80e51e71045e2ec81f118fe31f408b815304722e3c0c28c7282d710ac0b5411b803a046a0a1c23105a6050a07ec029006e03f460641c58bae176472941c3806e00a45db41bf806e419a0d6c0370445068e03080d5050a02ec0d791de832b014c0af81dc818309f430f80c0831b0ddc0c0c053033a07720a6c0190462099c0634143803208c406391c52182050c7b9831b029905d603380bb035247a2023c0670032432c0ba81ef045203144f28355008d058e0a28f7682a7006411880c70cea4304067911a82a300a4371879b1ca231cc726820103ee0c9413582fd041d01fe36f876123960adc15c82cd24fa01fc9454145887a06fa0a1c1eb21823dcc02b413f806e00cc6b74139a3960ae44e981ee826700dc0148c06824f0aec20a411b833a07aa061c0c31f0503f601480fd180d045614282428223038c23940fd87de302a07dc43f035902a67c685ab0f1100be01780a881f3176496240e58496104a06ec5d70bb239a2057c2d71ab902a601b82a680d307c42eb80691bf100ee1cd803a808f03b40234075806a01d204cc01703c501360058dd680930134024400b8016012203bc1ab00a5007e024801f196a034c65d401f838201dc00f80d31be9007e03b8049003e034c6e9401f80ee034c0d38df31a2200bc04c8df704e600bc92f8eb120261e6c00f40999faa01ea03ed0a1038501de0e08049243601242ec807d047201da03ec5d90092069c6ea407788a203e46e8406f8a5a27c2034c5d9169501260e0806f0092069c6f082391bba32dc03481271bc501be0e0804900de32fc03b804900de01f404c811b198502662ea806880fb012403781a7197a050c807807d01b901de024806f034e32f403b8069046e2e6c37183ed07a217541768cc11986113c7604077809201bc11c8cb880df070403480490472069c0378dfb08a237b401880990baa380c03b8e01084a3fea04cc069009208e40d38dfb08a237b401886e30f360934700862f0baa43ec3ca8e03083e14e40a8406f80de01a402481a701320274093807d09d5026603780690092069c01881630dc61ebc04c86b30cea49ec33384d105e21f746ab4099824e13aa037c069009208e40d3806e80fb1acc07240778d6618bc3c480d71dc202a2037cdeb08a200c436f86e30eaa1d843cd85d51be2045404e87950a7202644328325066208fc15b826b059a2c040a24049838203ec03b804900fa01a40d3806f2372411c07e86b323fa0b9c65180d7015e33ca037d1b9208e01bc35982cf05cd01be2ea8cf100de33dc7d383db258503ee024807d00ee01a407d926b08da175466d86b302220fac122411199ae32a466a853f23e226e464d8cd905e202340e28cc881f701dc23681a2809301f4024806919a203ec67081a719be01bc6718111015e3272088cce316761daa07dccab19c20b740d38cde81330cbc432407d80ee03ec03e8069006201240d3809900621b8c3cd8e3108a21054088841081331b8c3c38227237242ec31792a31d6a09541be83eb062e401c0e3809881f7069c03e804900ee01a407d8031241e1b8c3aa8787044e42ec9218254824f114407c411b844e080a07dc03101f611447fd87950223107c29c818c81f7484469540f980621b8c09f90fa80fb070403e804900ee01a407c80fb1c66391c720824908a23e9207dc0f901f600c4371879b2586046c72140f9a4d6049c018813901f231ba07dce350492483c3aa9221047501f6034804900ee069c07d807d0062483c371879b0baa487438382b9022210947388675161e089c8dc90bb0bca060418641119f56396a03ece6b00fa0b6a07dc0310dc648443cd80fb0222046e228813f0e0d04469618d3881f700c42ea920f0dc61e6c3d787d10eaa484407d84510e0e1e5429e8fab0266397408d822723e635f207dce572442495a024c04900ef070403b811100d2335c11c8cd11d2a323a03bc7d500d207242288153022203ec0ca83ed2066256420f85d503b231b403b8e4883b301a408880fb0392065422883ed0579) (ReplayFast.packedGroup 6 0x49206bc3af0766110c2f69077120e022c31990b900a502e605480b502aa01cc1d7800f0766005c03680b908ba02ec04c816710d6023c04884430bda18140c1890a8173167c05480b500e60ed41d783b1001e0ecc00b87191e0a43ac048805b251e015410a88fa816b004c1d8800f0766038406a809708e6167c0bc40a980e600dc1da8033075e0ec41d983250152038406a8473028a1c642da85530b3e133c47f890311f6128470e80311d6102a6039801701720ec400783b301761c6405a8189031602a404980d70c360dec041805b00b20c7c09040d7801e4764308878904c502a61d883b3001e02ec1d78489088602a423940b58026003c05a8170817305541d8800f076601b404b90b302da059440c8091120621ac244856308e6026c05b861b120e1a0c3f58349121502de1d783b30c22022c34440b58762003c04880bb1e0901ce1da8033002e01cc1d8800f07660e0c04b80b90b5a2a041dd847280e70ed4019803700260ec400783b300e6038406f80d5050e11cc1bb859f016e05e404e4073876a00cc00983af001e0ecc00b80db00e616d42dc85b708e2167c267801f12a205e41bb828715020e8c14f80930596110c10a80b480e70ed400983af07620ecc00b80730e3243ac239805b00b2076c2e0831f14ee04bc267821921e501ce06d86170026003c22e827d050a03bc03980d700a606540ac40d781ae06c20acd21f024b05ac32340ef8b7e03ba06dc3b5006600dc30a86170762003c1d98017013a02cc05b80db024a05640488093234e0e94303826282b302642bf8688824b005c1d9800f07620ed40198037075e027405980b701b60a1430a80730ab2425491a8125011e0e9430441258c0a333434640db92a211cc2e084890326024205bc61504d6113c1da8033002611c405b8145246e1be406d40f9837e191a06ec1a51c11036e09789da80bb005c02e83b5075e191c2959278816b246c45f81df11bd02be0a383b500260ec400b812d02521b9430085bf0169012e174867b2329011e13788a2806f030c025803701ba02bc009826d008d012e01b80dd015e012c39c853123f1012e057803700960bbc16683b3013a037400b832b1f2e3b64120826b163a0764741815901c6160444b8080809700dc06e80d5015e003c00b8ec309de012c27e8147024a02ec06d82850166026402986a72365012e1648b3f0d661784333403781ba035405783b5006604240a38149032e068407c81a9076602741da83b1000e012c6fa8e03006e2cc2025c3b1001e176402582d91bf106861da80130762003c05e812f0b4a1402084c0d5076a00cc00982c9167e0424878812d017e065e0c282f48213003c0db8897017903e61d883b301f102fe0098147062604b2057c0af017e037407bc3b5076205ac0cb86690d7e140c08480f682d70c8419182c8817f175c1d885d9000e37e2057c1a10766037400380bf013a05ac4ec826b01860cac76c9027015d05ae05f80dd01aa0ed400783b3050a06ec35d80bb24621a4404c8558817f037406a800f017e06bc14280ba817f03740d180d5002e071c0b580bf053a098c0c381b10b8a12440ed416b81ba035400b816b0b8a122c0ed416b81ba068c0e3816b0363004c1d7800f07660e740c3803b088505ae06e81a302d6014a0d1c3af0766005c58e81d90b02062416981a300a643dc156845d13a2110a0d0c3b500660ec400781a10362001c00f80d5017606bc0e1c2f300871acc02141bf83b617848f441b1834203740d6c3b50762003c06a89d9017606143eb8042834303740d083b50066004c1d8800f0d6609f41428053018a0bcc0c4804302dd06861da83af07620ecc04e80c3000e17641578df4833f1094714415981aa003c0ac89d8832f0c5418982c8832b0c6c18c82c883230d540ec4185801e0df41bf80ba82fb3a5468d416b854a0b4a0a8c4ad1c5500ce10d800a805b00b40198145828a034c6634145847233140e08ccb1d2a32320a1c01d03a903a603a80e9193d037600480dc827f3f9c140805305ca04fa07dc2e501f504fe14081a1041104de29584ce81db03b43b34133803a3fb40cf811a81fb24dc42a8107114503ee175815e80c31acc09b404781aa01840d483ab008e01cc22e80ef81323d4a05fc067017d015602a809281cf483c66540e580223842061c00701860704004801f1bc63f1493a819107d62f6c6ee8d0f0976414c8d740dd800e007a061c0070185036e04080db00e503660048068818705f4004c1a70011018e00e81f1033a49bc0c0405f99920dec8a2402f803207c40ca400981a6018c004802f04ba031c02f90fd01f63fbc7bb8fe90922102438c82850f121b0495340639ee200bc00492a70c5e0b848ba402f81a600240e68009005e034c0f1402f9ee208e401780090bb234a4212801d045e0364063824100c632441f78273018634d206cc1c30dc61e1c3e980d9254d00be7b8800903c608e400485d91a5210949538c3102a6093c0e18bb71f5a0392004cf71005e002407c40c186fa46f2004c02f001200742ec822f00be19d41ca86c10cce19941ba82ef09a23604019823903823d547268e5f0a72479202fc01d045e067408d81ef0456065a017c00900be002400e822f01de176401780c7046247141208253033a0ae435d875f05f60c947aa868b0d4218f42f48217080e)) (q (ReplayFast.packedGroup 6 0xed41d783b12551010e1d983af076a00cc00d800900062774016800d018e09740218e151c46417c714404387660ec41d783b5008a010c7084045805a0ec41d980451c36412c70f4045876a0ec41d9804389b226344de86c10c42154c239400d80c6006a001c01b008e00340298003035606e41c1838700961882001c00d076a004c1d8804300ae01541da800d00a6004c1d88003025e0114280859d0d2200ec31040038722000c310405780aa0384006805300260ec41d990f308e604bc2cf85ab0af50156006805300260ec41d98055025e0df41c083750c42186c24684730b3e1a4202ac00d002e01540a4852500b101561da83b11ef614042ce86910076154a029c01301aa06d40c2812f034214a4094400d801e003406a81150036005c0ce8181032207ba023c2310235003635980470076003434840478d66006c1d883b3006e038c3108865236611cc1a8855305a2060201dc01b076a00cc4a8818c801b003401bc3b107661acc07186210b3e11ca006c3b50066006c009801712a21acc0c0868b01820bbc006857501e203841cc87de80370ed40198013075e003c1d98017003600ec01b809b008e188430c82a3050e48dc1c180c106ee19b4022805309fa1a4435e85750116176c04080e10c620152029c01b008e00ec1da8033006e026c3108619054648dc3368013050e0e0c02283770762455c43240478d6600ea01bc03b006e0ed401981450d66011c00d800f01aa02f400b861900a6048c02b40538036186406a803b002e3db4333404780363a0c142800f01aa02f401d83b500660ec407b81c28077006c01b83b500660ec403680390076026c06a8e83008e141c17c826f130224dc414847d019a1bec401879f00a6268c30980d11331014e2cb836f0d62175422a40478076006c741828504fa04240a38053030e052400780d5017a06dc1d58017008e02040c79163199a0762023c28504fa014c3518187076a0ebc1d985c109221564267811d1eaa04043244043870201c409781491ef500ee023804300360ed401980130762003c00b803b072a0e8c06f82330c6e033c17a805b0c3a14c420280b3053a3dec047812f031603aa01dc04300360ed4019803b0c3a0e14143403b808e010c1da80130762184c31a805d0292051c7bd803b070e0e04097403b876a0ec47bd80330026003c17a8053025e42cc86c803b010101760218613008e0ed400983b100e642cc02e80af025a3dec1d0852702b901760218013008e01c41da803305ea0c5c18890b7017e0172039c0130086011c03883b5006604a417a8317062208d402e4071870e0e04094405780b2177c02b4047808600dc1da8033028a006c1d8850704de439c4c088a3015a029447f8829070a037c1434043806e0ed4019801b0c4218644a882a3246e0a1c1bb8393076a00cc0a2801f07620ecc16580430a0e09bc4c08937129a247c15880dd08a2381a021c38306ee0ed400983b1001a04bc0a485010b3a1a4200dc3b50066004c0398043008e006c038807721e6012c859859f0b56161409740778036010c0388077029201cc007801701aa11c422e80bb036a020404c8fb3199a42fc19940718036010c039800f00e2035405d81b50d66186c0418113224a0b242ee86668107035400b861b1eda1992038c01b008e0ecc0218073076a004c1d783b1002e1c64041804b0b6a42cc2d5812f0c36199417784cf1eda037c038404b8762003c1d980170095020e1d8800f0766005c27e804b88e6170424784892125006e02383b3008601cc1da80330762012c0d687190106006c761408387620ecc179838106ea186c24684730b3e2192025c3b3008602740398037076a00cc1d8806d0072141c17c826f11fe012c04d80d50125012e1d883b504de141c4ed8145033603cc45140478766010c04e8073006e0ed401983b107260e6c199804b13b627640a281bd0336020c283804681070ec41d988650b3e0442025c043028e012c03bc89700260424879812a808701cc01b83b5075e0ec41d9804301c2037c06a809708e61c642da85530b3e16ac26780770122020c0a38896812319ec3324083876a00cc1d882f904de19fc49b8995134626344ce8519021d01de1da803300260ec4007828b025e19b44ed814f04de03f2021c07700e600dc1da80330762003c03680390106026c05d8ff7035e0244179804301270ed41d8850704de20a449b828f01960dac13b86fa81230ed41d7819502d6036c90f9276810701cc00b808307220e4c1ca82cb0d760ec41d98719076a004c1d7800f0c36123423985b52166154c2cf84cf051604bc07c408387620ecc38c8073001e005c04a83a30736024c131809f0122062c05480830f1102a602d831f00b1027e24484410c06027c30d409387620ecc38c800f011e024c0c584891e0a027c05b861a812b0ec41d9871900e6003c00b80a9038e025404781d7031216ac0a58052815301cc00983af0762003c1d98017015211cc2da90b30b3e16ac22181790c36476406240a9801e005c244848b00ab015402d407780e6004c1d8800f0766005c05480b5017205e40bb90b30312035c38c847321d6122402d805903b6024c18f82a500ed035e00980a9001e02e40bb818b031201cc0bc90b3016a206400b806d013611740d78081243e035c04980db00a60a940ba40db832a) (ReplayFast.packedGroup 6 0x14c00c804280a717640294057838200dc2ec8c2b18c23a5411c8c5a809f00cc2ea85d91a420f340278e950472014202ad2730eea14e40ff81fd03e9014e6e8824700da005c00a8d9f002e050400884471c2e099480688d8808701b470280510086367c0a98be900561b8c09c879b064a069c0088865002e385c29c900d082500be00a802e80a30714072404f8382054201ec24f085a0ef47e685fb007a0342025c0c31c09008e1418f9e802b14fc00a83dd02e5001625d8425209a00146d0400f801e008a024d1c5018e0d4c0a68f1102b5003e935800f02a5008e0a284510046109c2128b770d6605040018c6118c600443c48c59188609ac1094047884e1e143cc86df027a434a022c13f0091010e7bc832b13ae41941188be8808337d40048e1c807336ac8e78e38806b00840054013802603a2016cdd11c2e051422892130baa386412481e10f2900567e783db1e49004e04d803100ea00945e34011802a004c0198010802700cc00a80130baa01847074013802a00cc06980128023069c0084015800e0024069806100d1004e00a8e068023005c008802d0072023425a83d70082451419281c1007208e4009808d206209047bb8441026e01bc2674013806a485c0098d66808308e42aa82150a9214e401c808d0d3e40ac267852d0a5e191415c80411a3a010c6b38013010e485c3dd8144808700d492a879517de114490f8144808308e42aa82150a72129c3d3873b0f521d4434f808d0a92133c2968645057214bc81580390826105420f84511eee0514120825d010e079481a8d50805b005c11c802d0a72155410a8e15094e1ea473b8751024e104a016d1450472005c0088325005a358401c808d096a070481a8e14805b08e401c801317d200ac37190311d621e6c120826b1eee107c7fd8707089e290c0a24011808208e40088b770d3e00b402f825b02be0b1c322817f221607b2020c041002e14e410a92730472155410a8539007238548b284a70f521d441ed8414808300440208b7718c1010601c823918b63a546154011807200442ea806118c9004600b80410086018411c80110071010e04684b5084e0f0493987810a7239dc8a283250141010601c8061169500e60698015006702c4024402d82c6023200ac2391c2200b46e980331c3a005462e80a304ba005c68c8f77083e001200ac033005a374c00a8541002d005611c8e11002a3872019c02d16ee374a016c02d03823872016c02d005f069c00b4015802a3462016c0391a31008e87d8144802b109c002ce07000a051400a84bb005a139c01190c921c900b61638023878242ac27382e30f0214e487280ab1cee08ec082824103b900160028015003a49ac20584bb100a42ac268853905c6139c227802d0542358c0d48e8d010e3e2409a831b13d900566e980390045001662e80051ba6091c159400598ba019c205926b076e127c00a8beb000a358c0168f21043e388429c803300fd001662e801517d600bc70f81a9097649ac4028005011900be03384bb24d63f647ea92730f021e1c01385390dea1c2c6b180790352032200ac067081612ec9358019005e00540f88e1f1fb23f5493988050f0200b429c84d10ea2276c746841103523e2409a844f13d900b600b802d1b42019c08184bb24d60edc0138beb001e317421380411ba6006400a802f03e2111c4b7880520b60434426402fa4d6003c033808d005e0e440d78331219a05ba020c427097620141e0810d0f0e1c2c01f80fe805b12ec935811f23da109c016802718ba003c5f5403f9a320b04703403b8186381a01cc155058200e46b192bf00761d2c15a8c5d0ec2004c14b8beb007e384201dc0391ac60b04192808d228a12d429c9165094e1ea43d387af1cee1d44382876305be105407f8269048204c4166823b01da02ac0a24039858200e4192808d228a12d429c9165094e1e9c3d787050ec6042a01cc2c10e96074c62e8027005a2fac01bd26b001d008e70f8dd300460b0480a8e211d56055c3a0832504d61e6417e4033864a05dc0bc817b03320584158811880370a341b2833722bd005e0e08e230472384c0be80d31c35004e0018298801f000c14d400d833e388a001c017003607c41d883b30006003401c800f21ce0e0c31085ad0085003e00d8009076a00cc01c81450762000c01b826f0a0e00344ee8013075e003c00b88a3033601044c080ad014a23fc414803b06fa24dc083885500a2013c4b081ed03d6277c0428089131a05bc4b983b91b3d010600d803907620ecc00b804108e643ac07087de80830ec41d980390e320ed400180370a0e00cc00d800904de228c00689dd0b3e16ac3488375126e041c0a788548073003414280d5001a061404d83b100060ed4019801b001200dc137850700da00e404988fe806f0034001800f006e035402080bb035e06b2020c037050a003201bc00d076a000c1d8803700760e14060837d0cda26f48f080410d21010e0e78472806f0ec41da8003001a00dc1ba837b0cce19b429385530a0500de00d8009076a00cc00189dd001a0e440228043008e16dc361814f006e06cc03e40378b6a012c0c980370a721a4201bc009028a00dc453888110b2066c07a8d048097004c007895f02f1011e00d8003076a00341d880170cea011c8f08f69046204ea022c0450cea011e1f08668808b))) (q (q (ReplayFast.packedGroup 4 0x3c627803717be00a4006400f8382000c0698041000a002468884bb00aa0362006c1c1000a002400180d31a220edc06c80410f563f5403f85391bee0c948a24007800e001606981c10472000c68c8e1d1c2212ec0068da10022387c002801700d60f243a190150a82374a006c1c1000608e47088e1d1a32003401f8dd30a82005c00281e71c3d00360e080030656346470e82391c2212ec75382b5002e1d843b1870907923a640328c5c800708e40e080330bb2069c001800f1c2a472420f81690019003e0e08003006617640d38017001e00ac1e681cb00a219d408b807e801f08e401985d91a2a070401985d91c1600cc74a804a8007070401985d900062ecc5f78e9504722fa2001c00303821764019801518c22d145a0800f009e039c00d8153003d005601980151d2a1764027800f028a000c61580191a0a2b7c56d80310d660044024802d1a19000e0018140805b1b7c00d40158bb200cc027800f0472069c00b80151b3e1acc008802d1ec2000c024400f8bb2003c01982391a2e015c56f8adb006e013c0a98d0d034e006c023801680331764017400f838200cc2ec8019001e08e470a400f838200cc2ec804f00322d145a08057034e005c023801b001e013200dc7550e8245641d480a10036293a00cce95034e176411c8057079a) (ReplayFast.packedGroup 3 0x8747e3821b00060b340078013048203ec11d87550e9a1bdc3c287cd0002009466e8c21007a33aa000c1c10002000c6048c0b18022e3c25d926c801f3ff436f82b90eaa41ec0f4400d838200147cf800a800f3dc4005400181a607040018005001600040118c908003000c000800f1a510006002800d000e000c69780011a6600447ee8d0680030704001800d0dbe1d5400086f30dc61e6c0059097014e113c6188ee50265003e0e08035000900360e0800b0006009410d8bb6800f0704002854100150016003800301a60014004807b03820014004800301a6344400f8041001a0afc6f9400d8006034c0028009003e)) (q (ReplayFast.packedGroup 2 0x34634824f0012381c71d8541000e086c25d8fd517ee3a1401c8fad004e113c6698fb11add00562a080011c71004e00080090042381a007c0011c7900360a18004800f00046914005807600060e08005000e0704002800b043a3f1c10d800d04d600840ea9017003a0b340078013008a2c940e080050016) (q (ReplayFast.packedGroup 1 0x4005800480030034003800118d1001e00280010042150471c8e2f084e07042a08e3b000e004410a8038800f003c0068013002a0004717901b0382) (ReplayFast.packedGroup 0 0x180d30382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29770 : (runProg 6 (evenMask 217) (s29770,get4 s29770 0) p29770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h114 h116 h119 h122 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s29770 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3879,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z957 u17 17),Z4808,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1858 116),Z6839,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2775,Z7547,Z2775,Z2775⟩⟩,⟨⟨Z283,Z4172,Z283,Z283⟩,⟨(R u119 Z1192 119),Z5895,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2044 48),Z7007,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u125 Z3134 125)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4402,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z6294,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,(R Z7181 u74 74),Z2236,Z2236⟩,Z3395⟩,⟨⟨Z693,Z4628,Z693,Z693⟩,⟨(R u96 Z1605 96),Z6633,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z7362,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1022 116),Z4916,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1925,Z6892,Z1925,Z1925⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7603,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z307,Z4230,Z307,Z307⟩,⟨(R u96 Z1235 96),Z6002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z7060,Z2084,Z2084⟩,(R u125 (R u122 Z3190 122) 125)⟩,⟨⟨Z541,Z4450,Z541,Z541⟩,⟨(R u96 Z1457 96),Z6368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z7225 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3449⟩,⟨⟨Z746,Z4690,Z746,Z746⟩,⟨(R u96 Z1651 96),Z6738,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z7414,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3682⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1970,Z6932,Z1970,Z1970⟩,⟨(R u122 Z2991 122),(R Z7705 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z351 u67 67),Z4290,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1315,(R Z6102 u74 74),Z1315,Z1315⟩,⟨Z2164,Z7090,Z2164,Z2164⟩,(R u119 Z3255 119)⟩,⟨⟨Z588,Z4510,Z588,Z588⟩,⟨(R u32 Z1531 32),Z6421,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2318 u61 61),Z7294,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3495⟩,⟨⟨Z773,Z4743,Z773,Z773⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6765,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7456,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4118,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u85 85),Z5213,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u119 Z2015 119),Z6964,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3035,Z7771,Z3035,Z3035⟩⟩,⟨⟨Z392,Z4346,Z392,Z392⟩,⟨Z1381,(R (R Z6190 u74 74) u89 89),Z1381,Z1381⟩,⟨Z2211,Z7130,Z2211,Z2211⟩,Z3326⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4568,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,Z6542,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z7322,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3560⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4775,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6798,Z1796,Z1796⟩,⟨(R u116 Z2674 116),(R Z7514 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4817,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1866,Z6849,Z1866,Z1866⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7580 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z289,Z4186,Z289,Z289⟩,⟨Z1201,Z5958,Z1201,Z1201⟩,⟨(R u112 Z2058 112),Z7020,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩,⟨⟨Z519,Z4410,Z519,Z519⟩,⟨(R u32 Z1425 32),Z6314,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R Z7194 u74 74),Z2240,Z2240⟩,Z3418⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨(R u32 Z1631 32),Z6717,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z7370,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z4931,Z1027,Z1027⟩,⟨Z1932,(R Z6903 u74 74),Z1932,Z1932⟩,⟨(R Z2864 u55 55),Z7613,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z317,Z4238,Z317,Z317⟩,⟨(R u96 Z1242 96),(R Z6035 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7071 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u122 Z3201 122)⟩,⟨⟨(R Z559 u67 67),Z4466,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u21 Z1477 21),(R Z6405 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2275 112),(R Z7248 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3455⟩,⟨⟨Z761,Z4702,Z761,Z761⟩,⟨(R u96 Z1655 96),Z6743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7421,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3701⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4082,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u21 Z1102 21),Z5094,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1974,Z6941,Z1974,Z1974⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7716 u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z357,Z4306,Z357,Z357⟩,⟨(R u122 Z1351 122),Z6118,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2170 122),Z7099,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z600,Z4526,Z600,Z600⟩,⟨(R u32 Z1535 32),Z6430,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u125 Z2331 125),Z7299,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4752,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u114 114),Z6772,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2483 112),Z7466,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u85 85),Z5286,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u119 Z2019 119),(R Z6983 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7789,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z404,Z4358,Z404,Z404⟩,⟨Z1396,(R Z6206 u74 74),Z1396,Z1396⟩,⟨Z2219,Z7138,Z2219,Z2219⟩,Z3335⟩,⟨⟨Z651,Z4586,Z651,Z651⟩,⟨(R u32 Z1576 32),Z6569,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z7327,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3575⟩,⟨⟨(R Z931 u114 114),Z4784,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6808,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7522,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,Z4868,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6858,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z7588,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z295,Z4202,Z295,Z295⟩,⟨(R u32 Z1210 32),Z5974,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z7044 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,⟨⟨Z529,Z4426,Z529,Z529⟩,⟨(R u96 Z1440 96),Z6330,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),(R Z7206 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3430⟩,⟨⟨(R Z719 u74 74),Z4662,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1643 96),Z6723,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z7401,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1031 116),Z5022,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1950,(R Z6908 u74 74),Z1950,Z1950⟩,⟨(R u119 Z2869 119),(R Z7689 u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z329,Z4254,Z329,Z329⟩,⟨Z1255,(R Z6058 u89 89),Z1255,Z1255⟩,⟨(R Z2134 u121 121),Z7077,(R Z2134 u121 121),(R Z2134 u121 121)⟩,(R Z3236 u55 55)⟩,⟨⟨Z565,Z4482,Z565,Z565⟩,⟨(R u125 Z1508 125),Z6411,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2285 112),(R Z7258 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3462⟩,⟨⟨Z765,Z4722,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6750 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2453,(R Z7442 u89 89),Z2453,Z2453⟩,Z3708⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,⟨Z1114,Z5107,Z1114,Z1114⟩,⟨Z1990,Z6951,Z1990,Z1990⟩,⟨Z3006,Z7736,Z3006,Z3006⟩⟩,⟨⟨Z378,Z4322,Z378,Z378⟩,⟨Z1368,Z6138,Z1368,Z1368⟩,⟨Z2189,(R Z7118 u89 89),Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z616,Z4536,Z616,Z616⟩,⟨(R u96 Z1549 96),(R Z6502 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 Z2338 125),Z7307,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4756,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1771 51),Z6784,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2520 113),Z7491,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3816⟩⟩,⟨⟨⟨Z262,Z4146,Z262,Z262⟩,⟨(R u21 Z1159 21),Z5455,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u119 Z2023 119),(R Z6990 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z3075 u58 58),Z7825,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4374,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z6242,Z1406,Z1406⟩,⟨Z2226,Z7150,Z2226,Z2226⟩,Z3352⟩,⟨⟨Z666,Z4598,Z666,Z666⟩,⟨(R u32 Z1580 32),Z6573,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z7345 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3615⟩,⟨⟨Z936,Z4800,Z936,Z936⟩,⟨Z1840,Z6813,Z1840,Z1840⟩,⟨Z2749,Z7529,Z2749,Z2749⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4877,Z1017,Z1017⟩,⟨(R Z1920 u117 117),Z6886,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7595,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z299,Z4214,Z299,Z299⟩,⟨(R u32 Z1219 32),Z5990,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z7055,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R Z533 u9 9),Z4442,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1450 96),(R Z6358 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z7218 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3439⟩,⟨⟨Z724,Z4680,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6732,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z7406,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨(R u21 Z1044 21),Z5064,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1959,(R Z6915 u74 74),Z1959,Z1959⟩,⟨(R u116 Z2879 116),(R Z7697 u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z346,Z4270,Z346,Z346⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨Z2141,Z7085,Z2141,Z2141⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨Z574,Z4494,Z574,Z574⟩,⟨(R u32 Z1521 32),Z6415,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R Z7267 u74 74),Z2295,Z2295⟩,Z3467⟩,⟨⟨Z769,Z4734,Z769,Z769⟩,⟨Z1723,(R Z6756 u74 74),Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7448,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3735⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4104,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1138,Z5163,Z1138,Z1138⟩,⟨(R u119 Z2009 119),(R Z6960 u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3018,Z7746,Z3018,Z3018⟩⟩,⟨⟨Z383,Z4336,Z383,Z383⟩,⟨Z1375,(R Z6174 u74 74),Z1375,Z1375⟩,⟨Z2204,(R Z7123 u89 89),Z2204,Z2204⟩,Z3321⟩,⟨⟨Z622,Z4554,Z622,Z622⟩,⟨(R u96 Z1559 96),(R Z6526 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z7313,Z2343,Z2343⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4762,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u51 Z1782 51),Z6793,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7496,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4158,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1180,Z5482,Z1180,Z1180⟩,⟨(R u48 Z2035 48),Z6999,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u116 Z3086 116)⟩,⟨⟨Z478,Z4390,Z478,Z478⟩,⟨(R Z1410 u89 89),Z6262,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2231,(R Z7175 u74 74),Z2231,Z2231⟩,Z3385⟩,⟨⟨Z670,Z4610,Z670,Z670⟩,⟨(R u96 Z1601 96),Z6582,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z7353,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3619⟩,⟨⟨(R u51 Z946 51),Z4804,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u116 Z1850 116),(R Z6831 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7537,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z4810,Z967,Z967⟩,⟨(R u116 Z1860 116),Z6840,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2776,Z7550,Z2776,Z2776⟩⟩,⟨⟨Z286,Z4174,Z286,Z286⟩,⟨(R u119 Z1193 119),Z5902,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),Z7009,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 Z3135 125)⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R u32 Z1419 32),Z6298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R Z7186 u74 74),Z2237,Z2237⟩,Z3397⟩,⟨⟨Z694,Z4634,Z694,Z694⟩,⟨(R u96 Z1606 96),Z6635,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z7363,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3637⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4014,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1023,Z4922,Z1023,Z1023⟩,⟨Z1927,Z6894,Z1927,Z1927⟩,⟨Z2840,Z7605,Z2840,Z2840⟩⟩,⟨⟨Z308,Z4232,Z308,Z308⟩,⟨(R u96 Z1236 96),Z6022,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7061,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u125 (R u122 Z3191 122) 125)⟩,⟨⟨Z544,Z4454,Z544,Z544⟩,⟨(R u96 Z1458 96),Z6370,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3451⟩,⟨⟨Z747,Z4692,Z747,Z747⟩,⟨(R u96 Z1652 96),Z6739,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7415,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3684⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,⟨(R u21 Z1096 21),Z5091,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1971,Z6933,Z1971,Z1971⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7707 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z352 u67 67),Z4294,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1321,Z6106,Z1321,Z1321⟩,⟨(R u122 Z2165 122),Z7093,(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3256⟩,⟨⟨Z590,Z4512,Z590,Z590⟩,⟨(R u32 Z1532 32),Z6422,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2319 u61 61),(R Z7296 u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3496⟩,⟨⟨Z774,Z4745,Z774,Z774⟩,⟨Z1749,Z6766,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z7459,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1143 u85 85),Z5214,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2016,Z6966,Z2016,Z2016⟩,⟨Z3044,Z7774,Z3044,Z3044⟩⟩,⟨⟨Z395,Z4350,Z395,Z395⟩,⟨Z1383,(R Z6194 u74 74),Z1383,Z1383⟩,⟨Z2212,Z7132,Z2212,Z2212⟩,Z3327⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4574,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z6549,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7323,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3561⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4776,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6799,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7515 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4818,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1871,Z6851,Z1871,Z1871⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7581 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z292,Z4190,Z292,Z292⟩,⟨(R u32 Z1203 32),(R Z5963 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),Z7029,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩,⟨⟨Z520,Z4416,Z520,Z520⟩,⟨(R u32 Z1426 32),Z6318,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,(R Z7197 u74 74),Z2241,Z2241⟩,Z3420⟩,⟨⟨Z706,Z4650,Z706,Z706⟩,⟨(R u32 Z1632 32),Z6718,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z7381,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1028 116),Z4932,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1934,(R Z6904 u74 74),Z1934,Z1934⟩,⟨(R (R Z2865 u52 52) u55 55),Z7616,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z319,Z4242,Z319,Z319⟩,⟨(R u96 Z1244 96),Z6038,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z7072,Z2110,Z2110⟩,(R u122 Z3202 122)⟩,⟨⟨(R Z560 u67 67),Z4470,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u21 Z1483 21),(R Z6406 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2279 112),(R Z7249 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3456⟩,⟨⟨Z762,Z4706,Z762,Z762⟩,⟨(R u96 Z1656 96),Z6746,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z7435 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3703⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4086,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u21 Z1103 21),Z5096,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1975,Z6946,Z1975,Z1975⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7725 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z374,Z4310,Z374,Z374⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6126 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u122 Z2176 122),Z7100,(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z601,Z4530,Z601,Z601⟩,⟨(R u96 Z1546 96),Z6442,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2333 125),Z7300,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4753,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u114 114),Z6777,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2484 112),Z7469,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z5293,Z1148,Z1148⟩,⟨(R u119 Z2020 119),(R Z6984 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3050 u115 115),Z7798,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z405,Z4362,Z405,Z405⟩,⟨Z1403,(R Z6226 u74 74),Z1403,Z1403⟩,⟨Z2223,Z7140,Z2223,Z2223⟩,Z3337⟩,⟨⟨Z654,Z4590,Z654,Z654⟩,⟨(R u32 Z1577 32),Z6570,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z7330,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3591⟩,⟨⟨(R Z932 u114 114),Z4785,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1818,Z6809,Z1818,Z1818⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7523,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4870,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6861,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2822 119),Z7589,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z296,Z4206,Z296,Z296⟩,⟨(R u32 Z1212 32),Z5978,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z7045 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158⟩,⟨⟨Z530,Z4430,Z530,Z530⟩,⟨(R u96 Z1444 96),Z6342,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z7210 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3433⟩,⟨⟨(R Z720 u74 74),Z4674,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),Z6726,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z7402,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1034 116),Z5030,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1954,(R Z6909 u74 74),Z1954,Z1954⟩,⟨(R u119 Z2870 119),(R Z7690 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6062,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u121 121),Z7080,(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨Z567,Z4486,Z567,Z567⟩,⟨(R (R Z1513 u85 85) u89 89),Z6412,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7260 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3463⟩,⟨⟨Z766,Z4726,Z766,Z766⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6751 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z7444,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3710⟩⟩,⟨⟨⟨Z186,Z4098,Z186,Z186⟩,⟨Z1133,Z5148,Z1133,Z1133⟩,⟨(R Z2001 u55 55),Z6952,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3009,Z7739,Z3009,Z3009⟩⟩,⟨⟨Z379,Z4326,Z379,Z379⟩,⟨Z1371,Z6142,Z1371,Z1371⟩,⟨Z2198,(R Z7119 u89 89),Z2198,Z2198⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z617 u74 74),Z4542,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),(R Z6506 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z7310,Z2339,Z2339⟩,Z3522⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4758,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1772,Z6785,Z1772,Z1772⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z7492,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,Z3817⟩⟩,⟨⟨⟨Z263,Z4148,Z263,Z263⟩,⟨(R u21 Z1160 21),Z5464,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2025,Z6992,Z2025,Z2025⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨(R Z1407 u89 89),(R Z6250 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2228,Z7153,Z2228,Z2228⟩,Z3372⟩,⟨⟨Z667,Z4600,Z667,Z667⟩,⟨(R u32 Z1582 32),Z6574,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z7346 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3616⟩,⟨⟨Z941,Z4801,Z941,Z941⟩,⟨(R Z1843 u52 52),Z6816,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2750,Z7531,Z2750,Z2750⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4906,Z1018,Z1018⟩,⟨(R Z1922 u117 117),Z6887,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7597,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5994,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R Z7057 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3182 u61 61)⟩,⟨⟨(R Z534 u9 9),Z4444,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1451 96),Z6362,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z7219 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3445⟩,⟨⟨Z735,Z4682,Z735,Z735⟩,⟨(R u96 Z1648 96),Z6734,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z7409,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3670⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5065,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1960,(R Z6921 u89 89),Z1960,Z1960⟩,⟨(R u122 Z2984 122),(R Z7698 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z347 u67 67),Z4274,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1309,Z6076,Z1309,Z1309⟩,⟨Z2145,Z7086,Z2145,Z2145⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨Z580,Z4498,Z580,Z580⟩,⟨(R u32 Z1522 32),Z6416,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R Z7270 u74 74),Z2300,Z2300⟩,Z3488⟩,⟨⟨Z770,Z4736,Z770,Z770⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6757 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7451,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3741⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4106,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1139,Z5166,Z1139,Z1139⟩,⟨Z2010,Z6961,Z2010,Z2010⟩,⟨(R u51 Z3019 51),Z7749,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z386,Z4338,Z386,Z386⟩,⟨Z1376,(R Z6181 u74 74),Z1376,Z1376⟩,⟨Z2205,(R Z7126 u89 89),Z2205,Z2205⟩,Z3322⟩,⟨⟨Z628,Z4556,Z628,Z628⟩,⟨(R u96 Z1560 96),Z6534,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z7315,Z2348,Z2348⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4765,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1784 51),(R Z6795 u89 89),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 Z2671 116),Z7499,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4162,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1181 119),Z5800,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2038 48),Z7001,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4396,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1412 u89 89),Z6274,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2233,(R (R Z7177 u74 74) u89 89),Z2233,Z2233⟩,Z3392⟩,⟨⟨Z671,Z4614,Z671,Z671⟩,⟨(R u96 Z1602 96),Z6602,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z7355,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3620⟩,⟨⟨(R u51 Z954 51),Z4805,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1852 116),(R Z6832 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7539,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u115 115),Z4812,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1863 116),Z6843,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2780,(R Z7578 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z287,Z4178,Z287,Z287⟩,⟨(R u119 Z1194 119),Z5954,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2048 48),Z7011,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 Z3141 125)⟩,⟨⟨Z517,Z4406,Z517,Z517⟩,⟨(R u32 Z1420 32),(R Z6306 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R Z7189 u74 74),Z2238,Z2238⟩,Z3412⟩,⟨⟨Z695,Z4638,Z695,Z695⟩,⟨(R u96 Z1607 96),Z6646,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2399,Z7365,Z2399,Z2399⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1024 116),Z4924,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1930,Z6896,Z1930,Z1930⟩,⟨(R (R Z2861 u52 52) u55 55),Z7607,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z309,Z4234,Z309,Z309⟩,⟨(R u96 Z1238 96),Z6030,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7066,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u125 Z3193 125)⟩,⟨⟨Z545,Z4458,Z545,Z545⟩,⟨Z1466,Z6372,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3452⟩,⟨⟨Z748,Z4694,Z748,Z748⟩,⟨(R u96 Z1653 96),Z6740,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7416,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3688⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨(R u21 Z1098 21),Z5092,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1972,Z6937,Z1972,Z1972⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7710 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z354,Z4298,Z354,Z354⟩,⟨(R Z1329 u58 58),Z6110,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2167,Z7097,Z2167,Z2167⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z591,Z4514,Z591,Z591⟩,⟨(R u32 Z1533 32),Z6423,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2327 125),Z7297,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3500⟩,⟨⟨Z775,Z4746,Z775,Z775⟩,⟨Z1760,(R Z6768 u89 89),Z1760,Z1760⟩,⟨(R u112 Z2481 112),Z7461,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u85 85),Z5277,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u119 Z2017 119),Z6969,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7777,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z401,Z4352,Z401,Z401⟩,⟨Z1394,(R Z6198 u74 74),Z1394,Z1394⟩,⟨Z2214,Z7135,Z2214,Z2214⟩,Z3328⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨(R u32 Z1574 32),Z6550,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z7324,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3564⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4778,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6801,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7517 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z4840,Z989,Z989⟩,⟨Z1873,Z6854,Z1873,Z1873⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7583 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z293,Z4194,Z293,Z293⟩,⟨(R u32 Z1206 32),Z5966,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R Z7040 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z521,Z4418,Z521,Z521⟩,⟨(R u32 Z1430 32),Z6322,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R Z7202 u74 74),Z2242,Z2242⟩,Z3424⟩,⟨⟨Z707,Z4652,Z707,Z707⟩,⟨(R u32 Z1633 32),(R Z6720 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z7390,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z4957,Z1029,Z1029⟩,⟨Z1943,(R (R Z6906 u74 74) u89 89),Z1943,Z1943⟩,⟨(R Z2866 u52 52),Z7625,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z320,Z4246,Z320,Z320⟩,⟨(R u96 Z1245 96),Z6042,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u121 121),Z7073,(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R Z562 u67 67),Z4474,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1489 u61 61),(R Z6407 u89 89),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2280 112),(R Z7252 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3458⟩,⟨⟨Z763,Z4710,Z763,Z763⟩,⟨(R u96 Z1658 96),(R Z6748 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R Z7436 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3704⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,⟨(R u21 Z1104 21),Z5101,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1976,Z6949,Z1976,Z1976⟩,⟨Z2999,Z7733,Z2999,Z2999⟩⟩,⟨⟨Z375,Z4314,Z375,Z375⟩,⟨Z1360,Z6130,Z1360,Z1360⟩,⟨(R u122 Z2179 122),Z7102,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z612 u74 74),Z4532,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1547 96),(R Z6494 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2335 125),Z7302,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4754,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z6779,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z7472,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3810⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,⟨(R u21 Z1149 21),Z5298,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2021,(R Z6985 u89 89),Z2021,Z2021⟩,⟨(R (R Z3051 u115 115) u121 121),Z7801,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4366,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1404,Z6234,Z1404,Z1404⟩,⟨Z2224,Z7143,Z2224,Z2224⟩,Z3339⟩,⟨⟨Z660,Z4592,Z660,Z660⟩,⟨(R u32 Z1578 32),Z6571,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z7343 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3613⟩,⟨⟨(R Z933 u114 114),Z4790,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1822,Z6810,Z1822,Z1822⟩,⟨Z2734,Z7524,Z2734,Z2734⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3990,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1014 u52 52),Z4873,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6864,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2823 119),Z7590,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z297,Z4210,Z297,Z297⟩,⟨(R u32 Z1215 32),Z5980,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z7046 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨(R u96 Z1445 96),Z6350,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3434⟩,⟨⟨Z721,Z4676,Z721,Z721⟩,⟨(R u96 Z1645 96),Z6729,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7403,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1035 116),Z5042,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1956,(R Z6910 u74 74),Z1956,Z1956⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7692 u89 89),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z335,Z4262,Z335,Z335⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6066,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7082,Z2136,Z2136⟩,(R u125 Z3249 125)⟩,⟨⟨Z568,Z4490,Z568,Z568⟩,⟨Z1519,Z6413,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R Z7263 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3464⟩,⟨⟨Z767,Z4730,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6753 u74 74) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7445,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3719⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,⟨Z1134,Z5157,Z1134,Z1134⟩,⟨(R Z2002 u55 55),Z6954,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u51 Z3016 51),Z7741,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z380,Z4330,Z380,Z380⟩,⟨Z1373,Z6150,Z1373,Z1373⟩,⟨Z2199,(R Z7120 u89 89),Z2199,Z2199⟩,Z3317⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u96 Z1557 96),(R Z6514 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2340 125),Z7311,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4759,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1773 51),Z6788,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7493,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3823⟩⟩,⟨⟨⟨Z267,Z4150,Z267,Z267⟩,⟨(R u21 Z1162 21),Z5473,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2030,Z6993,Z2030,Z2030⟩,(R u122 (R u116 Z3080 116) 122)⟩,⟨⟨Z472,Z4386,Z472,Z472⟩,⟨(R Z1408 u89 89),Z6254,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2229,Z7156,Z2229,Z2229⟩,Z3375⟩,⟨⟨Z668,Z4602,Z668,Z668⟩,⟨(R u96 Z1599 96),Z6575,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R Z7348 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3617⟩,⟨⟨(R u51 Z943 51),Z4802,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u116 Z1847 116),(R Z6829 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2754,Z7532,Z2754,Z2754⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z4912,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1923 u117 117),Z6888,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7598,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z305,Z4222,Z305,Z305⟩,⟨(R u96 Z1229 96),Z5996,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z7058,Z2079,Z2079⟩,(R Z3184 u58 58)⟩,⟨⟨(R Z536 u9 9),Z4446,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1452 96),Z6364,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7220 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3446⟩,⟨⟨Z741,Z4684,Z741,Z741⟩,⟨(R u96 Z1649 96),Z6735,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z7412 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3675⟩⟩,⟨⟨⟨Z148,Z4066,Z148,Z148⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5067,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1966,Z6923,Z1966,Z1966⟩,⟨(R u122 Z2985 122),(R Z7700 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z348 u67 67),Z4278,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1310,Z6082,Z1310,Z1310⟩,⟨(R Z2159 u58 58),Z7087,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u125 Z3253 125)⟩,⟨⟨Z581,Z4502,Z581,Z581⟩,⟨(R u32 Z1523 32),Z6418,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2306,(R Z7276 u74 74),Z2306,Z2306⟩,Z3491⟩,⟨⟨Z771,Z4737,Z771,Z771⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6759 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7453,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3756⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4110,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1140,Z5176,Z1140,Z1140⟩,⟨(R u119 Z2013 119),Z6962,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3031,Z7761,Z3031,Z3031⟩⟩,⟨⟨Z389,Z4342,Z389,Z389⟩,⟨Z1378,(R Z6182 u74 74),Z1378,Z1378⟩,⟨Z2208,Z7128,Z2208,Z2208⟩,Z3323⟩,⟨⟨Z634,Z4562,Z634,Z634⟩,⟨(R u96 Z1561 96),Z6536,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z7318,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3557⟩,⟨⟨Z883,Z4767,Z883,Z883⟩,⟨(R u51 Z1785 51),Z6796,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 Z2672 116),(R Z7512 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4166,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u119 Z1184 119),Z5879,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2039 48),Z7002,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 (R u116 Z3092 116) 122)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4398,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1413,Z6285,Z1413,Z1413⟩,⟨Z2234,(R Z7179 u74 74),Z2234,Z2234⟩,Z3393⟩,⟨⟨Z676,Z4618,Z676,Z676⟩,⟨(R u96 Z1603 96),Z6610,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z7357,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3632⟩,⟨⟨(R u51 Z955 51),Z4806,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 Z1854 116),(R Z6834 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7541,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4816,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1864 116),Z6848,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7579 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z288,Z4182,Z288,Z288⟩,⟨(R Z1195 u85 85),Z5955,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z7017,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3147 125)⟩,⟨⟨Z518,Z4408,Z518,Z518⟩,⟨(R u32 Z1424 32),Z6310,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2239,(R Z7193 u74 74),Z2239,Z2239⟩,Z3417⟩,⟨⟨Z697,Z4642,Z697,Z697⟩,⟨(R u96 Z1608 96),(R Z6714 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z7368,Z2401,Z2401⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1025 116),Z4929,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1931,Z6899,Z1931,Z1931⟩,⟨(R (R Z2862 u52 52) u55 55),Z7610,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z310,Z4236,Z310,Z310⟩,⟨(R u96 Z1241 96),(R Z6034 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7068,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u125 Z3194 125)⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u21 Z1471 21),Z6374,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2274 112),(R (R Z7243 u74 74) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3454⟩,⟨⟨Z749,Z4698,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6741,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z7418,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3697⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨(R u21 Z1101 21),Z5093,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1973,Z6939,Z1973,Z1973⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7713 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z356,Z4302,Z356,Z356⟩,⟨(R u122 Z1348 122),Z6114,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 Z2168 122),Z7098,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R u32 Z1534 32),Z6424,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2329 125),Z7298,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3505⟩,⟨⟨Z777,Z4751,Z777,Z777⟩,⟨(R Z1761 u114 114),Z6770,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2482 112),Z7463,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4126,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1145 u85 85),Z5278,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2018,(R Z6982 u89 89),Z2018,Z2018⟩,⟨(R (R Z3047 u115 115) u121 121),Z7780,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z403,Z4354,Z403,Z403⟩,⟨Z1395,(R Z6202 u74 74),Z1395,Z1395⟩,⟨Z2217,Z7137,Z2217,Z2217⟩,Z3333⟩,⟨⟨Z648,Z4582,Z648,Z648⟩,⟨(R u32 Z1575 32),Z6551,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z7325,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3572⟩,⟨⟨Z920,Z4779,Z920,Z920⟩,⟨(R (R Z1815 u67 67) u115 115),Z6804,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7520 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,Z4859,Z990,Z990⟩,⟨(R (R Z1893 u5 5) u33 33),Z6856,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),(R Z7586 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z294,Z4198,Z294,Z294⟩,⟨(R u32 Z1209 32),Z5970,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨(R u32 Z1432 32),Z6324,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3427⟩,⟨⟨Z717,Z4656,Z717,Z717⟩,⟨(R u32 Z1642 32),Z6722,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z7398,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1030 116),Z4961,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1948,(R Z6907 u74 74),Z1948,Z1948⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7688 u89 89),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4250,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1247 96),Z6050,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2133 u121 121),Z7074,(R Z2133 u121 121),(R Z2133 u121 121)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R Z564 u67 67),Z4478,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u125 Z1502 125),Z6410,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2281 112),(R Z7257 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3460⟩,⟨⟨Z764,Z4714,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6749 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2437 112),(R Z7439 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3706⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,⟨(R u21 Z1105 21),Z5106,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1977,Z6950,Z1977,Z1977⟩,⟨Z3005,Z7734,Z3005,Z3005⟩⟩,⟨⟨Z377,Z4318,Z377,Z377⟩,⟨Z1362,Z6134,Z1362,Z1362⟩,⟨(R Z2184 u74 74),Z7105,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z614 u74 74),Z4534,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),(R Z6498 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2337 125),Z7305,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4755,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6780,Z1770,Z1770⟩,⟨(R u112 Z2487 112),Z7481,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3813⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,⟨(R u21 Z1151 21),Z5422,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 Z2022 119),(R Z6987 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3052,Z7810,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z6238,Z1405,Z1405⟩,⟨Z2225,Z7145,Z2225,Z2225⟩,Z3351⟩,⟨⟨Z665,Z4596,Z665,Z665⟩,⟨(R u32 Z1579 32),Z6572,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z7344 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3614⟩,⟨⟨(R Z934 u114 114),Z4799,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1831,Z6811,Z1831,Z1831⟩,⟨Z2748,Z7526,Z2748,Z2748⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z4875,Z1016,Z1016⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,⟨(R u119 Z2833 119),Z7592,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z298,Z4212,Z298,Z298⟩,⟨(R u32 Z1218 32),(R Z5986 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z7053,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z532,Z4438,Z532,Z532⟩,⟨(R u96 Z1446 96),Z6352,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z7217 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3437⟩,⟨⟨(R Z723 u74 74),Z4678,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6731 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z7404,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨Z1957,(R Z6912 u74 74),Z1957,Z1957⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7695 u89 89),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z336,Z4266,Z336,Z336⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6070,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R Z7084 u89 89),Z2138,Z2138⟩,(R u125 Z3250 125)⟩,⟨⟨Z569,Z4492,Z569,Z569⟩,⟨(R u32 Z1520 32),Z6414,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,(R Z7265 u74 74),Z2292,Z2292⟩,Z3465⟩,⟨⟨Z768,Z4733,Z768,Z768⟩,⟨Z1712,(R Z6755 u74 74),Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7446,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4102,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1137,Z5158,Z1137,Z1137⟩,⟨(R u119 Z2006 119),Z6957,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u51 Z3017 51),Z7743,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z382,Z4334,Z382,Z382⟩,⟨Z1374,Z6162,Z1374,Z1374⟩,⟨Z2203,(R Z7121 u89 89),Z2203,Z2203⟩,Z3319⟩,⟨⟨Z621,Z4550,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z6525 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2341 125),Z7312,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4760,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1775 51),Z6791,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7494,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4154,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z5476,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2032 48),Z6996,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u122 Z3081 122)⟩,⟨⟨Z475,Z4388,Z475,Z475⟩,⟨(R Z1409 u89 89),Z6258,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2230,Z7165,Z2230,Z2230⟩,Z3378⟩,⟨⟨Z669,Z4606,Z669,Z669⟩,⟨(R u96 Z1600 96),Z6576,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7351 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3618⟩,⟨⟨(R u51 Z945 51),Z4803,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1848,(R Z6830 u89 89),Z1848,Z1848⟩,⟨(R (R Z2755 u50 50) u53 53),Z7534,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z4915,Z1021,Z1021⟩,⟨Z1924,(R Z6890 u89 89),Z1924,Z1924⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7600,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z306,Z4226,Z306,Z306⟩,⟨(R u96 Z1232 96),Z5998,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,(R u125 (R u122 Z3189 122) 125)⟩,⟨⟨(R Z538 u9 9),Z4448,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1456 96),Z6366,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z7222 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3447⟩,⟨⟨Z742,Z4686,Z742,Z742⟩,⟨(R u96 Z1650 96),(R Z6737 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z7413,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3680⟩⟩,⟨⟨⟨Z150,Z4068,Z150,Z150⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5068,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1969,Z6930,Z1969,Z1969⟩,⟨(R u122 Z2988 122),(R Z7703 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z349 u67 67),Z4288,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1312,Z6094,Z1312,Z1312⟩,⟨(R Z2162 u58 58),Z7088,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u119 Z3254 119)⟩,⟨⟨Z587,Z4506,Z587,Z587⟩,⟨(R u32 Z1530 32),Z6420,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R Z7285 u74 74),Z2313,Z2313⟩,Z3493⟩,⟨⟨Z772,Z4742,Z772,Z772⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6762 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7454,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3758⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4114,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1141,Z5208,Z1141,Z1141⟩,⟨Z2014,Z6963,Z2014,Z2014⟩,⟨Z3032,Z7769,Z3032,Z3032⟩⟩,⟨⟨Z391,Z4344,Z391,Z391⟩,⟨Z1380,(R Z6183 u74 74),Z1380,Z1380⟩,⟨Z2209,Z7129,Z2209,Z2209⟩,Z3325⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4566,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1570,Z6538,Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z7321 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3559⟩,⟨⟨Z894,Z4769,Z894,Z894⟩,⟨(R Z1787 u33 33),Z6797,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2673 116),(R Z7513 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3831⟩⟩,⟨⟨⟨Z277,Z4170,Z277,Z277⟩,⟨Z1191,Z5883,Z1191,Z1191⟩,⟨(R u48 Z2041 48),Z7004,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u122 (R u116 Z3093 116) 122)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4400,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z6287,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,(R Z7180 u74 74),Z2235,Z2235⟩,Z3394⟩,⟨⟨Z692,Z4626,Z692,Z692⟩,⟨(R u96 Z1604 96),Z6612,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7360,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3633⟩,⟨⟨(R u51 Z956 51),Z4807,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u116 Z1856 116),(R Z6837 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2774,Z7544,Z2774,Z2774⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29770 ok29770)
