import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s24092 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 7231763265011608305676) (lf 1204359) (lf 1204359)) (node (lf 34638307680295) (lf 7305793441184017317910) (lf 34638307680295) (lf 34638307680295)) (lf 12765696389844702937114) (lf 3506553)) (node (node (lf 7600770206283894702214) (lf 9002893890470824935436) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12684992669) (lf 9224434971037418749978) (lf 12684992669) (lf 12684992669)) (lf 1117020816129196200) (lf 878294296917508126)) (node (node (lf 10537361549) (lf 1062927584633176078) (lf 10537361549) (lf 10537361549)) (node (lf 12101532535098593321028) (lf 891820483057057830) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 69277286588502) (lf 1135009371618508858)) (node (node (lf 130304812884133) (lf 115454224252948) (lf 130304812884133) (lf 130304812884133)) (node (lf 49483795300435) (lf 9224281872839343685702) (lf 49483795300435) (lf 49483795300435)) (lf 1056889) (lf 7600878300367170224158))) (node (node (node (lf 1237127) (lf 1098955282677137420) (lf 1237127) (lf 1237127)) (node (lf 8120639543) (lf 8707601877799440515098) (lf 8120639543) (lf 8120639543)) (lf 1745101) (lf 878294295977984016)) (node (node (lf 46731190542357) (lf 945833992576466958) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 945846087204618276) (lf 12819292319) (lf 12819292319)) (lf 132507057627309) (lf 1134999476013858856)) (node (node (lf 270361) (lf 738672804676943892) (lf 270361) (lf 270361)) (node (lf 8634004080183119200394) (lf 1126010965704917030) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528440295481) (lf 1135019269370642508)) (node (node (lf 3154436111) (lf 1062958370958917652) (lf 3154436111) (lf 3154436111)) (lf 46734814781461) (lf 3375389) (lf 9371927876426256826426))) (node (node (node (lf 9597722763) (lf 9224065668171392303116) (lf 9597722763) (lf 9597722763)) (node (lf 4094124083) (lf 909811792090644506) (lf 4094124083) (lf 4094124083)) (lf 8523603999) (lf 810737553325326360)) (node (node (lf 100615985504407) (lf 7231817309306648477710) (lf 100615985504407) (lf 100615985504407)) (node (lf 1663171) (lf 8560181053094384680996) (lf 1663171) (lf 1663171)) (lf 62129722695729) (lf 954858789453594670)) (node (node (lf 3087335463) (lf 891797393312530452) (lf 3087335463) (lf 3087335463)) (node (lf 13758980237) (lf 1098986069003108402) (lf 13758980237) (lf 13758980237)) (lf 69277487677498) (lf 1144034163059310682)) (node (node (lf 16174686383) (lf 6051225692985136201750) (lf 16174686383) (lf 16174686383)) (lf 65426781003799) (lf 3506491) (lf 891797393312587802))) (node (node (node (lf 918820095555379338) (lf 945832893064986636) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451705688218) (lf 8707755000186771390490) (lf 137451705688218) (lf 137451705688218)) (lf 135255501365446) (lf 819744752848519196)) (node (node (lf 31887850700827) (lf 9002749776382260445198) (lf 31887850700827) (lf 31887850700827)) (node (lf 5771952199) (lf 9076843009546522525732) (lf 5771952199) (lf 5771952199)) (lf 68727329169461) (lf 837769597188259894)) (node (node (lf 3959808045) (lf 1098968476816801812) (lf 3959808045) (lf 3959808045)) (node (lf 113813078204559) (lf 1126034055449444402) (lf 113813078204559) (lf 113813078204559)) (lf 16980599029) (lf 9371657641756916432920)) (node (node (lf 29140480991253) (lf 9002749780780306956310) (lf 29140480991253) (lf 29140480991253)) (lf 5973401625) (lf 3359067) (lf 108860308766758)))) (node (node (node (node (lf 1335435) (lf 9076437672385918910476) (lf 1335435) (lf 1335435)) (node (lf 65424633258023) (lf 8707745990788493377558) (lf 65424633258023) (lf 65424633258023)) (lf 16846119115) (lf 3441021)) (node (node (lf 82209907429036952849072140) (lf 9224263826554996965388) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 882795691481808932) (lf 4228341807) (lf 4228341807)) (lf 16846250187) (lf 918823944785068062)) (node (node (lf 17044242358287) (lf 7453367389375915655182) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012101) (lf 1062957271447273510) (lf 15638012101) (lf 15638012101)) (lf 140204444672231) (lf 954873083104755784)) (node (node (lf 1062952877965025444) (lf 135247849472020) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410819158163) (lf 9003074072938827055186) (lf 120410819158163) (lf 120410819158163)) (lf 3482023) (lf 9297996769550045495326))) (node (node (node (lf 13355901063) (lf 675616912469835788) (lf 13355901063) (lf 13355901063)) (node (lf 3825541145) (lf 84665751093274) (lf 3825541145) (lf 3825541145)) (lf 1679517) (lf 837759150552727568)) (node (node (lf 46732801187861) (lf 5682272792713718054926) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 1107975676205875236) (lf 17114325151) (lf 17114325151)) (lf 1135037413930401964) (lf 837764099630121004)) (node (node (lf 29140078370853) (lf 891795194289242132) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162635) (lf 1108000964973576230) (lf 59928820162635) (lf 59928820162635)) (lf 136905775554793) (lf 963886881576763476)) (node (node (lf 12752117902) (lf 1098989367538040852) (lf 12752117902) (lf 12752117902)) (lf 14295916741) (lf 3490077) (lf 693632410155433998))) (node (node (node (lf 13624270987) (lf 7305649320498383061004) (lf 13624270987) (lf 13624270987)) (node (lf 4228341787) (lf 1098962979258777626) (lf 4228341787) (lf 4228341787)) (lf 1925351) (lf 900827138058944536)) (node (node (lf 7896026205551422750854) (lf 8559982882616152113166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5167980613) (lf 9224263839749136498724) (lf 5167980613) (lf 5167980613)) (lf 16175136944) (lf 819754099167117364)) (node (node (lf 26940786663461) (lf 1062934181702746132) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 1044943972181000242) (lf 130305886822541) (lf 130305886822541)) (lf 9372081034555501002938) (lf 1144052856904466556)) (node (node (lf 11879653521) (lf 7453178242589612261398) (lf 11879653521) (lf 11879653521)) (lf 103367511432038389123694614) (lf 3506497) (lf 1125984577425514522))) (node (node (node (lf 1171471) (lf 1107962482066243596) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 8560199061995336056858) (lf 8389107771) (lf 8389107771)) (lf 65978214719560) (lf 900827138327379996)) (node (node (lf 87421711769747) (lf 882783596853903374) (lf 87421711769747) (lf 87421711769747)) (node (lf 127008023109831) (lf 9224434976534976888868) (lf 127008023109831) (lf 127008023109831)) (lf 68177573347380) (lf 981884785264377910)) (node (node (lf 1417261) (lf 107756703236116) (lf 1417261) (lf 1417261)) (node (lf 113813011087502) (lf 8707773037675025088580) (lf 113813011087502) (lf 113813011087502)) (lf 16980484285) (lf 7600878297068635340824)) (node (node (lf 93091568025198314593222676) (lf 882787994900414486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8120901705) (lf 3408225) (lf 115457378631730)))) (node (node (node (node (lf 873787397950750854) (lf 76968364245004) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 93696104730989123407757334) (lf 9224480004834669281302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 120410684874907) (lf 3359103)) (node (node (lf 11879456911) (lf 9003074034455920082956) (lf 11879456911) (lf 11879456911)) (node (lf 8523341879) (lf 1044925280483065892) (lf 8523341879) (lf 8523341879)) (lf 68727060930605) (lf 1134996726899245086)) (node (node (lf 87421577519247) (lf 9076680867865308987406) (lf 87421577519247) (lf 87421577519247)) (node (lf 49483258363979) (lf 909835981346619430) (lf 49483258363979) (lf 49483258363979)) (lf 9372063017957968363734) (lf 1135017068199903304)) (node (node (lf 1433647) (lf 945863679390810132) (lf 1433647) (lf 1433647)) (lf 8929188018558074372242) (lf 3457297) (lf 7600869301964008489006))) (node (node (node (lf 13490135185) (lf 693631311784656908) (lf 13490135185) (lf 13490135185)) (node (lf 12416639129) (lf 945840589646381082) (lf 12416639129) (lf 12416639129)) (lf 6376087631) (lf 954852740864573456)) (node (node (lf 47830836387863) (lf 7231799294908138962958) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564857) (lf 7748515306650433257508) (lf 1564857) (lf 1564857)) (lf 8523472943) (lf 1080958479508570156)) (node (node (lf 28590255439909) (lf 1062931982679457812) (lf 28590255439909) (lf 28590255439909)) (node (lf 59928551661581) (lf 1099008059235991590) (lf 59928551661581) (lf 59928551661581)) (lf 136905708339384) (lf 1135023665269669972)) (node (node (lf 3288703017) (lf 1062964968028782612) (lf 3288703017) (lf 3288703017)) (lf 134154714497220) (lf 3424553) (lf 107756703195156))) (node (node (node (lf 42333143965709) (lf 8707601870102859120652) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 7748515301152875118618) (lf 67623924949019) (lf 67623924949019)) (lf 1990891) (lf 981874339165716504)) (node (node (lf 10330573028833030774806) (lf 738668406764765198) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 954875284611965122) (lf 9224281854147646013476) (lf 954875284611965122) (lf 954875284611965122)) (lf 16443662547) (lf 927840490224205876)) (node (node (lf 57728185999399) (lf 90162503909396) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465223) (lf 1126010965704917042) (lf 5436465223) (lf 5436465223)) (lf 2072701) (lf 8855391997673941401616)) (node (node (lf 3624304691) (lf 738672804811276310) (lf 3624304691) (lf 3624304691)) (lf 135804116066455) (lf 3457353) (lf 882795691481792545))) (node (node (node (lf 43433863667727) (lf 945832893065084940) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 9224281848650087874586) (lf 8389107757) (lf 8389107757)) (lf 136905372803303) (lf 963859940924637212)) (node (node (lf 8043618172539944263818) (lf 1044913185855160334) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486466154191170060422) (lf 108856349179942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1135043461982863540) (lf 918836589504331834)) (node (node (lf 7315234853) (lf 127550328455188) (lf 7315234853) (lf 7315234853)) (node (lf 5436448841) (lf 8560235113882099269700) (lf 5436448841) (lf 5436448841)) (lf 8523800639) (lf 9371657643955939688476)) (node (node (lf 134152768102564) (lf 1044917583901671446) (lf 134152768102564) (lf 134152768102564)) (lf 52232909905995) (lf 3514795) (lf 1044942874347372612)))) (node (node (node (node (lf 303125) (lf 909804095509004300) (lf 303125) (lf 303125)) (node (lf 1515577) (lf 7305649328194964455450) (lf 1515577) (lf 1515577)) (lf 1794261) (lf 878285499884830736)) (node (node (lf 14161240211) (lf 738668406630416398) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 1125990074983694372) (lf 12819325111) (lf 12819325111)) (lf 68177238007852) (lf 837761900606865448)) (node (node (lf 104464276209806) (lf 9224281842053018107918) (lf 104464276209806) (lf 104464276209806)) (node (lf 129206509478091) (lf 1098987168514752550) (lf 129206509478091) (lf 129206509478091)) (lf 9372058511608756486326) (lf 981896879892283468)) (node (node (lf 3154436111) (lf 1107993268392067092) (lf 3154436111) (lf 3154436111)) (lf 48933972369477) (lf 3424537) (lf 9298113875234985246772))) (node (node (node (lf 109961364504710) (lf 7748326142271943819276) (lf 109961364504710) (lf 109961364504710)) (node (lf 12416524441) (lf 1107970178647638042) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 1116982327450206224)) (node (node (lf 47282624069655) (lf 9224047654872394416142) (lf 47282624069655) (lf 47282624069655)) (node (lf 1515697) (lf 9076680879959936892964) (lf 1515697) (lf 1515697)) (lf 8456355886) (lf 810743601377476654)) (node (node (lf 98967322140834) (lf 738675003700232212) (lf 98967322140834) (lf 98967322140834)) (node (lf 13758980293) (lf 891820483057057842) (lf 13758980293) (lf 13758980293)) (lf 69827377979451) (lf 1135024766928781398)) (node (node (lf 7583703057) (lf 1108015258624950292) (lf 7583703057) (lf 7583703057)) (lf 52232641470535) (lf 3424565) (lf 891795194289332246))) (node (node (node (lf 95117487743115) (lf 76969169698828) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001528610971) (lf 9076680874462378754074) (lf 138001528610971) (lf 138001528610971)) (lf 1089999768120737954) (lf 756694358065217564)) (node (node (lf 32437673631771) (lf 7453223274187839537166) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 9076743930354720194596) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 1080962877555081268)) (node (node (lf 12416524453) (lf 909817289648668692) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 1126015363751493682) (lf 52232104534031) (lf 52232104534031)) (lf 14020102025499227619388) (lf 6862900447727854010392)) (node (node (lf 31339638579221) (lf 7453223278585886048278) (lf 31339638579221) (lf 31339638579221)) (lf 135254360244374) (lf 3391829) (lf 1044925280483049505))) (node (node (node (lf 96217938927759) (lf 7453367388276404027404) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091067) (lf 8707908122574102265882) (lf 16980091067) (lf 16980091067)) (lf 136904835670185) (lf 1116982328255512604)) (node (node (lf 85835946946058649289785356) (lf 1125977980355788814) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874311) (lf 129749620244518) (lf 57729796874311) (lf 57729796874311)) (lf 69827109511255) (lf 963872585778118714)) (node (node (lf 90673421238059478307602444) (lf 137447141064724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 8707908145663846449220) (lf 5436416017) (lf 5436416017)) (lf 17114808510) (lf 6715398556030482104350)) (node (node (lf 31339772796951) (lf 1125982378402299926) (lf 31339772796951) (lf 31339772796951)) (lf 50033349713947) (lf 3482023) (lf 639588114242846732))))) (node (node (node (node (node (lf 1335431) (lf 7748272099076415275020) (lf 1335431) (lf 1335431)) (node (lf 34638307680279) (lf 7453367393773962166294) (lf 34638307680279) (lf 34638307680279)) (lf 14698569931) (lf 3375485)) (node (node (lf 7600842263877932630150) (lf 9076680866765797359628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980091053) (lf 9224470999834437779482) (lf 16980091053) (lf 16980091053)) (lf 1117024664621220008) (lf 810737553727979550)) (node (node (lf 12684861581) (lf 1098956382189010958) (lf 12684861581) (lf 12684861581)) (node (lf 128106595147973) (lf 909834881834975270) (lf 128106595147973) (lf 128106595147973)) (lf 69277286588470) (lf 1135014320964337722)) (node (node (lf 130303739076749) (lf 127550328553492) (lf 130303739076749) (lf 130303739076749)) (node (lf 5772050515) (lf 8707908146763358076998) (lf 5772050515) (lf 5772050515)) (lf 1056881) (lf 9297978755151535980574))) (node (node (node (lf 1630343) (lf 1107962482066096140) (lf 1630343) (lf 1630343)) (node (lf 3825639465) (lf 9002749782979330211866) (lf 3825639465) (lf 3825639465)) (lf 2072789) (lf 774708755769425936)) (node (node (lf 46732801155093) (lf 1098956382188765198) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 1044925280483164196) (lf 17114325175) (lf 17114325175)) (lf 1135039063399416012) (lf 1135014319756378152)) (node (node (lf 270353) (lf 82465922400276) (lf 270353) (lf 270353)) (node (lf 8634058123378647646346) (lf 1044950569250865190) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528306077785) (lf 1144026466477916236)) (node (node (lf 104465417232526) (lf 1126008766681628692) (lf 104465417232526) (lf 104465417232526)) (lf 64327135158293) (lf 3391773) (lf 693631310643806220))) (node (node (node (lf 10403029131) (lf 738667307253137420) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487963) (lf 945840589646479386) (lf 33539064487963) (lf 33539064487963)) (lf 729169) (lf 837759151089598488)) (node (node (lf 118208171548823) (lf 7305604285601620901902) (lf 118208171548823) (lf 118208171548823)) (node (lf 1728707) (lf 8707755005684329529380) (lf 1728707) (lf 1728707)) (lf 111225898279994892218925104) (lf 963877534318641198)) (node (node (lf 3624206375) (lf 909811792090447892) (lf 3624206375) (lf 3624206375)) (node (lf 130305886871693) (lf 1107993268392067122) (lf 130305886871693) (lf 130305886871693)) (lf 140204713140411) (lf 1135039058432458864)) (node (node (lf 11879686313) (lf 693636808537489430) (lf 11879686313) (lf 11879686313)) (lf 65426780905495) (lf 3375425) (lf 909811792090505242))) (node (node (node (lf 918828891648401546) (lf 1044912086343532556) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548349) (lf 9002902905366661087258) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 837759151358033948)) (node (node (lf 49480036745243) (lf 9076536752677232869390) (lf 49480036745243) (lf 49480036745243)) (node (lf 5772001351) (lf 9224416962136467374116) (lf 5772001351) (lf 5772001351)) (lf 68177774944340) (lf 900827140072210486)) (node (node (lf 376876) (lf 1107975676205760532) (lf 376876) (lf 376876)) (node (lf 13893189830) (lf 1126035154961088562) (lf 13893189830) (lf 13893189830)) (lf 16980599021) (lf 6862972505321892069400)) (node (node (lf 64324987412517) (lf 9076536757075279380502) (lf 64324987412517) (lf 64324987412517)) (lf 5973385289) (lf 3391835) (lf 107756703334433)))) (node (node (node (node (lf 1597579) (lf 675616911396077580) (lf 1597579) (lf 1597579)) (node (lf 65424633258007) (lf 9076680872263355498518) (lf 65424633258007) (lf 65424633258007)) (lf 14698504347) (lf 3473789)) (node (node (lf 10035389090458612408332) (lf 8707773006888699510796) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341791) (lf 891802890870767652) (lf 4228341791) (lf 4228341791)) (lf 137454793089226) (lf 927848736225869854)) (node (node (lf 52228882915343) (lf 7748515294555805351950) (lf 52228882915343) (lf 52228882915343)) (node (lf 127556839325892) (lf 1098986069003108390) (lf 127556839325892) (lf 127556839325892)) (lf 140204444672215) (lf 954873085252239432)) (node (node (lf 1062946280693858444) (lf 137447141163028) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 133605092909203) (lf 9076861049233799479378) (lf 133605092909203) (lf 133605092909203)) (lf 3514795) (lf 9371783745845017919518))) (node (node (node (lf 11342585991) (lf 7231799293808627335180) (lf 11342585991) (lf 11342585991)) (node (lf 8120639513) (lf 882790193923670042) (lf 8120639513) (lf 8120639513)) (lf 2072733) (lf 900809545336029200)) (node (node (lf 5704687637) (lf 6051207674188580175886) (lf 5704687637) (lf 5704687637)) (node (lf 1056817) (lf 1125990074983792676) (lf 1056817) (lf 1056817)) (lf 1135039063399170220) (lf 918828892922937388)) (node (node (lf 3020234789) (lf 909809593067159572) (lf 3020234789) (lf 3020234789)) (node (lf 59928551710789) (lf 1126015363751493670) (lf 59928551710789) (lf 59928551710789)) (lf 136905775554745) (lf 981901277938794580)) (node (node (lf 3288719401) (lf 1107996566926999572) (lf 3288719401) (lf 3288719401)) (lf 16443416787) (lf 3359007) (lf 693632416597884942))) (node (node (node (lf 13624369291) (lf 7453223273088327909388) (lf 13624369291) (lf 13624369291)) (node (lf 8254906427) (lf 1107970178647736346) (lf 8254906427) (lf 8254906427)) (lf 1990887) (lf 918823944382414872)) (node (node (lf 1253401) (lf 9002704740385986658318) (lf 1253401) (lf 1253401)) (node (lf 5704851525) (lf 7748542328248197529636) (lf 5704851525) (lf 5704851525)) (lf 132506990739632) (lf 837768497676632116)) (node (node (lf 31338833174565) (lf 1098962979258581012) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480269) (lf 945866977925742642) (lf 15906480269) (lf 15906480269)) (lf 9372081034554964132026) (lf 5829855753602429288464)) (node (node (lf 16174686377) (lf 8707556839604143472662) (lf 16174686377) (lf 16174686377)) (lf 135804116164807) (lf 3522881) (lf 1125984577896005658))) (node (node (node (lf 25840603766799) (lf 1125976880844161036) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 8707773014585280905242) (lf 4094074909) (lf 4094074909)) (lf 65978214719528) (lf 918823944650850332)) (node (node (lf 6862900449933387776138) (lf 891790796242862094) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486466157489772093634) (lf 9224471005331995918372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104933028021) (lf 1135007172595253302)) (node (node (lf 3288703013) (lf 108856349081620) (lf 3288703013) (lf 3288703013)) (node (lf 5436465229) (lf 9002920942854914785348) (lf 5436465229) (lf 5436465229)) (lf 2089087) (lf 9297978751853001097240)) (node (node (lf 134702591025317) (lf 891795194289373206) (lf 134702591025317) (lf 134702591025317)) (lf 5973286937) (lf 3440993) (lf 134148203626529)))) (node (node (node (node (lf 172045) (lf 76969169551372) (lf 172045) (lf 172045)) (node (lf 104465954168982) (lf 738675003834531866) (lf 104465954168982) (lf 104465954168982)) (lf 138003407855771) (lf 3383707)) (node (node (lf 96766755192972) (lf 9224434963340837355532) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228243487) (lf 1062939679260983332) (lf 4228243487) (lf 4228243487)) (lf 62129722466349) (lf 774711505823563816)) (node (node (lf 855771350710796430) (lf 9224254820455253835790) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5235114059) (lf 945864778902454310) (lf 5235114059) (lf 5235114059)) (lf 9372063017957968232630) (lf 1135017070347386952)) (node (node (lf 3288719399) (lf 1044942872669356052) (lf 3288719399) (lf 3288719399)) (lf 8929206032956583854226) (lf 3522833) (lf 7896044228741662457902))) (node (node (node (lf 13490266257) (lf 7231817308207136849932) (lf 13490266257) (lf 13490266257)) (node (lf 16711622839) (lf 1044919782924927002) (lf 16711622839) (lf 16711622839)) (lf 8523604059) (lf 954870333050617872)) (node (node (lf 47832447000599) (lf 7305586271203111387150) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564849) (lf 8560172045895129923620) (lf 1564849) (lf 1564849)) (lf 8456634446) (lf 1116987276527599660)) (node (node (lf 99517413531813) (lf 1098960780235292692) (lf 99517413531813) (lf 99517413531813)) (node (lf 12248998395249496195084) (lf 1108015258624950310) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905574121656) (lf 1135023667417153620)) (node (node (lf 7583703085) (lf 1098993765584617492) (lf 7583703085) (lf 7583703085)) (lf 1761367) (lf 3457321) (lf 115454224113684))) (node (node (node (lf 3020136461) (lf 9002749775282748817420) (lf 3020136461) (lf 3020136461)) (node (lf 8254873627) (lf 8560172040397571784730) (lf 8254873627) (lf 8254873627)) (lf 1925315) (lf 1116982327987077144)) (node (node (lf 10330573028833030774804) (lf 738668407570071566) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 112163609419970) (lf 8560235096289913225252) (lf 112163609419970) (lf 112163609419970)) (lf 16846348531) (lf 954862087988478004)) (node (node (lf 10920724719606218145828) (lf 90163309215764) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302214727) (lf 1044950569250865202) (lf 5302214727) (lf 5302214727)) (lf 68727732084845) (lf 5829873772398985314328)) (node (node (lf 3892740147) (lf 738672805616582678) (lf 3892740147) (lf 3892740147)) (lf 135254360342726) (lf 3539273) (lf 882795695575695396))) (node (node (node (lf 42884040736783) (lf 1062926485121548300) (lf 42884040736783) (lf 42884040736783)) (node (lf 8389107741) (lf 8560235090792355086362) (lf 8389107741) (lf 8389107741)) (lf 136905372803273) (lf 963877533110681628)) (node (node (lf 8043618171440365453450) (lf 1062927584633077774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 111055640870950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1117027414004367540) (lf 918841538850160698)) (node (node (lf 7315365933) (lf 129749620146196) (lf 7315365933) (lf 7315365933)) (node (lf 7583965261) (lf 8707809066472044118084) (lf 7583965261) (lf 7583965261)) (lf 115457138711704186634616894) (lf 9297996768450533867548)) (node (node (lf 134153036538020) (lf 1062931982679588886) (lf 134153036538020) (lf 134153036538020)) (lf 67626341195859) (lf 3539297) (lf 1098986069003108385)))) (node (node (node (node (lf 565269) (lf 945832893064839180) (lf 565269) (lf 565269)) (node (lf 3825655861) (lf 7453223280784909303834) (lf 3825655861) (lf 3825655861)) (lf 1794253) (lf 734172510832263184)) (node (node (lf 115459056910483) (lf 78067875872782) (lf 115459056910483) (lf 115459056910483)) (node (lf 12819325103) (lf 882795691481907236) (lf 12819325103) (lf 12819325103)) (lf 61579966644268) (lf 900827139132686376)) (node (node (lf 104464276177038) (lf 9002956941965119864846) (lf 104464276177038) (lf 104464276177038)) (node (lf 113813212455051) (lf 1107994367903711270) (lf 113813212455051) (lf 113813212455051)) (lf 2039929) (lf 1080976071694614604)) (node (node (lf 385063) (lf 1126007667169984532) (lf 385063) (lf 385063)) (lf 64327403610195) (lf 3473689) (lf 9371900851529957670964))) (node (node (node (lf 109962438246534) (lf 8559982881516640485388) (lf 109962438246534) (lf 109962438246534)) (node (lf 16711622825) (lf 1125984577425555482) (lf 16711622825) (lf 16711622825)) (lf 6376054815) (lf 1134996725959720976)) (node (node (lf 47282624118807) (lf 6051225688587089690638) (lf 47282624118807) (lf 47282624118807)) (node (lf 104466222612656) (lf 9224254832549881741348) (lf 104466222612656) (lf 104466222612656)) (lf 1974385) (lf 837765199141748782)) (node (node (lf 98967590576290) (lf 84664945688596) (lf 98967590576290) (lf 98967590576290)) (node (lf 130305886871749) (lf 909834881834975282) (lf 130305886871749) (lf 130305886871749)) (lf 68727731871803) (lf 1144031966183538774)) (node (node (lf 11879702701) (lf 1126029657402867732) (lf 11879702701) (lf 11879702701)) (lf 65427317907539) (lf 3506485) (lf 738675003700289562))) (node (node (node (lf 95118293082253) (lf 882782497342275596) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466222637210) (lf 9224254827052323602458) (lf 104466222637210) (lf 104466222637210)) (lf 16577798375) (lf 774708756574732316)) (node (node (lf 50029859676187) (lf 7748371179367729233934) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 9224317882944665042980) (lf 47834058006599) (lf 47834058006599)) (lf 68727597867093) (lf 1116991674574110772)) (node (node (lf 128105521160357) (lf 945846087204503572) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302214671) (lf 1099005860212703282) (lf 5302214671) (lf 5302214671)) (lf 14020102025499227553852) (lf 7379409281792660979736)) (node (node (lf 33538661834789) (lf 7748371183765775745046) (lf 33538661834789) (lf 33538661834789)) (lf 5973401685) (lf 3359063) (lf 107756703236129))) (node (node (node (lf 113810124972175) (lf 7748515293456293724172) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058221) (lf 9003056027753991962650) (lf 12685058221) (lf 12685058221)) (lf 1117024664621465800) (lf 1134996726765027356)) (node (node (lf 10478020867438799962132) (lf 882783596854001678) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 57730333745221) (lf 134148203626534) (lf 57730333745221) (lf 57730333745221)) (lf 69827109511223) (lf 963877535123947578)) (node (node (lf 130304007577765) (lf 107756703334420) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 9076843027138708570180) (lf 7583965201) (lf 7583965201)) (lf 17114775742) (lf 6862972508620426952734)) (node (node (lf 65424767508531) (lf 882787994900512790) (lf 65424767508531) (lf 65424767508531)) (lf 67626072694811) (lf 3408249) (lf 6051171644292049518604))))) (node (node (node (node (node (lf 1597575) (lf 8559928838321111941132) (lf 1597575) (lf 1597575)) (node (lf 65425170161715) (lf 7748515298953851863062) (lf 65425170161715) (lf 65425170161715)) (lf 16846119123) (lf 3391869)) (node (node (lf 7600842271574514024582) (lf 9224254819355742208012) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564735) (lf 9224480007033692536858) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 837759151492251678)) (node (node (lf 103364630364300) (lf 1107963581577969678) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490512069) (lf 945863679390810150) (lf 13490512069) (lf 13490512069)) (lf 65978684325942) (lf 1144016570873266234)) (node (node (lf 130304812884109) (lf 129749620244500) (lf 130304812884109) (lf 130304812884109)) (node (lf 6040485971) (lf 9224434995226674561094) (lf 6040485971) (lf 6040485971)) (lf 3416479) (lf 7896044219945569435678))) (node (node (node (lf 10134610055) (lf 1125976880844013580) (lf 10134610055) (lf 10134610055)) (node (lf 3825639449) (lf 9076536759274302636058) (lf 3825639449) (lf 3825639449)) (lf 1745053) (lf 810737552788455440)) (node (node (lf 3557007381) (lf 1107963581577723918) (lf 3557007381) (lf 3557007381)) (node (lf 12819226783) (lf 1062939679261081636) (lf 12819226783) (lf 12819226783)) (lf 1135039063399415980) (lf 783720904101576748)) (node (node (lf 1351843) (lf 82466727706644) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 1062964968028782630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 113643749955258445950812216) (lf 963883583041880142)) (node (node (lf 12752126127) (lf 945866977925742612) (lf 12752126127) (lf 12752126127)) (lf 64327135043605) (lf 3440925) (lf 76968364351500))) (node (node (node (lf 13624254603) (lf 738667308058443788) (lf 13624254603) (lf 13624254603)) (node (lf 4228341811) (lf 1044919782925025306) (lf 4228341811) (lf 4228341811)) (lf 1056857) (lf 878304192119652376)) (node (node (lf 100615985488019) (lf 7453178238191565750286) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 9002902910864219226148) (lf 1613893) (lf 1613893)) (lf 16175169768) (lf 1135002774548742190)) (node (node (lf 3624255527) (lf 945840589646282772) (lf 3624255527) (lf 3624255527)) (node (lf 15906480325) (lf 1126007667169984562) (lf 15906480325) (lf 15906480325)) (lf 9372081034555501134042) (lf 1135043456478969976)) (node (node (lf 11879686289) (lf 693636809342795798) (lf 11879686289) (lf 11879686289)) (lf 103367511432038939215151126) (lf 3408193) (lf 909811795781828634))) (node (node (node (lf 918828892453707914) (lf 1062926485121449996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124085) (lf 9224263834251578359834) (lf 4094124085) (lf 4094124085)) (lf 62129453998121) (lf 878304192388087836)) (node (node (lf 49481915793435) (lf 9224110705267177717774) (lf 49481915793435) (lf 49481915793435)) (node (lf 118211393167559) (lf 9003074047650059616292) (lf 118211393167559) (lf 118211393167559)) (lf 68177774944308) (lf 954863187500105782)) (node (node (lf 475180) (lf 1125990074983677972) (lf 475180) (lf 475180)) (node (lf 13893189774) (lf 7453376426261984362564) (lf 13893189774) (lf 13893189774)) (lf 16980549869) (lf 7600842268271616311320)) (node (node (lf 64324987412501) (lf 9224110709665224228886) (lf 64324987412501) (lf 64324987412501)) (lf 8120901717) (lf 3490139) (lf 108856349179937)))) (node (node (node (node (lf 1335443) (lf 693631310173995020) (lf 1335443) (lf 1335443)) (node (lf 65425170161703) (lf 9224254824853300346902) (lf 65425170161703) (lf 65425170161703)) (lf 16846119067) (lf 3506557)) (node (node (lf 9731956877) (lf 9076707888363561631756) (lf 9731956877) (lf 9731956877)) (node (lf 8523341883) (lf 909817289648685092) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 963877533244899358)) (node (node (lf 86441664369572614550798358) (lf 8560172033800502018062) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 1107993268392067110) (lf 1663051) (lf 1663051)) (lf 140204444672183) (lf 963880284506996808)) (node (node (lf 1062952877965025420) (lf 891820483057057812) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8929206034056162730178) (lf 3547567) (lf 9371927861033094037534))) (node (node (node (lf 13490266247) (lf 6051225687487578062860) (lf 13490266247) (lf 13490266247)) (node (lf 12416639157) (lf 891797393312628762) (lf 12416639157) (lf 12416639157)) (lf 1135026967093543068) (lf 900827137522073616)) (node (node (lf 1237015) (lf 675618011981463566) (lf 1237015) (lf 1237015)) (node (lf 96718788214909369626001440) (lf 7305793448880598712356) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523751503) (lf 954857689941966892)) (node (node (lf 3557105701) (lf 945838390622994452) (lf 3557105701) (lf 3557105701)) (node (lf 42336231399437) (lf 1062977062656868390) (lf 42336231399437) (lf 42336231399437)) (lf 136905775456441) (lf 1080980469741125716)) (node (node (lf 3288719377) (lf 1126010965704917012) (lf 3288719377) (lf 3288719377)) (lf 134704470319301) (lf 3490079) (lf 90162369667092))) (node (node (node (lf 1155085) (lf 7748371178268217606156) (lf 1155085) (lf 1155085)) (node (lf 3959840795) (lf 1125984577425653786) (lf 3959840795) (lf 3959840795)) (lf 1892547) (lf 954852741401444376)) (node (node (lf 10330428900450345598996) (lf 9076491716680959082510) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 5704884293) (lf 8707773020082839044132) (lf 5704884293) (lf 5704884293)) (lf 16577896691) (lf 900818892459933748)) (node (node (lf 57727112241189) (lf 1107970178647539732) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1062960569982206002) (lf 1695823) (lf 1695823)) (lf 9298289549712696230074) (lf 6420151563962208682000)) (node (node (lf 16174686353) (lf 9076491721079005593622) (lf 16174686353) (lf 16174686353)) (lf 118211661586583) (lf 3547567) (lf 90162503909409))) (node (node (node (lf 43432789811215) (lf 882782497342373900) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 9002920919765170602010) (lf 8389107765) (lf 8389107765)) (lf 61579698176040) (lf 927831143905607708)) (node (node (lf 8043492070650799079562) (lf 909805195020779534) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7896134315035445444742) (lf 9224480012531250675748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136905641074869) (lf 1135014320695902262)) (node (node (lf 7315267629) (lf 111055640772628) (lf 7315267629) (lf 7315267629)) (node (lf 5436465225) (lf 9076707919149887209540) (lf 5436465225) (lf 5436465225)) (lf 8523833463) (lf 9371765728147973521432)) (node (node (lf 103366442524836) (lf 909809593067290646) (lf 103366442524836) (lf 103366442524836)) (lf 8120901657) (lf 3473761) (lf 137447141163041)))) (node (node (node (node (lf 303117) (lf 882782497342128140) (lf 303117) (lf 303117)) (node (lf 135252279746710) (lf 738675004639838234) (lf 135252279746710) (lf 135252279746710)) (lf 138003407790235) (lf 3506559)) (node (node (lf 10403111059) (lf 675618010907705358) (lf 10403111059) (lf 10403111059)) (node (lf 8523341871) (lf 1098968476816818212) (lf 8523341871) (lf 8523341871)) (lf 68726792233005) (lf 878297596123529256)) (node (node (lf 87421510402190) (lf 9224263827654508593166) (lf 87421510402190) (lf 87421510402190)) (node (lf 6040420427) (lf 1044943972181000230) (lf 6040420427) (lf 6040420427)) (lf 9150697582724241866934) (lf 954875282128011340)) (node (node (lf 401455) (lf 1062957271447273492) (lf 401455) (lf 401455)) (lf 8929206034056095482002) (lf 3375385) (lf 8043618181331607306286))) (node (node (node (lf 13490266265) (lf 7305604284502109274124) (lf 13490266265) (lf 13490266265)) (node (lf 12416622745) (lf 1062934181702844442) (lf 12416622745) (lf 12416622745)) (lf 6376087583) (lf 963877532305375248)) (node (node (lf 47832447049751) (lf 7453160223793056235534) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 8707745998485074772004) (lf 1548473) (lf 1548473)) (lf 8456634414) (lf 1135001675037114412)) (node (node (lf 810742502202319010) (lf 1107967979624251412) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12249124497688531386380) (lf 1126029657402867750) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056315) (lf 981902377450422358)) (node (node (lf 3288670225) (lf 1099005860212703252) (lf 3288670225) (lf 3288670225)) (lf 48934106587207) (lf 3457325) (lf 134148203487252))) (node (node (node (lf 5167620109) (lf 9076536751577721241612) (lf 5167620109) (lf 5167620109)) (node (lf 94905178124558541550665754) (lf 8707745992987516633114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925283) (lf 1134996726496591896)) (node (node (lf 12349284502) (lf 7231862345302922264590) (lf 12349284502) (lf 12349284502)) (node (lf 116561655931074) (lf 8707809048879858073636) (lf 116561655931074) (lf 116561655931074)) (lf 16577880275) (lf 963869287243235380)) (node (node (lf 10920940896786848227364) (lf 882795691481792532) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 43435743043599) (lf 1062964968028782642) (lf 43435743043599) (lf 43435743043599)) (lf 68727732019261) (lf 6715317487938654404632)) (node (node (lf 3892756531) (lf 7231862349700968775702) (lf 3892756531) (lf 3892756531)) (lf 118211594469526) (lf 3391821) (lf 891802890870751265))) (node (node (node (lf 113809185431691) (lf 1098955282677383180) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107381) (lf 9002956948562189631514) (lf 12685107381) (lf 12685107381)) (lf 136905372803241) (lf 981874339434151964)) (node (node (lf 8043618172539877081226) (lf 1098956382188912654) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 115454224252966) (lf 1646665) (lf 1646665)) (lf 1135041812513849524) (lf 927848738104918074)) (node (node (lf 7315234829) (lf 134148203528212) (lf 7315234829) (lf 7315234829)) (node (lf 5436448785) (lf 9076743947946906239044) (lf 5436448785) (lf 5436448785)) (lf 140204578889919) (lf 9371783744745506291740)) (node (node (lf 1499191) (lf 1098960780235423766) (lf 1499191) (lf 1499191)) (lf 52232909840411) (lf 3408241) (lf 1098993765584617505)))) (node (node (node (node (lf 565285) (lf 1044912086343385100) (lf 565285) (lf 565285)) (node (lf 3825655849) (lf 7748371185964799000602) (lf 3825655849) (lf 3825655849)) (lf 2072795) (lf 878287698908119056)) (node (node (lf 1946361877) (lf 78068681179150) (lf 1946361877) (lf 1946361877)) (node (lf 12819325087) (lf 891802890870865956) (lf 12819325087) (lf 12819325087)) (lf 68177036410924) (lf 954855490918711336)) (node (node (lf 270367) (lf 9224480000436622770190) (lf 270367) (lf 270367)) (node (lf 129207314800843) (lf 1126008766681628710) (lf 129207314800843) (lf 129207314800843)) (lf 66528440393833) (lf 1117004868713644108)) (node (node (lf 516143) (lf 909835981346619412) (lf 516143) (lf 516143)) (lf 48933972369429) (lf 3490073) (lf 8043735281518988918842))) (node (node (node (lf 109962438312070) (lf 8707556834106585333772) (lf 109962438312070) (lf 109962438312070)) (node (lf 16711622809) (lf 882790193923768346) (lf 16711622809) (lf 16711622809)) (lf 8523604047) (lf 1135014318145765392)) (node (node (lf 87421443301523) (lf 693632410490978318) (lf 87421443301523) (lf 87421443301523)) (node (lf 1614019) (lf 7453376408669798318116) (lf 1614019) (lf 1614019)) (lf 7584194665) (lf 918829992434565166)) (node (node (lf 30239724216359) (lf 84665750994964) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 945863679390810162) (lf 112713566560397) (lf 112713566560397)) (lf 69827243499579) (lf 1117012565295038554)) (node (node (lf 11879702697) (lf 1126034055449444372) (lf 11879702697) (lf 11879702697)) (lf 65426781003847) (lf 3359031) (lf 738675009941438490))) (node (node (node (lf 112711552868493) (lf 891789696731234316) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705696443) (lf 7453376403172240179226) (lf 137451705696443) (lf 137451705696443)) (lf 15638257863) (lf 783715955829489692)) (node (node (lf 50031738724379) (lf 8560027918612425900046) (lf 50031738724379) (lf 50031738724379)) (node (lf 47284235075655) (lf 8707908128071660404772) (lf 47284235075655) (lf 47284235075655)) (lf 68727597867061) (lf 1135006073083625524)) (node (node (lf 15637749925) (lf 1044925280483049492) (lf 15637749925) (lf 15637749925)) (node (lf 6375989319) (lf 1099008059235991602) (lf 6375989319) (lf 6375989319)) (lf 14020102025498824900668) (lf 7600770210677578252312)) (node (node (lf 33538661834773) (lf 8560027923010472411158) (lf 33538661834773) (lf 33538661834773)) (lf 5973401673) (lf 3490135) (lf 107760797122598))) (node (node (node (lf 113810124955787) (lf 8560172032700990390284) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058205) (lf 9224416956638909235226) (lf 12685058205) (lf 12685058205)) (lf 1117024664621465768) (lf 1135014318951071772)) (node (node (lf 10478020867438799962124) (lf 909805195020877838) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12101460473106039095364) (lf 135247849472038) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 66528440148023) (lf 981886984287633466)) (node (node (lf 130304007577741) (lf 108856349179924) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 9003074065242245660740) (lf 1728595) (lf 1728595)) (lf 1056895) (lf 6863008537417445982238)) (node (node (lf 65424767508519) (lf 1044917583901769750) (lf 65424767508519) (lf 65424767508519)) (lf 67626072629275) (lf 3424633) (lf 639588115450806284))))) (node (node (node (node (node (lf 1204363) (lf 8707502790911056789516) (lf 1204363) (lf 1204363)) (node (lf 30239992635415) (lf 8560172038198548529174) (lf 30239992635415) (lf 30239992635415)) (lf 14698569883) (lf 3416479)) (node (node (lf 10035244966473436872716) (lf 8707754992490189996044) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228341815) (lf 90163309232164) (lf 4228341815) (lf 4228341815)) (lf 15906726091) (lf 878304192522305566)) (node (node (lf 1302559) (lf 1125977980355887118) (lf 1302559) (lf 1302559)) (node (lf 15638012103) (lf 1044942872669356070) (lf 15638012103) (lf 15638012103)) (lf 69277219209270) (lf 918844286085726280)) (node (node (lf 846773498580074636) (lf 134148203626516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6040502355) (lf 9224471026222716846154) (lf 6040502355) (lf 6040502355)) (lf 3449251) (lf 8043618172535514284062))) (node (node (node (lf 13355835527) (lf 6051207673089068548108) (lf 13355835527) (lf 13355835527)) (node (lf 8120639541) (lf 9224110711864247484442) (lf 8120639541) (lf 8120639541)) (lf 2072781) (lf 878301992559493136)) (node (node (lf 5704491029) (lf 1125977980355641358) (lf 5704491029) (lf 5704491029)) (node (lf 17114325167) (lf 1098968476816916516) (lf 17114325167) (lf 17114325167)) (lf 1080994218401956012) (lf 810742501865848876)) (node (node (lf 1351717) (lf 882787994900283412) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1098993765584617510) (lf 1679437) (lf 1679437)) (lf 113643749955257345633878072) (lf 1135020366734786638)) (node (node (lf 11812593806) (lf 1062960569982205972) (lf 11812593806) (lf 11812593806)) (lf 12544308436063486509076) (lf 3473693) (lf 76974471299084))) (node (node (node (lf 10403045515) (lf 7231862344203410636812) (lf 10403045515) (lf 10403045515)) (node (lf 34638576115739) (lf 1062934181702942746) (lf 34638576115739) (lf 34638576115739)) (lf 12987084340326780502048) (lf 900809545872900120)) (node (node (lf 118208171532435) (lf 7748326143371455447054) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 9076689887159191650340) (lf 46734412161093) (lf 46734412161093)) (lf 16175169712) (lf 1135014320159031342)) (node (node (lf 1384489) (lf 1044919782924828692) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 945864778902454322) (lf 13758931085) (lf 13758931085)) (lf 9372081034555501134010) (lf 1144052854756982908)) (node (node (lf 16174686381) (lf 7231817313704694988822) (lf 16174686381) (lf 16174686381)) (lf 103367511432038939215052822) (lf 3473729) (lf 945840589646340122))) (node (node (node (lf 918828892453732493) (lf 1098955282677284876) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124061) (lf 7748542322750639390746) (lf 4094124061) (lf 4094124061)) (lf 66527500509225) (lf 900809546141335580)) (node (node (lf 49481915809819) (lf 78068681326606) (lf 49481915809819) (lf 49481915809819)) (node (lf 127007486189767) (lf 9076861023945032040484) (lf 127007486189767) (lf 127007486189767)) (lf 65978550091828) (lf 963877534855512118)) (node (node (lf 475182) (lf 3355754516) (lf 475182) (lf 475182)) (node (lf 13893157006) (lf 7748542345840383574084) (lf 13893157006) (lf 13893157006)) (lf 16980549821) (lf 7379517368183718068248)) (node (node (lf 64324987297813) (lf 82466727837718) (lf 64324987297813) (lf 64324987297813)) (lf 5973385241) (lf 3375457) (lf 115454224252961)))) (node (node (node (node (lf 1597587) (lf 738667307118788620) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 8560181045397803286550) (lf 65424633159703) (lf 65424633159703)) (lf 138003407855819) (lf 3539325)) (node (node (lf 97316511015053) (lf 8707809035685718540300) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228309023) (lf 945846087204519972) (lf 4228309023) (lf 4228309023)) (lf 68727060930637) (lf 981874339568369694)) (node (node (lf 86441664369572614550765582) (lf 8707745986390446866446) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 1126007667169984550) (lf 50033081294923) (lf 50033081294923)) (lf 136905775308983) (lf 1117002669690388552)) (node (node (lf 1062952877763625100) (lf 909834881834975252) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8043744303020015894674) (lf 3408145) (lf 7600842279266732589100))) (node (node (node (lf 11342651537) (lf 693631310979350540) (lf 11342651537) (lf 11342651537)) (node (lf 12416639145) (lf 909811792090546202) (lf 12416639145) (lf 12416639145)) (lf 6376087639) (lf 918823943845543952)) (node (node (lf 30238650343447) (lf 675618012786769934) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 7453367401470543560740) (lf 1564861) (lf 1564861)) (lf 7583948847) (lf 981879287706239020)) (node (node (lf 3557138469) (lf 1044917583901540372) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710733) (lf 1099005860212703270) (lf 59928551710733) (lf 59928551710733)) (lf 136905708437688) (lf 1117009266760155220)) (node (node (lf 7583703087) (lf 1044950569250865172) (lf 7583703087) (lf 7583703087)) (lf 16443416773) (lf 3522847) (lf 90168610816020))) (node (node (node (lf 24740957921293) (lf 8560027917512914272268) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873651) (lf 7453367395972985421850) (lf 8254873651) (lf 8254873651)) (lf 1892515) (lf 963877532842246168)) (node (node (lf 84628054252200188107210772) (lf 9224065669270903930894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 46184589230149) (lf 9002920925262728740900) (lf 46184589230149) (lf 46184589230149)) (lf 16846332147) (lf 918833290969448500)) (node (node (lf 57727649128487) (lf 1125984577425457172) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1098989367538040882) (lf 5436465227) (lf 5436465227)) (lf 9372076526007534436538) (lf 7600743184681767469072)) (node (node (lf 31889461510195) (lf 9224065673668950442006) (lf 31889461510195) (lf 31889461510195)) (lf 135804116164759) (lf 3424585) (lf 90168610832420))) (node (node (node (lf 43433863553039) (lf 909804095509250060) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 9076707896060143026202) (lf 4094009373) (lf 4094009373)) (lf 65977744687144) (lf 954852741669879836)) (node (node (lf 8043618172539944263826) (lf 945833992576614414) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8486430125394151096454) (lf 107756703334438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135043461982863572) (lf 900827140340645946)) (node (node (lf 3020201997) (lf 115454224154644) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 9224281871739832057924) (lf 7583965263) (lf 7583965263)) (lf 8523833439) (lf 6715326497336932417564)) (node (node (lf 134153036562613) (lf 945838390623125526) (lf 134153036562613) (lf 134153036562613)) (lf 1794139) (lf 3490145) (lf 945863679390810145)))) (node (node (node (node (lf 565261) (lf 891789696731086860) (lf 565261) (lf 565261)) (node (lf 135252682399894) (lf 7231862351899992031258) (lf 135252682399894) (lf 135252682399894)) (lf 1126020317460381850) (lf 3539327)) (node (node (lf 14161207443) (lf 693632409685622798) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 1107975676205776932) (lf 8523341855) (lf 8523341855)) (lf 68177238007884) (lf 810740302842593320)) (node (node (lf 104464276209814) (lf 9076707889463073259534) (lf 104464276209814) (lf 104464276209814)) (node (lf 6040436811) (lf 1062958370958917670) (lf 6040436811) (lf 6040436811)) (lf 9372063017957162926262) (lf 963882483530252364)) (node (node (lf 4228243495) (lf 1098986069003108372) (lf 4228243495) (lf 4228243495)) (lf 1744981) (lf 3408153) (lf 8043735278220454035508))) (node (node (node (lf 92369178460294) (lf 7453178237092054122508) (lf 92369178460294) (lf 92369178460294)) (node (lf 16711622837) (lf 1098962979258679322) (lf 16711622837) (lf 16711622837)) (lf 6376054863) (lf 981874338628845584)) (node (node (lf 47281013456919) (lf 9076473702282449567758) (lf 47281013456919) (lf 47281013456919)) (node (lf 1548465) (lf 9002893903664964468772) (lf 1548465) (lf 1548465)) (lf 7516831790) (lf 1144008874291871788)) (node (node (lf 94569275629730) (lf 1125982378402168852) (lf 94569275629730) (lf 94569275629730)) (node (lf 12249124497688531337228) (lf 1126034055449444390) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 69827377979483) (lf 1135024764781297750)) (node (node (lf 7583703081) (lf 1099008059235991572) (lf 7583703081) (lf 7583703081)) (lf 65426915254355) (lf 3375413) (lf 134149076582420))) (node (node (node (lf 42334217805837) (lf 9224110704167666089996) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393243) (lf 9002893898167406329882) (lf 138001394393243) (lf 138001394393243)) (lf 1990819) (lf 1135014318682636312)) (node (node (lf 1269787) (lf 7305649321597894688782) (lf 1269787) (lf 1269787)) (node (lf 116561924366530) (lf 9002956954059747770404) (lf 116561924366530) (lf 116561924366530)) (lf 16846315731) (lf 981883685752750132)) (node (node (lf 11879653541) (lf 891802890870751252) (lf 11879653541) (lf 11879653541)) (node (lf 6375989323) (lf 1098993765584617522) (lf 6375989323) (lf 6375989323)) (lf 14020102025499227619436) (lf 6420178589958019465240)) (node (node (lf 1482805) (lf 7305649325995941199894) (lf 1482805) (lf 1482805)) (lf 135254360342678) (lf 3457357) (lf 891802894830452772))) (node (node (node (lf 113809185431687) (lf 1125976880844259340) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107373) (lf 9224317877447106904090) (lf 12685107373) (lf 12685107373)) (lf 132506789159081) (lf 1080953531236483100)) (node (node (lf 15944730714125) (lf 1107963581577871374) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 127550328553510) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 954865386523361338)) (node (node (lf 59926403915789) (lf 135247849373716) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 9224317900536851087428) (lf 7583965257) (lf 7583965257)) (lf 140204511772862) (lf 9371927859933582409756)) (node (node (lf 31339772796967) (lf 1107967979624382486) (lf 31339772796967) (lf 31339772796967)) (lf 67626072694859) (lf 3457393) (lf 1126035154961088545)))) (node (node (node (node (lf 1171591) (lf 1062926485121302540) (lf 1171591) (lf 1171591)) (node (lf 3825655833) (lf 8560027925209495666714) (lf 3825655833) (lf 3825655833)) (lf 1794205) (lf 878288798419763216)) (node (node (lf 29139004497941) (lf 882783596853755918) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 909817289648783396) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 981877088682983464)) (node (node (lf 270365) (lf 693636807732150292) (lf 270365) (lf 270365)) (node (lf 8043708269824413548682) (lf 945866977925742630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528440295513) (lf 1135019267223158860)) (node (node (lf 385039) (lf 945864778902454292) (lf 385039) (lf 385039)) (lf 64327135158341) (lf 3522841) (lf 9298140900131284402234))) (node (node (node (lf 109962438312080) (lf 9002704739286475030540) (lf 109962438312080) (lf 109962438312080)) (node (lf 1531963) (lf 891797393312727066) (lf 1531963) (lf 1531963)) (lf 6375989279) (lf 734172511369134104)) (node (node (lf 118207768879251) (lf 693632411296284686) (lf 118207768879251) (lf 118207768879251)) (node (lf 1630403) (lf 7748524313849688014884) (lf 1630403) (lf 1630403)) (lf 7584194641) (lf 927848737299611694)) (node (node (lf 29689901285415) (lf 882790193923571732) (lf 29689901285415) (lf 29689901285415)) (node (lf 15906480331) (lf 1062957271447273522) (lf 15906480331) (lf 15906480331)) (lf 68177976049722) (lf 1135026963804553306)) (node (node (lf 11879702673) (lf 1126035154961088532) (lf 11879702673) (lf 11879702673)) (lf 47834326425623) (lf 3359035) (lf 84671052791834))) (node (node (node (lf 774704907479523466) (lf 909804095509151756) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451571470490) (lf 8560181047596826542106) (lf 137451571470490) (lf 137451571470490)) (lf 16577781959) (lf 810737553593761820)) (node (node (lf 50031738740763) (lf 8707601871202370748430) (lf 50031738740763) (lf 50031738740763)) (node (lf 5235081287) (lf 9003056033251550101540) (lf 5235081287) (lf 5235081287)) (lf 66528305913909) (lf 1144013272338382900)) (node (node (lf 1044936280432255140) (lf 1062939679260966932) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5302181903) (lf 1126029657402867762) (lf 5302181903) (lf 5302181903)) (lf 139105067245805) (lf 9297870665461944008728)) (node (node (lf 64325524299827) (lf 8707601875600417259542) (lf 64325524299827) (lf 64325524299827)) (lf 8120901719) (lf 3539287) (lf 108856349081633))) (node (node (node (lf 6420178585566483398790) (lf 8707745985290935238668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980091061) (lf 9003074042152501477402) (lf 16980091061) (lf 16980091061)) (lf 1080992019110232232) (lf 1144003926019784732)) (node (node (lf 10478020867438799912972) (lf 945833992576712718) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12101532535098593321030) (lf 137447141163046) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 69826975031351) (lf 1116994973108994106)) (node (node (lf 103915460010125) (lf 111055640870932) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033618231379) (lf 9224471022924181962820) (lf 50033618231379) (lf 50033618231379)) (lf 1056893) (lf 7379517371482252951582)) (node (node (lf 65424767508503) (lf 1125982378402398230) (lf 65424767508503) (lf 65424767508503)) (lf 12765696389844703002698) (lf 3449251) (lf 639588116256112652))))))
set_option maxRecDepth 524288 in
private def p24092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd341794c8f87f22f1c1774c8d87460e0a645c4cf0ac21532644c01b12b9321e1268c82898313040b6849a984328b43f083f9049a0c5418b80e702ce0a4c6104c85988603d40c8823f02cd320e0e9816503ae05a409d4c8180362c0263fc51d09c6123c2344c7d80520afc0928c149737011c5cd4c318626309e17a832705a5305e09280f0815702ac0e8478d857e1e32607c32f06252ffe00c896a97a70fe41c3478d805230523bbc35505c51d9600c89728c27141c1c3856b07de153a07cc11f01f1184614686108c0f15fc60b45ff823e1e322dcc26b0b7117e608f877680db01b43b245f3823e2f4a1f3c3e7186117c62bf8c268bdb16045ff41af8b0606ba2b9c11f181d149e2c0852681fb047c07e40fb823e03ea07fc11f01fd14962be8572810f048c04344c38b021492045c123011504862c184c281a7048406940cf8242033a066c1210199034609080d08ab315fc2ac455d8afe15722abc57f0aad156e2bf855a8bbb17c42ee45ad8be216b22ebc5f90bad16d62fc85b48b9f17fc2e745e38c0e178a2eac6070ba9178630985e0888f17cc22345eb8bda111a2f4c5eb088d179e2f484468b93179c22342ad8b920ab22e3c5c705590ffe2bf84330a6e0ffa63dc2bd1729043608e810c821f04740874c1984da3062044c12301110b4e15e82d286430b0419042d7857a0b5a1c8c2c307210e3e161838e871b0b0c1c642d1857a0b42178c2bf05e10bb615f82ec85df0afc177439385860e4a1cac2c307290c961608324863f0b0418f432385820c8a09bc125026d2e4e04b8b92826b049409a413b824a04ea603c2bd180d16c62ff85b08bfb15442a645cb855a111c2fe85ca98f32a7c00c897e98ef2a8463ac019130131ce1fc83168b87170c1564c71841231922e6c2ad0b9a172a637c20918db05340a14c6b804e0bca634c041011a018a088c9d7143203d604a811101e9319e046808098cb050c09681d09883075462083869887011c6214c63833623c20d4cb15097a2c5a0d3c1a7056606a2630c35f05c5317e1df82e298bb135c22c4c5b8042305262cc1d703a5315e1288bac98ab078c0984c5387860b8a30ac147028117961f7838687ff0ffc2b985e50be21852628c5530a7d313e2b68540989b0ff418b4c4b87f60e1a064c025012a04440644b9b812a2e6a624c19b0289311e10381d4988b15b425c4c43804a04440424c4189fe150261fc3ef062d30f603080e900fd30ee12981669873067c3ab4c3787de30d61ad831698670ff418a4c31823e028411480d2985f07140494c2d84120512615c1c5031930a601080c8984f09cc2ad4c25858e0dc419b4c23804a01fa610c11d06d601c42c8c4470b22043a60fc11f04ce037407d4c1d8246014407f4c1b823e09bc02780fe983315fc270855c8123007c048815700752e5e04c8c12811306e41bd80889723011c5cb47a1899a116c22c478d981e1dd42ae478b857e0c14169477784e6157407d87758c1a16a62f885a88ee30c1401e40df8f161ddc3ba80df0ee11e2e3c6878b01b61e822d7c2bf012e13445c8458d8b1a16ba5e7cbcf09851e3606e80d90f19168e12981648b2f0afc18282d48b0b047c07d85a30b0a165c0694c1784e615645fe85248b67089c08f83ed013e033a2cdc59b0bf216ca606c1211819305604a8c13808600422ccc5ff0b3116f630985bc8bdf17bc07e4c118c0216762f8859c835f06bc2614c0f84e603fa5ffc4dd17fd16462d585e68b1316242c845ab8c2616aa606c0d3180603fa605c25103a930261d9838280b301640084139824a04e2603c30905a5164e2c68592980b08fc0b245b9823e16e2601c5a30c0e165a2fbc5890bed17462fc85d0805700ac0084c01809600425ffc26d0ab92ff62fd86058c0e18125fdc5890b6605522cfc58d0b3d2fe65e885fa81eb011c07a479d849e1e725fbc20702892fd601482f297e7026402380108eaf05a40b145d988ea14ca179c2bf05e50e9e22385d9074d18462be853d088e15cc5f385e680df1844309860280db01bc036875681e3133c22c40ef81e2001c0774bef857a2fba5f8c20b041e21625f7c41908360b5a3b2c75d00d61d922e2c5c505592fb625e84b68a2f0af416a45138a26112c28b4beb840e25da5f4c24f03a917f62c685f28b0f161c2fe45ef888e168c30385e881f32f6407c45d98bd2181c2ec458b8b1617bc2234be78c261842568cadb07f22b425f2c48509512f8e23c853297c312142534133838609ec09981868b7303fc0f485a50bfe16e25efc4d308b12f76242845897b70d5416f4bd98b520ab42c585c897af0a6412d4bd5857a11625e9c27317a516fe30985be85d70afc1754bd38afe0ab407f85c517a3181c2d14bcf855a17dc2fc85c6979b15fc2c184988bb7184c2ed4bcb8332058a5e4c19902cd2f1e1a68316978b0f3401480c897870d5418b4bc185ea0b7a5dfc3bd05c52ef61cf838497770b0419e82d6977303dc0724bb787660e1a5dac24d17612ece0d08144976308240ea4baf83c6074a5d6c1e503a52eae046801f0082020a5d4c32706292e8e0208ba2974f0d4c18b4ba586560c525d1c02700212e8612681d4973f01040468082973b0d4c25b4b9b804a0042229c45508a62e660208b97803e00425cac04100212e4e229845117230f341ca4b8f86a60b8a5c6c19b02cd) (q (ReplayFast.packedGroup 6 0x170e22e85c299e30b74088819b02c605d44268cf111b601040b48305011a018c193831319ea0d34569845d05dd33c65d98cd584122a8216ec11102e2058c0cd819f05ba000466a80230a962ffa66accd511de2c4c012835318a627ba66ac02711dd0b7616e817102c612bc195819b05a10b76696817102c612bc1978327033e066c0c8816519e20b740068099012e3354679835318a533ce679824d15e134be26b8c6387520e4a16ec4f702e2058c0b2823f02e212bc1938c0708c20b722a5c353062e0fbc229c5e907662e3a16ec4d702e212bc1978327033e066c0c882dd097a12642a8845306a60c5c25983ef0a95114e475885d173e114c1a68c3f0a990b7658a886318c60d4c22982dd05a533ee67d8a328fb32c4c1a98c5313de02543ec4d2d82e2058c257832b03360444582817102c6067c0cd8165022233c4695c23f11de2c4c1a98c53062e2bd44f783ef049a03d45184cf182e2058c67884ae9a4b0f346924d2993ae349e50c8cf91539349620285e89a47135c20283929a43151c151857a9a3f08cc2974d1d812e24ba68dcab11a33006c4ad4d1786aa30c268ac01d1a2700644c84d11803226ba687c4d7001a085e16b841b0725085610b82b1042930c661882de9743026404b8a1713aa2e8454d4d0d93822ed44e94ba1841e2e82684c099012e34245094d0b84160752684c9d1150e33e61058ba085bb0bd416e8317076633e2683c3a905ad33e61f78cf89a0b0ea46534d03841e08244574d018032226a67fc09f01a533e626b82c319f133f600c896e99f7093457b4cf98bd233960068458990b0eb416b47d99462093457a45e989ae0e522e1c30705dd16fe17a82ee8b5b075c0e8428f86a60c4a12ac4bd08d908360f081d283ff082c66b41fd8612145a088cc85051e07fc2f48535033633d40888bd3062a0c4c0b1816707de05b40b9823f11ba160c2568507041208340fe82550b7e16b42e1801b0f5904461e083b30336044401183150626059c1f783f9069a0d6c11f82f308ba1f62642c1ff051e17a425f832b0fa21f4c1d983bd076e0f041dd8aad0ba22754559802908ba1f3e18382f08f9b083c05d45e98bfa07fe147853519ca1f343e78a89065633841ab834f190a27441e0838307320e7c2f4858b0b0e183467c84bd095a141c28081ff0a4d33e624d849702e61562672c28f02e2058c257832b05a300644b4428f85a217f41478ce5097e04460cd831306a6339c0884ce5851e066c1de83c119ca0446189831502ce0d6c1f783f9047e044446b4cf5897a12d418a8167092e15ac1f7823f0aa21522672c3bd0fae1f541dd83b7058a0c9c2e88c0715810a3e147819b17a6059c11f84bf06260c541a6835b07de237425e84ad0a0e083c67587d91997117418182ee91bb125c25a85510a9715ac2a4c54b08a215223ecca1f13ba03d446e44bf8336058c2498ce3096d0a3e29a828e85d713fc25a428f87820ecc0cd816302ce05b40b984bf08ba0c0c66582eb19d60d3414744bf87760edc67a8583097a12fc3ec8ce499eb12d427f814499db0d8c62145fd82e217060cd816285a30b442fe85c100462e3c54545fd82e2008c0b185fd033e2e3c00f88ea8bfb0ef41e0819f13d6009447542fd833e058a168c5fd05a22a2c1de8353186233ba168c5fd19da0b6416282fd1522117416842fd99ee1f3c3e684bd0ae233d465f85d102da05cc189834f05f933de1f88357062d33d628f846907c60e0a676c2d90f9e1f3416283b3076e0f041dd89d119962a442e88c849997117466545d1897a32fc2b8816d02e61742642c313062a0d341ad83ef07f223446428a128ae306742b884b4997f12f40b281630932126c144819504d2174619482fd8b9617ac29085d105fa11a22fec5fd08aa32fc6764c2182c60ef41db83c10776067c47589eb057a3082676c17102c606440cf8ced17a612bc193832f171e33ce4758a2d10ba011c0468c3d18f533b61de8bfe997f17f42248ced197d33be1a982dc8bfb17f465f42d186060bbc1a682d0997f05c40b18cbf095f0c4c257849a8bfb05c415e83bd076e0f041dd8cef0896113c0b185fd19e227ac0cf88eb18432e6c6108af099e30c9c3c545fd82e217f2677c3bd17fe33b61d9830505e133ae013802911553396672814499d3006c4a84ce7841e05122e0c3bd07822a2c01489d08b5b1f4c3e885c2851f0c5c1fc8073028a0c5c1478209041e0fc412a810d0b5a1702672c20d03fa172a665c30305e132966528cca99c70c3c1c34ce186560c4a66fc51708420b4a66ec23f01e90b46189832719660b4266dcbff151533661fc8a2a99af078c0e84cd593ce09344e14cd385ea33461cb8516999f285c666c01b1271332e65985168bfb17f4664c3ef0629331e00c89468bfb059424e823f0bf933161fc8cc3862a0e14660c327072e0b5a65fc32719660b5a65dc169197632f60a3813699770c9c24982d305ea11b263fc32705ae0b4c1cb82f518fd32e628e84e6996f0d541894cb5994a0b4a659c397070532c61fc83149957095c6554caf869a0c4a656c1e503a132ae12c82ba995317ec3028558994f0d1c16b4ca585ea0b82651c3971943075c2794c9f877a0f044eb4c9d9536326e00d895299330e7c1d18954992f2adc1d08960992b2ab400d8956941f0ef41e08a0e99272f4c648c3170766) (ReplayFast.packedGroup 6 0x65412a846b0ae205b40b982fb0a42172a0a9ccf7177e054a0cecd5902220c3409b813902d2075c0b181d1032212bc19588e919da33ca09ac0e1026a051c6a682bf05b233dc6ac811102a606540b481750276075c0e881d3041605840ce809519e60bfe00d8922833b035c092801105fe010c67a8804832b33dc0b18bcd095e0cac18787db160e0e1c1db85d082a7338418987db0fba2c1c25e825508d60fa42e841358222054c0cd8d3502c6075c0b4813482a70afc6ac80e1022204dc09c816903ae058c0e884af06560bfc04a8cf281c3044407081531a7204940b28163033612bc19382d705a60e5c18187d918420e0a0a9c0e11ab2044415e81250022054c0ca816902ea04dc0a3819d05aa218402088ee833b331416a882f008222f20cac125057a00440a98d5902ca058c0cd84af064e0b4c17a83031a5630846628cef1459054e6ac8043008e054c0b48175026e051c16a87fc82a7058c0cd84af065e1ff2070c1110f461eac0a9816902da05cc09b8147032a06743d484bd197611ac67a857106261604290851f02c20d5c1a785cb023a047c07087c68f53051c59182d5833605020cec2bd198a33dc3d4831306a60d3c52284bd04aa11ac2b882f50b02148428f82d50b960e5c5d087c0832b05a409b814702e605b404a81950fd22d4c3f384bd197611ac2b883130a42147c1ab834f0b9506560b48137028e05cc0b682bd19ee065425e8255197611ac2b882f506261604290851f05aa0d4c1a783970b962e843f24195857a27f41e08383072e0b5417a8cef060a2d220a9c7ab0f460444093853502ca058c0cd819d032a12bc19382d305ea1ee43d48b53097a095463f84690932148413485590c1216c40a947a9864e0b4c17a82d7072e33141c18385061e1ea452247b9864e0b4c17a82d7072e2f3404a87b916a61f9c25e8c7f08d212642908269197d1ee61c1838507820c3c3d489fc8f571e8c6ac8111057a049400887ab02ea1ee446388bf198a23fa3dcc043008e1ffa3d5c111024a0af400887a302c612bc19787ab0f72231e0208831198a21c23dcc163095e356447f832705a60bd416b83971ab233141c1838511920c3c3d447ab82c6066c02187aa8f4704443d187b902d2356c09d81d703a60744104820b19f6049415e8011012a27c23dcc111024a0af43d180110a6a231c04a87b8918f058c257832705a60bd416b8397032a066c0b2824504822f3464388c714e61f1c25e8c7f08d212642908cbf8ab2283e30285c4918f0e0c1c2830f0f5233ea41dc3c107051ee60b184af064e0b5c1cb819b02ca0b143c587d9179a33dc1c183bd076e0f0450787b9197d1ea625e846909f212ca3d1c7a902c6066c3d147a98f5204446438d5902ea356c402c805008e20ea3d1c7a90222321c1628bcd02c612bc193832f05ae0e5c3d5883910761e8c67b8383077a0edc65f47ab82c612bc1978d59008e1ff23d4c111190e356429a80430082231c3d487ab119233dc25e8d5b02ca126c24c8241064e0ca463f82d70ab20e5c3068383076e162a6adc169197604ec67a81d702c2074a6acc35b1aaf067c6aacd0d02c5354e0ae82dd1a4e04da6a8c1991a61353e0ba81649a9b08240a14d4b82d204ec0eb8327092a352616b839709d1350626b8d409a8f104c04c85e8997b05a465e4d45826a350e15b82b903dd3506161812508b12e5e1618b9697e70b0c5f94d3f84f606ec15d4d3d828a082459e4d3b803625ba69cc1691a6f057409b4d3584120742698c6151a6134ce30a81111a631d5c09b4d2f865e0cac4364d2d873e25d2694c32f0656216a693c1c7098d34961048d0f8286051c6874b9f973e2182691c15d027132961de8ca49a1f16b409c4d099456006c49d4cf395de082c4f44cf191d2335600d889a992705a409b4c6387f22e923e6c3c10f99024622e830705ba02442634ba186260e0c1a68b9d87660bb23ebc3f919251f562a58b008ba7056c0f5c1eb0271152e00d896a85ff0494197832b10b62e5447442dd82ba0c1c23f411185fe000416e81110ba6152c3eb81631a1a0d6c3ea88d7004a2a2c67389d68fab1f546738cea8faf066c0cf8a8b0fab009c46845d3951e066c66a814485ff2e8467882dd19e6318c0b1816702da05cc11f8b9d19ea0c4c18a8353069e0fbc3ea87d7155a23742568d0909ae17a41c983b3072e141c28082cf050e08841f485cd0ba60bfa5cec32b09262e745564d0d8626124c25b4d098132025c6944cf3974233c416e8c6302c633cc189831506a60fbc5458d2f0132025c6938d0c99e7124c25b8353151605141048a9c98c72e8467882dd03362a2c684854a89630d3425882f30766141a5d0ccf105ba2e841898315069a0fbc631816719ea08fc46e84ad19e6348c2f483b3079a141c107820913a533ce2e18a9098c70c4c1ad834d0322066c25788d102ea2e7c4214ba198c633c416e832b15122e840cd8d2519ce2752631c2dd18c633cc1898cf5069a332c548814504122a8a679cc6319e20b746798d0f1a47026404b8ce71a19343e67883a91a4533ce6318163092612dc1ad8cf105ba23446848cf298c733c426b82dd0336067c4688d0919e60c541f78c6299e70cbc4218c7b0752343a678c2dd022233c455f835319c230c45584cf185ba0444547819b05ba04446788ab10656338467a834d15a6))) (q (ReplayFast.packedGroup 6 0x37a652d824d168924ce0a689329bcf023401b4de5815a026a6f1c925012a24f26f0c24d02c9377e4908095127124ce1038142817724cc04a894a816f02dc05d821f01a537666ec8a149bbb287c04a89dc9263252404a89309bb724bc04a89469bb302544e94dd783c207426eac01d131d373604680011b99374e1d28b889ba30abc1598dcf831236fa6e6c8dd1b1f363c01d4dcb81aa00da6e4c001000e02345d580811b8f0a9408b4dc5803624826e1c3bf05c1370600e8dc09b1b363446a4d9f9b3e23546e0c019113d36fe02f842900c536f60008307007936ee13d81889b7308dc2994db7883e019214cc299057536d610581d09b6709345d74db186560a3a481c419072906166d888a303c2240a0bec18502fa0aea6d8c1e303ce22726d7c24d03a51f960f087e49b5b066c2e84d9d84a62e3248dc41908420c8a450c8a11b3a246a450c39f114136ae0f18d349b53025c44a45e5869a17941924da79ac232ea3e7c0230f9d36960f187e49b4709440e94da188360c92450c3a51141367e00e8d8c9b3b0e7c1d088a28373048c0dc4d878246361a308c4330c21084610e82109b3701146b945ff84e617fa6b2c1251ac9310e1388c428bf315fc2fc447b88b611ea6bcc45b1af135ae2438d6a852710dc149422b87da08aa3f0c0970fc134e60228d38818308c40604cbb891232ea6ccc17502c51dc601187708bb308ec2ec418f88ba063a6cbc2a90aed3656154811a9b2708f406a4d9187de0ecc1ca4d8f847203526c6c01b1131362e19d878a8b7b06ec0d14595830604da1f0c2b9056e07b2108c29507c202cc27f813d01a208442de85949b130f5c05680d08b270de42c98446979f11d4264437b89a62f720dcc1b906f62f3a6c3c1b504522fee5fd85c69b0b01141914d8382d217026c0c4d507960e526bfc56d0a0d35f6243804506860c8a6bdc24f02c911ee294847a9af314a423e4d7787ee0c526bac35b0625164e2cf85931ae932a665485269aeb034c07b808a9ae70cf46984cef877a323264cc51705ea33ba64bc41b19152e4664c8c96889b113c2268b909ae30bdc1704d6f833e12da6b6c015003a0cda6b5c33b064535a613d81ec9acf1214267855f0a9935960c586aa9ac713bc11b84f49ac3135c5e64bd588b62f525e0cbc105a5357e1e083869abb0efc6464d5b8aa612726a9c2730ab11ea60c1813a831f0c1c3d4418b83160adc0c7443d857e0b041b14293887e10f434682a90e75043e0358293021d08ae11584c29a9b0fec1c24181830205ec15d432180920d841904d3d877e0e0a69cc3430306018a699c2a9023107060e084a49a630b5c20c83229a57279c04a8a2889d3154c2744d0d87ee0e120acc159026d33ee0ac813899ef04dc13d813899e734bc4374ced87ee0c5a2f4c40f0bd1338e1d0895299b3070c13b82ba87a3117c1e84cbf894a109c2534cbd868e1e2a65dc40f0645143e2878d1e98ff025c1e784d507212f8e11d8be29887015c24a8c2181fa1dd42ad40c18182035260bc22709ba130a1abc33b06ad0f4601483d105e5300e60180ce97a70d241694bcd88360986210839284bf093c129893c83e7097c157826083e307cc15a81f0976f017401d4b9f869a0c825a9c24f03a52d2625e8a4588da32f424d49fd867a301a47fc36106491dbe1d183848eab1dbc058875491bb023401c48c7811a0182044c0fd011216242d347e9864e31a2188c7e90621201618b87e9869a2edc17947e784d2172a3f2c20703a11f8e12781668fc30f341ca47df833e059a3c2c04b08220c8a3acc7850efa02cc3ac47d9808a00423e3c045067a0c823e0c3bd0705141610585048f7309cc2f7c0510bdd1eae193828e8f53008c17747a3803e2fca2e8c14d0281170e17b82de8ae3023402f451f804e2fca280c6050bcd13ee1fb8386897f093c5d844b186a60b7a256c485182d0d5e243832085bb01240084287897a126a110c4d7082602641c9416d864e301a09ac56b0965038617a847e8123044409a8d5902da03846708353012205ce0cd8d30812312344778091162503860b680e1160a066c69e416d822204d40b6832b19c2006c18a835307de05cc0b3823f11ba12ec0ce81111a6225aa0cec45d05b905ce0b68ce106a6006c09a819b12d60d342e1416d822203840ce81631a1a0d4c0b68d31160105b60ce81631a1a0d3409a80e108ba0bcc1d981631a1a0d3c0b3823f02e605b467b8ce3062a0fbc46e8583095a141c280828704420e0c1f285cb0fb608243f1419d9ab204d407081110322066c474819d069a0d4c580845d09620bcc1d98bd31456310c679419d833a2efc580419d891a065622e8d52826b038409a8d59033a0cac670834d032a33d4175c01b135d06766ac8b71160a242c0cd8cf502c60c9c197816918d221ea0cac32b0322066c25788ef02ea2e7a09fc01b102504d60708111026a06540ce819b02c605a40888137028e04fc175831519ea0fe452242eb8336058c24982eb097d06760ce83531a1233dc1fc8bd3062a0edc19587db0fba17445834195832a06a60cd8c2c832b06741a9819502d204dc09d8c87028e075c51981d103a612f4235816109f612d20cecce119b20c5a09ac13501c2054c0cd8d3282a72bbc00d8966826b038408881351a4a33dc246819d028e054c1a9834f162a2c043ef87e10352) (q (ReplayFast.packedGroup 6 0x66c25e8bed0bba0d341908325064e0fbc522838705ea2e720cac2eb016e117c225837d0002065410d83c110760e1c1cb839f069e25fc04883f713150d3e687820b0a0a25d40e882fb8a36328210dc17312ed065617580b708be11746f18e131c92376c0cd8ce10b820cac18a84bd19ea059c1a7816907ee12d4522813b05f6075c69a87f70c2102de10d8ce905d6086c0ca80b68b77122419242ef990e259a0cac01b05de12340ca897085df001c00084bd05de0d341b08d6f11350bbe17782f305ea0ecc52285bb070d150600d8de2816f0bac10d80b707320cac2a0800118c6384c1d08e7c8a83006c1cc80ad1a3a0cac0008971097a33841a685bf14890e6600d896c816f02dc00d89591bbe0cac73382ea8623279404a8a26816f006c4ac832b016e35d444c40b785d60cac00083110a820fc41bf83990002001c3d687af19c20d341a784470b3e005c05b8c67101d155626685548b1b163430b45dd828205140a38209026e05a45e588b7012a23322ddc3ef064e0c7a2b7c48917bd155629484f28a83000473e42cf800e3a2a10dc173003624ac6ef801b1256254c175892f05b20b3c4b283fb18a209446a68da31816312c62085410a7e0e6410d856f0aaa07a41e385dd0b750b3e0078001001a001c2448459099e25841cf8383059e0e12733c0011cf5394e2948510925f006c1758001125625641958e53062124ae00d8e7512a50bae495892f1cce11741754e679cce006c497892b1d7a26bc72c80ad1a393af6733892f151d399e00d892f1cce24b44c08d0f1d75399e00d892f1d7a37946438e669d7b39e45504d1d82ba0c1c68e8dbc9d77393450e4eab8682102c18f4d1d9b261202497c92b003624bc22e89711a3a260c687895c925f006c04b892b091a24bc00d80991d563aec49c4eab891a3afc75e801b032a00340078c5d12a6259475589509d7b006c4958ebd13053afe00d80971256123475f892f9ca206544974ebf803624ac2468ebf12a606544c14ebf8036123475f819512b20cac657818e9d7f006c4958ebd92ba343c4b84eb783ca13a2757c20719593aae1038c0a9cdf145473785109257006c4958eab02e625ba756c01710c13aae4958e71803639445508e4d143a3aac547492b803624ac75680991d7a025c7388eaf190e2492757c45f190e3aba758c017102139c604b800d001e31747588001097a39c475b8e59124a3a9449a4eb7800212f47388097001a003c62e8eb11d6e051c12a82f505de0d34259856d12ee39e44c44eb78272075c6d18eaf92ce3a844c4492b80363abc04b8099000224ac1958eb71d7b24b475dc93d1d73343c72a4eb786260c541a683ef07fa3ac426b84bd148a125c17a855105de112422f854d1d6b1514759c29f0af53ac64c589791a1e24da495c92b12fe343c4b64eaf80363ab67288951013224e44a98eab849a311a687c2071a1d3aa627a84ef046e14c2753c4891b293a961288bb09d4727341038a389d3b154474e4ea18336339a74fc20b17d131762448c5c9d3b075c27a4e7189aa0f2c7384ad995b202645124e9b8032286274cc01d1ca13a5e00b884c9d2b0bc45f185149d2709343ef4e91803625ca747c17102c53a360b487e89d17023408080609d1310141d5838c9d0f0f2c1794e85882a35f2741c415064539c61788e7105e53a060038da0859f0ecc1f782f106460bd419382ce9cff005c3fc4e7786fa02426cac4091ced03be6ca80ee9cfb0e0c1d98caf05e539ee1fc83108f8b39d44b647c38802178c3e187c50bcd39e61268b8c9cef0d041914e75840e3122739c51d078214126d0c32106c23682738c2f5069a11a4259851b0ad61442737c2a30af139b61058d7e9cd7006c7164e698036285a48fc019123d379606b8de4846708cc29949278032249a733c981012e2492732ce650132025c4e04e65943a02544ed4e63943e02645694e619562025c4ea4e5f814e039272ec9d5012a285a72dc9d9012a286a72cc923012e25ba68ecd1d135d384e70989229caf035c04d4e5592de026449d4c67820e319a729c3f91bbd3946490809712b5393e17b8dc29c9b02644ad4e4b936202644a44ad595aa0264510492d9c9624b404b891e9c97035c04c892c9c93250c04a892a9c8f007400b884a9c8b006c00b880c9c87006c00b88189c83007470c4e3f802e20b271ec01b12b138ee00b813e9c73004c4c84e378026256a719c0cb1c6524b64968095128938d640d8097101538ce17a803c9c63004c4bd4e2f802a00644094e27802a389a716ce1f108d38ae00c881c9c532a6c00a886c9c3f005470f4e2780322052712c01d1b89388e0f38b5c9c4300744224e0d9c1a156a70fc01312a9387670e80170026249a70ec82b0036202a70dce1b002e004c4ca4e1b90fe006c40f4885910a005c009899a910b221400d882498a30fec1288c509c33005c00d880e9c2f0e841cf89b69c2b0e841cf88209c27025449d4e11901602544064e0f83c22082706c6030bc317842004e0b849e2eb2704ca171c0f006449f4e0583ca36ba701c01d154138060cc8bf69bff37b454d4dfd846e07ba6fdc01d193537e600e8ce89bef32ec51d4df5803625826f9c01b1301344e6898ab09a33007468c4df1882a0c926f7c01d1bd9344604c8d109bdb00644bd4b9f864e2e7c16f4135869a04d26f5c1711bc1) (ReplayFast.packedGroup 6 0x48c2c94de38582009c16e4ddb803625c25d1c2bf174536c673c8a8c9b43006c408456f858215ba635c55f0a89318e092801081e312240784be580461f5a5cfc12517b925f673c8a8a8b7f01246d045419cf223e2279c36118d5086e00b87fa832b006c0ca85bf0a8213cc4be8e4918c6086a0cac1950b7e1504279897d003639246ed893186a6170a0cac00f001a0654498841681c3129c070493192fa13cc2a085bf032a121400d8e491b6224c22dfc4f312fa16fc00d8616973b157c5f24541973a25f42798540973b006c279897d1c2625f4279801d1bbe16fc30b8195002e38444958931173a349410d4b9d8912003c0068007082e376c17b8b9e89e7006c279896702e6006c5ce84f3803613ca6dec55f094936ee1a682e289e700744be8c5909e600740b98c5881c30b7c070814098b309345c68950973f2e7c5a4497d803616fc62c897c97bf122474145b9891237c22d6c5ad09e911960cd814108ca12da20bc45b17bd065620b8dbb0b72006c0ca45b9859616fc2dc8dbb882e16fc00d8dbb1bc625f6165897c9b77105c00e801b18b2377c68ec24f1905316600d801d0b7e0b2c4ab8d0f12d5185662c86150271268e50c809513ad185e4a080951251105e20b86170036262a30bc417003a006c30b45b98036268a20bc5b9082d31061df8c4a8b7334742dc8c411afe36de1d08d4c9aff321c4a84c418f5e0fec1288c40994318142ae4c41988232844bb4d75890e1e8268ec3fb177a00746438df499d3006c4be4ca1899a32841c24ce1899a14a42774ca1872e14fe0e98e9d0a7d0b2e1df83830596370a648c15d0b29319e1df8b8e98c70d4c5df45bf86fa16fa5cec01d12a526e600d8988925f121c497479d899a14a430845bf8176105e00d801d0b7e254a05dc01b017503860a380e08177007405d8417015a395c3ce441781763a6420b80bb8036007405d443383da08dc27741e9855215ea05dc43303d202ec4dc8ea112c526e66ef88a1976a258a412c91b09e9129e25d84b68867006c0f4801d12a10bae24280f0832b065449b42cf82d2129a0f4c01b05d610cc22e82cf061a02ec68780ad024e395c4b881e912ed17862a2854d053e096a2dbc55f1d6a359a290c55f09e9141e08481a10ef112b61048bb288670bac687801b095a0baa0f4c3c1041639cc68581d117d214141208521070e141c0f484330bc216da175c01b104a22841678c87041202dc49884871d022ecc17548a180360b3c05d88251142121c740821b114a24b61268bc8914302dc00d89b8904b006c279cc871c250b3e05d82cf104a112c22e8d0f003625dc4b883c1041620ec73981d10a0a0e5c0eb851b09e625d2412c8251a1e0b3a412c01b095a0b3a3e2c32d10c912b605d80b712ee25cc25680bf12e112b6105800f1ce62fa44ba84ad12f10b3e00d82ce817f34743e7815d017e36f2167c0bb059e1f14166c3f919620b341c247c58436349470942cf990e392205dc01b017602b472b82ce8f5b060c1a58c68859f0b3c05d801d0f3b3ae475d42cf817602b4167809a80c7001c0c185950066018a167c0bb003a1eb43ce8a4508be02ec00e800d001e1e7422c84d3059e2284412892d069a33b43e2492d8002302417948a188be02ec006800f0f3a1164266839f114238044ba42cf88be00743d68017001a003c22c84cd09a62094496838507ee0b3c40c4a45800e24be19f840b064524b61678e148f3b02ec00e845f0f5a0dec41284871cea1e744b642cf86960b3a3cec00107ee1e72412c9651a1e25e23d6c0b712be343c4b94795828e1652308c45f1cdd02ee00e801b0176394420bcc87125902ee308800d08be003c22c84d3099a005c00e801b0f2a02ec2dc800d08be003c22c84d3016e259441289bb0f52075c6d740bb802e007400d800d08be003c308845909a6133405b82c51bbe24c43d680951c220ec44a7892b082e02ea3d6c0b71262377c3d68e111257001c0c18d7d068636da3cace1312ea0e7c6a689788c23006c3ca892b0c22006c00e86170b7309441fd801b003a005c0ea8bbd03ee03942dc81d28c2f321c4b246119256006c3ca80d7016e24bc1e8834d0c2e1842497c01b1cae1e52495c01d00361e5405b8485190e257a3cac45f016e24c41bd84871c921e5404a83d1129e1fde1a68cec8f2b117c70980b712620dec3ca43c78bb60f1a3d7c1e11b451e7664884fa817702544a180bb07ee0e7c0f9879c86f7003c006837a8f5b1eb400d8e4901760fdc5de47ad803624da3cac01b0336059c12789368c2f0d84243831d166a23cc0f981a7049a067c1fd87948c270fe45904611803625e44b683fb062d17760e28dba816f007405b454f84163a8a23dc253189d0d3e1288d0a85d7225404a8896832b02544a741358a5211ec24081cb098d02de00d834f12a60d3c0ca80b708ba117c225844905d6258c003895d097a318c4ac8951176234d411f825103ae25942ee838507de0c9409a854e8bbb0e5c1cf896109e613d428d855108d20b1c24b434f80360d3c2dfc17312cd0d3e6438195803602dc22f844b08920bac0ca8ddf12a625444b183c104162ec411f86131afe259210dc94d012a24d20cac2eb016e117c22e844b089206542df834f04363a844b3421b816e117c10d434f9a1e25dc1e0883b072e0e7c1a745bf8002001c6f18e131bb6)))) (q (q (ReplayFast.packedGroup 6 0x8b413f84a9001209f4032809d085a0b5c029867b0e3e1c0402b807907c2102c204816104a63baa1f0c12502e2211c195884a82c304942f1882c80f33624654840d1505014e2198455045a09fc254800904fa01943a1866b0de201e40b080531b11058603c84330e8609f4004822d00ca05d437881251dde3baa03cc4330e861bc413e866b03ae027413f8009045a019422a84a9085a1c8c206807909220f8438d4079950603643448d331952124c317807902c21af2654c24d10e51d0e22a822d04fe12a4004827d00ca027421682d7092a3bc42048ca90e853bc624a81d7013a09fc13e8009045a019422a84a9085a10cc16b88931de23624654840b04a62a0a391c45708aa151c391849511263bdc33f870500ae362277bc4950a723bc6331805703a621ca449cef11126015c33147238de21c8c29c8ef102ea3baa778c1251b1205bc574443384ea09fc04e812508ae10cc724427d88ae09fc04e8e4909de08dc092827c9ddf05c412788449dd704940b8885680ab01543554d899126093c4394a83824a178c510483d81ba19441cf8a768ce304945408171144d194606e8a83049e292227eca6d14ea0fdc541427f824a07c420e8427013a10ac13f822d024a15942b084fd03d9178e0b78171107913f6004806508aa0c8c16b8457001a0e4c158823504ba03cc27e86af0ca21cac38c86750142015c40c881f0bbb0cac40a44fd85ae13f475145818d5a015c38a44fd824a00745684493809e0144355422d824a39241168427085615942ee422d84f6027422b8125086508ae22a81250456062a04ec455024a1084211809d009a124c0c5827b0457128c0e38186813b178c20c8ef1084a108c21084550012246c0928eef1c9212a425184d909da35a413d81c70562086411a822d030e018404e86750cf618fc33c86611de60fb42ab86090b0e166411584f709fa3624338409d89b2190c7758745013a1602775c4d9013a17fa321c00d00060024328865504e6157430685a901fa035c06e825b0c85178e2128421024a123477585dd8bba062a2b9c73d0e8a15cc2d4860d0be214d429d825d0dfd160608f8457001a002422a858107da3bdc38f873f1df214d42a6825b01ae03b42f18ef50e4d3be612e870104ce303277bc27318193bd603d83648bc710c41b585e29de714d429d825d0cc53bbe21284211dde1776004812500c217740324eef9dde1d0a778c00d024a3a0c0f84eef824a0ebc0f844938842124c355842500aa196a775c49308461ad421086ab08aa12a470dc48f0d620f861f084c68927049424981f0995304940b78bf9956a0cb45664743824a21fc00e88508927124c2768eeb08aa108c21084a900121094325c0651c35124e1f084ed1dd6136422a8423084212a4004842500ca0494776826f0c961c7c3a2805709261d0c2658463195209d40f682b1043208d412d865501ae0fb407e8bf90a4d32a620c84230e7e108438f83ab084a1154004891b001a322c07987011d46037419588368c97108421184251dda09bc1f083ab09da136422a84a90012019420c891b001a049424a84910e321c7438d84cb08c6192c13a8c8b01e61bc4568853b01ba05dc420464b824a07b41588219046a192c1f68ca90a6a14ec12e86f087c304941f04eed8cf612543354eeb88ae0ebc16b842709dd12d625e84b49b7736ec3e34ee98aca13d2773c4d1075a085a02cc023057e049469b815d017e0164772c307004600ea53bca77049e290a2dfc4890b7d3b8e024841906493b7e2118ede9dc30cec16b4edf89463b762548edb838e13222cdc21d0166033c2cd81549db304dc09c82d30a2e128423f848308b613b411b852e859f0d7c0cf8d6f02c612ec16742e7812e0c141e682ed05e2112c5e682e69daf117c28842e785ce0b4a76ac3cb1a8d3b4e24485e9081e001c1924ed189ae0e321c0ccd3070131361a98c4c9d9f0cec24384a28b270fac2c94ecd890e12a2098c14d02613b2e1ad8c729d9305bc0b24ec78606145a5cfc4d3173d31160cf8c4485bb0b0416e48058002201216ec01f05b93b161af84b89d870b5c1854ec191da0d4c4754ebf88e6132275ec253049e285275dc2af03d901be21c85390a4a01bc2ac4c01858230022f1c30f0803179c2f1840097fb112425146438c86191400847f58502061a3f9c1c5030d1a1e342868700211fbe5fe85268f670fe407147b18f621fbc3d983a50fe91ec675d87b107461fca75dc39f07421ed275cc157026d09f613e81ec9d070eac7414299845a0a6275ac4191acd3aae22e84589d473a8c5b3cb6707f20fec5b74b6796ee0ff45b34ea394b629441fb8a4e95a32b445138a1d07ee286a568cad107fa0fec56546138c262cac51883fd163d184e30983fb07ee28ba309c61314753a762508d269d3334b45828b0b074625a2696ce991a5a25ba74cc3a507422c9a08bc11700fd3a2e0e680929d13134400082169d0713441c94e81899e3aa273ec4d1075a0e42130c261064539ee1d086ac9ccf07cc12e829d01d9395e13a81ec9c9304940f84e1f867a0b4a70ac045009620b2709c45d08be2b8209ac45b026938460218eaa948b121c5224df589ae3a22497c04b125d06e62c181b898bb0b0462e40bf88ba02fa2ffc57f0bfd37c600b8e1e91bb007c46e4bdf80962f7a2dcc04b0b711f3e22e87ce8b27) (q (ReplayFast.packedGroup 6 0x17c407e81e704a61b2a13fc009001a03cc00186dd0cf61c0439f826b03c2047c06e87bf17b203f207cc009001a03cc22a84570a9a000c13f86dd0cf61c0439f826b01ba03e43e5824f0f7d09fe004800d01e6000c2bf85f30cbe198c33a826d0a76156c30785cd0fda09343e4417d813a000c0be869d0da604a42e041c197ae096c372829b027a1b020bec01902fa000c0068457038226140e7897b073e26041c98407080a07cc4c5825f0e02138436541cf868a0b5a0e0c01902fa000c22b84f5013a002422a81e30dba197c34b857f04e6136c0a4814b0db60704364850f1a3e143436a86df07b6073c06b824d0d962f5c0f9854508362fbc13b84a90c95073e08f800301f616142d48641055a030414b86828383052c0a48201002a17ca0bec09d000605f40e086970cb202a434e41c1800605240a5827f03821b7405487308383047c001857f04e6157430785cd050a065c14581c103c2080412281ce8383115c27a845516ba069411881c085171ae405486c084ff052c0a4800308ae13d432f867b0cde04a413681e10afe306432d87eb0c1e173414281970cba08c60dd81a482fb000c22b84f5013a002409287b5136e261c3db80550292052c0be865f0cf619bc09481db1832196c30785cd050a065c122865d0cc616f40dd8277030e0d2c463417d8006115c27a814d136a07f44cb814b02921edc4c389b70f6a049413f86dd0e6204a40ed86b5051603ec2d285a90b320ab41f382850402065c12286550dd61b143808231037609dc0be81868517035c126870104ee096c5eb829b0dd604f4362427f802e17fa02ac1250d42196402a85ff01ae0934026816f0d321a4c13b825b0566061a13ec16f10c909c600186cf0dba09cc29a8257188617c4353860d045616a402680fc813b0064001809d045a09f4138896684fb115c27a897484e325cc22a8421095205a46f0422d92e6115413f84a912ce05a4001824d03c608b4365804d00a502760018457001a002422a8125013a09c413e818b04fe08ac13b828b083215340798a3b1452093c0f186ca8517136400182d7085a24ec4b38969080e078c69686d284ff13640018457001a10845e683451d32259c0f186d284fb000c22a881102de1a9c35a81e309c22be43568421095109c64b9804d00120d2c032816912ce08b600181e30dba197c13980ff0b5218346bd85f0813b00244b9809d069601940b4800308ae00340048975127613d420c80a7980a03ca04ec00308ae0034004845512ea24ec27a8421083212a4079805384ee08aa001c45708aa049404e827f1c9213bc11b80530c5e000a02ac6a10bf21962001c2710006094c029841b013a08b413880030a761cac13e8675014e0024006843301e6015422b8bcd1c9213640928a7704de12341a285f9074205bc50b426f809a0fca001c27104fa014c20d80550866029c116828b04de0134004800d01e6115c5e686fd0cc6013c3148003078a0cfc1f9c17515050f16092816f15a1000e37e800d0006002422a83fd07f603dc06d86871a6601ec19289a484df002400680f30cfe1d0438280dd0a7609ba145c22d04fa014c20d843304e214e429b86fc84e301540538009001a09f4029841b086603cc22b8bcd024a09bc13886fd02ea05bc568833f15d109c6092816f049a2aaa137c12504dd08b60538009001a09f4029841b086603cc02a827f024a19ec380873f01ba08b43a3853d04df05bc513422d84fe0274398805308361cfc004800d04fa10cc0798457179a1c0433d80dd14ee0dfc39b8e4909de08dc092850b1d7615da053c009001a09f4029841b086603cc02a8457179a09fc04e8e4909de029c33d87310e021cfc13780dd01fa29dc11685a107e60dfc29e85ab0e6e1d1c28583d70aee365c0568285021a1a42053c27d00a6106c219809d04e2029c37b872b01ba14ec11642718012003413e8053083610cc079805508ae2f3409286630cea14ec116816106960d04568824d02e22d7a116c009001a09f4029841b086603cc02a867106962102053c05504e2014c20d845704fe027472484ef046e0494053822d03da0abc1e2853b0a721a3c3a0828b01b215dc07e850b0a1a168439a86e90b5610ec05a810c878b049422b827f013a39242778237014e08b40f682af00aa09c413e8053083610cc37e86850a6e10d406d870501fa15dc2d084f70a1614342ed86f90dc20dfc05a83db078908b6004800d04fa014c20d843301e6049422b827f013a3924277823703da0abc08c822d0ae2049422b827f013a3924277823703da0abc0538009001a09f4029841b086603cc03c86fd0a6e15e438240a780aa09c472484d91aa618342d480a701fd15c6004857080ab014c20d827d1c92136413f822d0d6a196c35782730d12015421986a901ba14ec07e87751aa510ce006800908651a2613f805308ae027472484ef046e1154092862f9cae325a02ac00d00120154354843384ea399a02ac6af0cb600340048125047e037429d80f3002a289a029c27d045a014c32d80550865156659f832d169910ce116827f00a61ad413e865b04e610cc354809d0d561154254800900ca10b416b8e4909b2156429a8d530c1a16a407e8e1b195115661398d8902c2035c20580fd0b5218342ac824f19e5058603c8877049a210203cc253049e20c2029c43308aa) (ReplayFast.packedGroup 6 0xb4c38e873d0a761bfc12582770952156409640a3810e09ac03d805308860f8c1f5872f0ca61064210873d0e3a00bc31c8051014617c42ae85350a76078c37f812d04ee092a051c60b0bae35b204ec26b001217b426e817d0c1a0fa41f683e50b52191c38484210e0e00bc030862b00a230740f08874810f014c001865f013a021c33d80a308c611d423b86790cce0fa40be40a380a6027404380a3083219d421080030cbe19ec13681af0396115c0048455024a057c26582b1043208bc11d823909523bcc330867909e218fc115855b09ba0fb4030808d0c12068c0c285870b32197460b80d10332082c57d40a38cf6072c001865f08ae049427a866f0bb2306433c8609044e0f942cc817d08c6057c11c863f0146034a0d7c1cb0006197c09282b502be118c23a84770cf2199c1f4817d0cf615a42b383c482fb089c2f684dd0fdd0276001865f00a6115c006800908aa0494043867b013a128c2528421179a106c19f834b038613d43378675030e138413b854d01e6198c27e853b049a2d8204ec0030cbe021c33d826d0cee014c0048455024a04a448d8421083219ac04e867506e60abc15b82b502be301c231817d0bea18142ad855d0a76078c331855904ee04b20bec1af034a1972094c45709ea0f1204ec0030cbe021c33d805308ae002422a83c509ea13c420c823b013a15342a2829f19b20aec032865b037a05bc32e819b10c9027620c84550012246c006824b01e609fc07c40878006197c22b800d0012115420e8423084e0e4c19186750cde0b5c1f38087078a159c12580f31d4603e40f083a116a9021e211842705ae003420e867508aa00241918457072615a412580f3003a3a8a029c00308ae00340048455024a014c20e8423084e0e4c19182d700f6197c33786590cd619d41f381290446196c141824b01e6198c309826502920534043817d0cee160c0dc809d0c3617dc0e285c7031215943d8417d8506049424f8121838e062204ec3730241021e122824880f7108c21382d70006003422b841d07260024227817d0da61b5c03d82b3056e0ae404e85610ac6021c12d854301da1b7c13c80a10c82035406080c30d921b5428c84ff06fe2e2a13cc9951c2e26c2043c41d00061b5c21186d3084e0b5c006800901e61b2c06e8086813b107400186d708461b4c21382d7001a1154004832308ae0e4c12580f30d963a8c06e809c82fb10741f3817d04f2092a0bec00d07ce107400480f302f90f9e2b08563078b0f140f08e22878b26140f189b682fb108c21382d708aa002420e832308ae00341c9817d0aca065c145825f04e21bdc37e84fd127e0e7c4a2428b9316078c4de427184be1bf41fe83fb1349065e0f081e701522d3c5b08a4907fa1caa0bec0f903c202a45af8a470297094c37b40f99292269c4dd83fd04be1bf203dc423084e0b5c001800d08aa002420e832308ae0e4c36986d700f603cc36580dd010e3a8c04eca77107a0e842b28948810f15842b18a7f14aa0e944a4407b8006108c369800d08ae10741c984270012049413c824b0ac2158c0c480650d4e05bc40f88910746223a029c003001a002422a809d02fa246c210841901f208fc02986dd0cbe1a5c36786d704e6047c0a4814b04e2065c0f9824b01ae03b413b84a900ca1a9c0b7888b01fa0c3c2d38bc90da21624043880700f618920cbc0030dba15fc22b84550a6a15142ad829f0c1e17340cb81a50d7109c6001865f05660adc125805584b6035c138405381f205f420c842108aa02740298149029604a402a84a90d6a196c355857f04da047c1e2829f05160adc125825b0a6a035c2ad860d0c1e16a42e680fd032e014435281bf0c450f1635786b508ae115435b85450a6e07cc5af80d703c2078c2fc428b853e06940cd86a480ab115c004845504ee08ac125804d00c214d42a281c5053e096c06b8055034a066c32e405584d603f42d4860d0be206940cd86c480a7115c22a86a10cb209b402a8053025a09dc12585350a8a156c14f860d04b616a406b80fc849700340048e66825b002422a84a900ca21ca029c04d02de014c34940f982fa106404e800308ae003400484550a9a03cc07c86970d42196434c869f01ba14ec526805583c2078c02a40f98012003420c80f308aa115c2a68421000605240a580f90952019409681290d6a196c35486af078a037429d81e1149904b636586a702de362207cc14b0292106400180f9025a1b7432f86cb04e60a2c122824a878b0024006841901e6115422b854d04ca092c126824f129d092e004800d01e6115422b854d0492092c2bf828b0cea14ec2ad87ed141d0a2e2bf811f0b8a18145e885f104a603ea125c67b0e7e047c06e8c1f0f7e2f6207cc421083205240a580f900120034079845508ae153448d800304961b7433d87010e7e07840f380dd1482293432883f70756290a125c14b02920024006841901e6000c2bf827f023e09cc12586cb0dae037429d85f1149a183c12285cc849715fc0a5814903c2079c2ae860f0b9a065c12482310d750926124824b149909fe004800d083203cc22a891b0006197c331867503c2079c29d8b51149a2d841fc83ab16b103e622a84570a9a000c14282af0456013407c827f0afe0a2c32f86630cea09b40f081e70a761fb4507855c851715fc001811f04e617143028bd10aba))) (q (q (ReplayFast.packedGroup 6 0x14207cc427010f0064043409f8d5a02a432d408b810e079c017848d0006115c0068125011610845e684f516ae2d3c0b8833906822d040c58e7a8117021c0f3802f091a000c22b800d00121154092808b013e018403281c5031209dc07c84f50756209420c8b4b0a9a03cc5a88a4107f604a612986fc81f3079c0048455169e246c5dd80d306462d045b0840308162d5c03d83a10295027e001845708aa109420f84f51b0a2d3a045c08703ce00bc246800308ae002422a808b09ea0ebc4128b3b10de05c41988d64811700bc246800908aa2d3c43a81711236359416b83311681021e0018457010e13d4017848d024a261c0b8808b09c21ab40c58ca7013d034e00484551b29028e20483228117000c22b84f5130e123400681250e621ad40c58ca712f60e7c4c08bcd07261c7c201832b12fd021e017800908aa246c20c808712fe00744bd83a9011626042a983f70e7d021e043808b013f00744bd408b875e261a043c41908aa00bc22b84d902e20a2c602854c80b70184028c1c5031100d600184571dd100be0018457001a002422a8125005e1094214841f085613d416b8393064600d425184a9038e05a43fa804d00b6040402886d30dae021c045809f074226a41fc894a813f2dac1fc8a5681172d5c6f08a74810f00bc2148003084a107c215845709ea115401a84a902d2049425181c70fea013402d810100a21b3c312837505ae00341c986d31d321b7426d86db0bb21a5c0a4814d0116163c2ea8c25066e1b341cf83a508e626ba028c45500120c8c22b800d07260b5c02881e703c626044bd897f127a0fe41cf872a80a31154004832308ae00341c9805300f601445ab81e1136501461fc805080f7252c0f08a4880a726a40f08b4e80a31cfc39587190c6e09b42ae83750c16175c19b83a1130e37844a54035805e115c2128003085613d41e2802f0852107c22b8425001a0e4c16b8003085613d4369803504f2385c6e9403596e62df41d18994805f000c004812500a6021c03d8051005e027c36980d30386062c0c48ca704ee00d420d86cf00c2028c01986410d9a0284163899481a7000c028809f0da6003422b808700f613d401786dd00a61a9c0b780d3179a03e45c48891136e0e846538b7c81f31b4c26d86db17c6145c13c83a507462dca069c00905ae019443f8891074a207a04fc02f010e01ec00180510dba09cc21084190dae00d402a86a702de027c2d4860d0be214d429b824b0dbe0abc2bc409f803203fa01ac6d70dba115c006800908aa1b2c2a680f301ba14ec540402f80a2021c03d80530006115c22a8125005e108420c84a30952072c02a803509e208ec23a815e80ab115c22a82770496151414f8054806b000c028808700f61154017842100a612a40b484190dae002436e814708ae0034365854d01e6037429d865118aa2932017c08700f6000c02886dd00a6115c22a812509ea073c369802f0386027c0c38035055e0ad40af80d309461b3c2ec84770db61b340d284db058e1ae40cd8b0a81a7000c22b800d179a106c19f809c813f000c369845709ea1b7422a804d0696128c05185d9013d00be00180510da6115c043807b09ea1b740298455094a1a9c01785d902de027e32086db0142136c2ff4035824a070c04f402f8006014402980350d9a00bc31283790da6115c043807b09ea1b741398455094a1a9c2ec816f02d61b6c04584db1942163a04fc277030d027636b8457001a002422a86cb0a9a03cc41e8ea280a3021c03d80530006115c006800908aa0494028809d09461294210841b06960cfc0e1818709ea09dc04f854d01e6065a04ec00d0006021c03d8053001211540928129078a246c2108419075e027403281c3031209dc64580f3003203e204ec09d03c226544d3881f02de0cb46b240a3801200bc030409f88ae00340048455024a128c2528421179a106c1a5833f0386061c13b854d01e60a2c12f82710e021bdc37e84e109f90276439816f0ab23592028c08700f6014c0018457001204940e5809d013e08e401a815f0e2200bc23184750c761d1427883e9014607840f380a90e62108438f806100a221d2051c2270c7609ac09280a30a4e17ec5e880ff183a306c026871f0d6a12840c540a38c7600240f184df0e62108438f806100a2204a04fc08700f6027402981cb04d6049432a8225013e028c0af846308ea1d141f6858501a630342ce816f0c02149c2e0822c8147021c04e807b0caa027c112800300a6115c117823b0dd61d1427883ed078a028c4c38975040e08242d98c110985028e04f845503c6137c4b387310842360c254409d80a6072c043807b0006115c22a8125013a118c0af84cb05620ad411d823909e204b40be84dd09c21cbc21084190952028c2b9417d824a17fc2fc8987009a05bc06b824d030e096c354412d88aa079c04f80a90c9a108420c84a90c86028e026822a813b014c0e5808700f6000c22b8125013a057c11d84f1014607840f38b5a814726d40f18982813b15fc029808704d601ec001845708ea11dc278809d0e1e028c09686090c1618342cc85d70b5205f438e842102521cbc25080a90d6605bc07f417d8b5209ac08f83710b1605f419a80fd184a0fd439784190e7905f60288639005e194c1128cfe825b09ac0048455183217c42ae872f0a6a078c48d84210832) (ReplayFast.packedGroup 6 0x40406e807b083601940018103024a00bc22b84f5194e022c027873109ba1cbc337811f04da15fc026845504ee016c25185d90d3a088c0e080d7081a03f412e85a9050a0a6c15681930d81040e027802f024a2a1c0f289508203013c0178457001a0e4c203840503e6021c38084e10ded021e092808681bb000c03d80dd08ae13d4027802f08aa0494080841b17de022c398866f0b02040c2bf826d09ba047c11584a30e5e0abc15a82770bb214cc37b869d08c6088c11886c1051206ac5fd4101800601ec06e845709ea0494216810102060d146f8410381ba013c017812503161ab4061817503ca2a92080c04f005e0494270808b0cf60d14054818b01861ad207fc73f09c21caa03dc457000613d4027802f024a10a416b807b15362adc069c1e512a901ee22b800d083e0e4c21482d7000613d4017812501a6022c38a872b065a01ec07cc0dd10a501ee22a8009083e10a4191802f08ae0494081810100f50376027802f024a203c0f2884481a71154004841f08520c8c22b800309ea0306027802f024a029e54f8acf03ca2562027c04f005e000c22b800d001211540928427083a108c21582d706461b5c1c986d3011615842b3805595a2092c079404f805e000c22b800d024a015427a86d3009e10a420f82d70726022a03dc5e115a1013e00180550da6115c27a802f024a01ec053804f17de1014045404f80aa01ec05385350006003432f86d308ae13d436e802f0012049436b8393085a022c1a283470a2e062c35380c30142190402780ed0d06036c137882c809f00bc00181250182013c3648219047a1b6c26d83e50c0e2a541048aa68187257c0ba880e809f00bc001812501aa030c01886d50c4a0dfc027884c814f000c00686d308ae13d436e802f024a07cc05386d70726092c15780d312ca2bac1d18ada81a7000c29b85790dbd029e017812517de101c045407b80060154369845709ea00bc09286cb00f62fbc0458405080e021e75e808681172e445588ad7074a256a043c12515560934513407b80061b2c32f86dd005e115c006800908aa049436b80f30a9a037429d8a2680ab00bc0018457001a002422a81250832109402a86cb01f203cc2a6824d049e289a02ac003084a197c21084190dba115403d848d00aa12a203dc003084a197c21086cf005e0024092805b0d4e019424a805710a1016e0048125031609dc02d405388ae00340048455024a03cc2a68ad0805f000c22b800d00121154092802f091a021c029807b02e21a9c0c5808b083210842128061038a062413b86cb01e61534126824f013b00644a7408b824a00bc2468053000601ec0b886a70316013436e8457001a13d43698ca701161b3c20d8bcd085201741a08e990cbe1894139809d04ee062415981bb038e096c35c86d901ae0664044408b824a00bc2468053000601ec0b886a703161b4c02686dd010e123c36c81c7099606242318263050209dc32f86cb049a093c07e85a50b52173c3068d5309b61b6c23986cd058e0f8c1b8830080f7014c017848d0006002422a8125084e107421180510d9e0c8c16b818b0d4e05dc1f04053810e115c02984270006108427a8429083600bc0b881e3001a00246f580a700f5014e017808703c2078c246800308ae022c028805301a60b5c27a899706563324017808703c6115c2468051000613d416b81e1132e0cac006842d07261c6408089b307f201ea069c053005e1234045805108ae002422a8125083210940328061038a062413b854d003a00240068425083203cc186808703c2034c1d783ab133609c449f40d380120034212841901e60c3404381e103c6034c1d489bd04e201ea069cb7f0252295a029c02f091a022c028808703c2078c22b800908aa04940698419084a246c0328061038a062413b854d00a600240068425083203cc22a891b0756250c13889ac81a700bc246808b00a2021c0f081e30006115c22a84f5135236142058deb00f5022e0178171010e07840f1848d0006115c092818b1aca034c35a848f0d6203fc04582d709ea2084198899681170494246818b084a196c22a80091236359440c84930c4607342658c07011503fe092802f091a062c0b88d65010e078406986b503b6078c001812d0656052c20c84250d5e196c07f85a90c1a354c29a824f0a6e1aa435b829f0af1052e22b82d709ea2202069c02f0012115420e842306460b5c045812d0bb9022e40c8331131d021e017848d00121154092808701a6022c213841d084610ac0288323031625fc0b8809e81a7021c017848d0006115c09280d3084e108427a86d302e21a9c0c58341068e2cec4bf83a5169d034e017848d000604940698051031605c435340d380061b3c043802f091a115c09286dd091e125436c86a7038e062c0c4828104ee03e420c8bef09ea1b4c00c897f12f6261c06984030aa60e7c5ac4087810e00bc00181710d4e052c20d84270852301407c414b824a12340c5800308ae1b3c028832b0dba123c36c81c703120a0413b80f908322fbc27a86d312f62d041d18553167a10145a240f98d96197c36e8457001a002422a86d701e6153406e853b1499021e017848d01f2021c09681711aca34bc16b83af10ea05260f38812825b12340bb832f1ac9021e07c802f091a0144043412987fa04a2028c009024a10ac03280610506)) (q (ReplayFast.packedGroup 6 0x974031812505fe27a465e89eb173222b412f89ed06aa2f0212fc12504ba018c5cc88ad05fe27a465e89eb008a015c19e89f3180e27c40c8c19f0345018e12d8cbd13d6018c28b82f5177612c44f64063872e018c4f9800104c627c44f58007032227b412f833d1c3e27bc69882f5097a1124228848907060ecc01784690a3639ba0c8c06313e6097c0c889ee84bf00040928b9704bd098e60383091a6e05745db406397a60d2403141918002001c1a98d59062635544568cc5064e06440468c3d1385097e4e18c8713cd00ae02281250b2a24ac0158d3884bb0af412dc2ff13d1092e6fc824985a22a2208bc01f0082023408b424582ba0c2476c423d8822012c3c2845107261094043423b841e2eca11cc48706760b3a118cedb0945020e0408dc7010508be0038ee6845b1db405a876084570de42f3422781be0a3414b82950ef5089600a880c80d71a04310806b0d29033e05080ce8447214c7078874843f0d4c6184219875e2eea0edc4cf0a41073e0d08bec839b133c2428c6a839701246d341c5883e01820e0c33917bd06e61d78516836712f425941b19b860bd46688d3c823f047c08e87b2835f009463d41ab86aa355a0d1c35f17d9065e02488fe832710641c840cf843e02cc0674187808a3a9a0c2c275053105f61ba85ee82f315fc1b587b882d71174263847c82ab07f4210878a82970c0c22e83cb09aa0bc400089031d8d04d629484cd08b639bc1728134825b0afc7554129808a369a090c3090079046e22d8e52821b0cf43c5410383ca34d2080c349180d03fe5f78d7c81db1474237408781da021c07940fd881e0e4a07dc925049a03ea03cc43900f103ee0508c0301f503e60e58bce814712240514035806a013449140dd80322a2a060ce9b1281029e08f85010be102960e584770991027e2f1882d02ea2882044c43f0b21021e14e811a80f708f4297407989fe149202fc05f158605d4424405f82e205bc443405b84ea0a6c15d405797de35aa02ac53b02c9014e10783c3017101461d68e88809f0f3448d838e809b082c5f54035840e082449a402f93d627dc1de89ee80130914220824d049e04342c685248007014422a80030846108401a804d0952002421280651236013c01781250cd6196c7768aa510a22fe41d7805680a3014c02884550006108c2108035009a12a4027802f024a0154552805795ca07944af4055806a013422a80090006246c210804f005e04940ba86ab065e029a029c003024a01441d78df080a3000c2108035009a00242128065009e00bc09280a5101d00d60018419006a01440298129001a000c20c8e8308aa002448d80c080a700340018419006a3a0c22b845508461534027802f024a2aac4b281e515d501460068003083200d47418009084a03cc027802f024a285451181e51271013622a80090006246c2128423084210640278457001a016c13b824b091a08ac29a8545009a018414f825b01ae03b40288ef500a619b433d866b061e10c41368e0c80a7014400184230842013c13580fd0b4e16a42eb860d0be21c7c393830f06d60cd2028c003084a108c20c804f0e7e19d41368c20806b11540048003123610942118419005e115c00680f30a9a014c04386fc800700bc22b800d001211540928003084e107421582d706460e4c01a808b0e56015c356828300aa158c028818a80ab0034004812500a9015e0018427024a00bc16b800d0856115c20e8393006a022c38a866f001205a402b806501f100d622b800d000610741c984550012109c19182d7085600bc0928561006a159c028824b031603cc56886750e321abc37e805707c201e44494003809e00bc0018457024a13d403d805f12c2022406e809f01fe022c65381cf031503fe02781250006003403d845709ea00bc02f8961011202a41c98407080a07cc043866281bb022402f8003001a115c27a802f08aa04940b480dd15ca12a40e78bcd0115037602781250006003403d845709ea00bc02f8961011202a40ba8eed10a62f34653808a8113013c092800300f6115c27a802f00be2584052866e80bf000c03d845709ea013c0178125020203740268ca701161cc4337826d025a10b407f834100a6052c06b80fd0b4e16d402f824b04ee1ab4044872d092206cc0bc408988ae000c27a8125005e040403d80dd194e022c027873109ba1cbc09680ff085a0d04029805f04960ad4299846304ee1ab4136866f009a052c06b80fd0b4a16c42ec869d044606c40aa405f809e04940178101000601ec22b84f501ba329c045873104da19bc026814b01ae03f42d4860d025a03fc216834100a60d2c08180090a6a095c2ad80890e5a048402f81cd098d048609281208113013409284910d5a01740c48631037602240cc86c0829700bc080807b009e04b407f80dd085a0d0402980030206049422b84f5194e022c22a8ad10a8a0a7c12d82b7034a066c360412d80060494017810108ae13d406e8ca70116013c1f7812d0dee052c0b58aa1177a2a6a0b5c1e5049a24e20a5c125005e0404001845709ea0374653808b025a1bdc20d8715009e1034205814b02d60794127896482d7049454f8aa506562a6a0a5c04f024a00bc080800300f6115c27a80dd194e022c398826d0cde013406b80fd0b52183409686f707de12342f8824f15421dbc4a9412d8012) (ReplayFast.packedGroup 6 0x2ae44f18aa9077e081c06580b882430254069800f000209b454d8a9d13a62a1c029c20f00a6032e0a180cb028e0482136c00f04da06a4545426d812a003c64f80d3089206a454489511b7609a60098842801b034c2258449001a39947318ab117aa09b456c40d3801e06540698e651cc6116c56c826904db3a845474269813228640ca8e6508b62b64224800718a60d34201832481a7322422d80d3046f006c4b14231832a2a82069cc9b176a37e2007c0d3046208dc0078ad301322a8c50f8bb51521003e13b8097001e121c13480b7154a277c73a8a9284d309dc04c8e61153633e450b400f88ba003413b800f04d908de11880d31c2608dc1348277956202ec5504269801e0034134826d88b20e2c3e74269890e09a455c80b715cd09a6243800d18ba02641e5879d04d202dc54d8a1712aa381455b426992be2b545528e0515c908de709823101a6003c0068ab315a62b8405b84d515ba121c22c423181a60004007800d02aa2b4c1188e1315c213541e5845905e60c64683423182aa034c569809713ba026450f8aa3001a08c462e834f15c508c60aa895d0892366c09ac013109d034e08d80d281df001c19c8bef063d034e06981951566285c72e895501de004c708884681df065454d895508ba0df4006836104622ae42b781351576291455b8b9103e20ec455a840b03ca154c3cb81d30f3214f411f842b01de1e6a118c1950782323455b80f11cda2aea069c19501a608c455b8ab308ba03c455d823706c2099e46a823d84a61f7a09ac45d01e2003c00687a1090e04d211bc19508ba03c455d800105e60ecc62540f1801e0034078423182aa034c56f82190459034e11880d302aa08da069c19515360654069423792ba07945514231832a08c454d8e0512a908c60aa8aa302aa368c57184891b3608b6427801312b908ae0098848845300644b34223803225b210ec01912e9084619e8bde83d305c46bd41db8026216a0e6c019151106fe00a88008377006455641ad82e20bf20c2c17504d505f61fc876e82f700644cc40cf840e033a0bccc8d12a905261938cb0826700644cd4119833e066c47440ef812a03ba03ec07d0231048e15b8ebe823b06ec0df8dbe82370c1466f404f812e013a07eceb5007501be134806e80e303f4038410f813208f2033c10100cd04161b08ee281a3121406840fd815a153a015c2c1005503ee266811a81f3135c07e4079852201e2075c00f19c9036601182e681a3133c2db40a58692060c09b82d705a6108c05284aa819f082c58640c3849a059a05ac0191cd502ce00e8aee8163142c1ec40af84261452053c26d0446052442240a1818605bc0b8881e810b160c24785010ab500be017808516360efc594408587820f0c5894071938608244e6406d93a60064492405b878e172201dc0b3099e157c277805b038e00ec24284cf099211c4139405b8abe1214038855f03b6133c277823700b614c2035c20b0b59016e2af84850946076c059827b099e13bc11b805b057615d4116405b816605ec267855f09de076c13d823703d900ee05984cf0abe0afc15e805b061600ec242854d083608c201dc05b099e157c0ed84ef01661214118823700d604cc002827b0836073414f81810fe600ea035c27b030607b202dc1db0166133c2af84ef046e35a40ed80b304f6133c2af84ef046e09e40e382bb050a11cc23a84a119c2118c00580eb0586001400782bf090a123426c8535024e1654082805b0a8e348421e827707a607a40428c291d16364c03580b100da191438186f50dde199437983eb0afe0dac053406d80da18f431986270c32187c310862d0c3a09a41f1821d016a028407d406d80da15fc15584450e661a8c376867d0cae02842cd406d824601b430285570e261b1c35186ed0cfa1c8432b83dd035a0874133859302f901b6057806d04d21c4a058c29308761a2a057c06d0d36361c324406d82460f74115406b8d1a1c5c39c87290e4a18d438686fb0ce6047421f80d907c605e202dc0b304f2157c07581db04f6133c27784750b2a041411b81c7057611cc670848d09b214d414f829d030a0a6c0e683ef0586003c15f82c1046e0d8c1e9805b18523a2c6c982110aae180c30485ab0b3201ac34686c30dce18d439d864f088202bc087406b80d61c2c33486e30c920f6c067406b857e0b041ee80b101f201b4035822901a108463a486c70d461bb439c82110cad09e62af848500e3128c267807084ef0a9c69f40eb899e157c27781db046e02cc2428277094608b46b4800f00160604214829f055203aa13bc4850abe133c0e38cab081a1532059c485173a02cc64b422d8836073202dc0050016021404081bf00b501c6670841b0b6d01b6036874f0e9601c43a640f9916a2e9c45940b383b6133c2af84ef04ea08dc07c81ec816302c405a80b30eba1d6c3a982770ebd02c63aa8279087602c411687670ed21dac2be836d014d09e63c0877f0f0609de21b836d0afe029a07cc4cf0abe13bc24284a501f204da139c00308b109c61af8c4484df009c22f8e8684db088c0f281e3101d09ae197828684c7067c3f1425f897a125a12ec4d50729019e5e98349030616547618033084a019a11acc07061234dc691815d00ba00fc11a80d480c7049412e8063173222b417f89e904be27b465e89eb04c609961938cb684c7))))) (q (q (q (ReplayFast.packedGroup 6 0x19c08d803f07ee015203dcd771982343202ac055077a0e04170403f994a299201ec10300de0a8c01e803f061608240a1814d128e32b453d40558032250201fc2a300de040c01e803f14e631bc521403f80de0a8c08181b7007b04440338309013a301c193830b0412050c0a3848100f614bc0fd803d007e0ae400f8093020201541a44111868e0d3c521405580aa0c52081c06f0546019c513810302360db450c41038546040c50a820906b206dc50e4103854628541048359068e2872037c06f027a019c151806f0222040c1b88ca504010dc608d82a282070af4035811b0205044603782a300ce0dc41b9836f02210dce26b8a751b56290a1b8c37100de0a8c1b983ad0ac23a021b9cdad14e50dc6037813d054601bc033837102aa040a088c111003225221b8c2bd00d604041b88dab002a20fa1b8c101002a20c2081c11114c22e3c1a9819b189213fc25c406f8546019c512806f057a01ac511810314290cde19b829e86df000c15e8bdc85470a8c704405582e2015424e436d877a13ea1acc34b14450d3e1048dd712890d2e656893885b7000c16d434994fe272c6d28a4685d700644a242db91862e6441a42a3803a3332100ca631b5628fa081c10312710676512813d8032253203ac3cd0fc2025c0c9406f82222882035c00305d5019e03382d5145d019e1a782db0236250c0a38139026e075c0b4806b14e201bc536819d00ce29aa035c34f05b6051c09c81d7026e01ac03a811b14ba250c29a82a314d201bc53683a30ede0e0c273842f07be119c16f83510f8501be1a7807505b6051c09b82a314d205a409c81d7145e046c52e84f709b229041a48a6b097a0a1c0e88327027a080424c8cb503a601bc25a4349869e0b6c08d894300cf019c1a542a3980e0c2422d8e9d08fd06766ad8553064e352203ac34f00d629bc652811b14b901660ae818f00b2067477280751d1504b6001812c80d728bc5208943054629b40358eaf139101ae1a78a6700d60be61d48c7e85472904035834f14ce13541a48e7d075a321404b89c9040e109c2d640fb8a520a8c07d406b869e29045378a67145e08241ac89c905f229b426883ad190a109c0354359800629045378a2f0412299c16180971286004c41b8b99176623121a7c9430036293a1a4ca2f06923124517434b802620da1a4ca67148208241038a6f079e27221a3c3ad03f90d161d68596853f0a7c20d8c84866f0f2c0dbc3ad036d0be665689428547145415185d304250b6e50d8019128506ce00182c11ae901e603c8c8d127101e63de87bb07720ed41a2893900361dbc1fb84b105f20b6c2e485e700260a3c5f385d5066e01e40d94345927232b450a42dd80060b720d1c1a10345014e0018052867f004c49c43359272004c41643258f563212191c3cd012e0e3a190c80f102620446d28820810b218c42f808510d100e66c78038863f0fdc5d34319971a27da154c2a90af10c2e00c893c84c31354130425384a6093c1268a8084a72d7c1298a468607065405b80bb16a906ee0dd898c86030a1c613825484671444119851885cf3b745fe42e584da31ea102c2a3040a15e2087c04b08221e1418f8b93021d0b3e04b8bc4856f0adc19042c7880a3b420cbc197056f112427942ad9a8609ee13d818c853f0eb4268838c840b15bc2bd41fb804200f20e3c1c70905077e19c8d06821f0d8408741b789a23aa42138c84820b12240828596824b0ce464240ed87963aca042c2b7053e218442c88670a3a1e947398829055a04941c18cb909c61f041d983b70776075c0ef885d027200a40a380ed08d60bd41bb82ed010a32ba092c2b7053e218442c88671ce620a4092851d057a1e9c3d2839707360b5c28b832705ea32c40768469105e051c0db8b9b02721ff40eb831303a213940e9836f06b207ec10287e6855b219c15b829f10c2216468682ad072e051c28b82f501d90ade421801910210a7e4338859053e21ac156814701da0bd428b83971972079440842ad826e05a46bd429f90ce216414f8811027207940a38cb919a603b2155c3ad00750a9e1a28d06853f219c0eb881119720e5c110882f1c0a216214ec7e1079a112c5fa429b86be0b7a14cc4bb17c10a5e7008a3c852b007474b429382ea378206dc7890ee6036c3cf42919bd2094c1278a3c851b38e443d428b80262182144c80b002a2482142c951002a2042141c94d00362962140c8fb03322bba13fc04900ad04be09781d284f32c3c1fb8b04845b006440b4135809602646d340d382e22f2a02ec05d185d014e16087d8801f1474281400d81a600340078ab31512116c55c8bb51535003e22480071ae6014c09a8309001d014e006895d08b625444508952801f003c115827704f208b422d800d00a6004c5da885480a7014c28b8397089209fc1a682e3077a258a13fc007064a0fbc1c2427980a6003c5458a910a2e0e5c22d87c1152d08ae115895684ef09dc4a9405381a611240298953153609b413bc013108909b60038d7280a7034c0298a89151e1124003826d17760cf41c4832284db014c090c26912a1014e73c800d80a6398c006845b01322b6450980cb83522852029c0d3001e00040658a19143e285c22d8a25142606a40298dd88197034c224800f01962acc560895d1bba0efc6dd813481970254069800f0002116c0908ac7152e) (q (ReplayFast.packedGroup 6 0x385203bc00d00de01dc069c0a1076901de03b800d09ae103c037839507260ea410d84ad17660e4410383cf104e005c4ea40a1800e0ce465d407985d20d9a03bc06f04ed0036006806f00ee12246cd8d1a80ef0034075806f830e007403b8bdf00de003419c82f880ef01e402480a100ee32ec00e83391c0d01de03c80a1001a122400e8a51002a01dc41c407981a601e409480a10132011465d833d025d034e00680a100f2034c5ef833d1a29034e244801d1b36294203cc00d00f22f7c03780d3002a200a069c00d003a01e45ef806f0332005443d833b1d1e223a03cc0a100f101be04c8d60801b0b04006806f17be0cf406981c5036e0dc454d8e7513a90716069800d00de2f7c19e82c1038a235454d819917ee0d244ea41c581a6071419a8e751b890cd664d80d3801a01bc5ef833d0b720d34160833501a606dc00e8c5f124d034e5ef833d0b720d347428105003a317c0694335801a01bc5ef833d0b720b0419a8361036e0dc459c8e7514010cd6006806f17be0cf474281c5003a04646f68145040e034a0e2c00d00de0416160834880df00342448d9b066e333c00680a3066e01ba006c33705820ee4006810517be0f1419d81b7066a07140098e751bbe0b7219ac84503360f1a0e2ce75104d04161dc8337066900361dc833709120f1400687fb105a06642dc8bdf069a0cec4228851185a2154269835917da213a006c3b9038a0f141dd8bdf067604141dc8199078e30b40cc832117be0cec025848915ce134c1ac8bf700190f1e6cc8aa487770ee419b833e820b0ee41e383bb020a08aa1ddc3c707720eec2dc83611092005c55643c7878a07041e283b9066e22ec50c882d1b160c8451043c587720ed21e1c1951cb90eee19b83b91c7e285a1dcc3370696070403c43b7812a030219bc37d066d0ed670c8e2c801b00344ef81a313b9003616080c1001a068c1d2c8510026257a10dc21b11a90e4655c801710a90cde73c833686af117c1b64337814212241ab8aa1066e0dc403b8a9a86e30b040ca834e86af0284469837106ae0cdc0508aa115460e4454d80ff03462a921c8c0a1154606541128e4f13a50dc619b80a10912366c6c68489066e366c0508a9b066e0284550819501421224160822513a604243e6837515510d5e19b80a115422a742448d9b153606541514337814209da190c1751795022e1cb803b011503ae71b884c801b003407542e5802e211216ac7fb038b004c44c40a189120284190833700ee0b542448bb50582007400c81c480ef011419e87c71b0a01dc172433781420cdc051c33d008a028a19bc321066e0b5600e801905a90cde24482c1003a006444f84ad0389034e50480d311610c8605084891b3637ba0e2c3751331028619b801501420d2c02480191036369c09283211c69028600c80a1002a36b440e40a1802a0d2c19b81c509120b041ba80490032208c1ab819b0142058a1abc357069a2efa19bc337002a00643fc4337866e00540cc85d11c550d2e00e8e26866f1224160833706ea00543ff8bb510110cde1cd801d09120b0400a886d095a0dd4441432586be06843c741c5830e071216acdad132507160e285bf003a0b5408d832485ab16fc0aa8015003a2004095c2d502562f2a192c1190ba2005443e41c5803a006411684891b36263203bc077038908b600a822c863f0cec60342f9802a21ea151c02300a503b607c85e909ae103c24480ec844b008402940ed88461534076854482830094008412f803a381a081c3ef0fc1032e04e803d198e36b401f403d813a00f40338a1f01962864509835308ca12c2065ca1508be28940d48a1281830084008409d807a116c04e803f08b6027404fc19b0b8204ac0a0409d9426032c51240798032089202ac12f02c900f602a80c102060a8c03382f9007a0dc404f809d00f10c2e6868397042f2ea416b409f94f629f41fb876f128d00f6033803d0546040c269836f042e36b4269836f042e28840cd85c11ab233d40b4809f0fd222ea17cc0c100ce00f41518103099a0dc417c830b1b5a0df40338a1915a22e9a185ca5f063e29f203cca1900f2288a17cc36f042e36b450c8a2105d7066c1a98d54842f287c2fe8a7881830e4408182a3007a030410b8cc705f20baa10bca151446085c0a5c4d502950bae185814d05d5085e10b8e6485d7050c103891e81830bac1518067064a030213ac2750a910bae08182a3007a0cdc17582a3007a13541e583a917de0e3219bca1d142a135403a83371382288c10bc2070695052e1d482168207052c151803d00ce040c1d2809d80f602721d2c14b00ce00f4151810306fa2b440b683148207134c1b781031442066c6ac8d5511760d341a98a19004e332a1cdc30919bd052e01e82a300ce052c081c1550032040c4a0414b943a052c0818a1887230bac50e41af879613540c98d808007000c0d7438f80061e8a102c00304090b9600182e48717000c28f43898006304a1c0c00318010dfe0018b9486f3000c5d143778006378a1bac003082d0dce0018c5c86db000c2b7435980062f521a7c00317310d260018c5a868f000c5ee420180062e5a0fdc00317e506de0018b9a833b000c3c6413d80063052088c00318f5004600180108207066c080c35301c101be00e8e08807b00f402aca13007f006449d403d833a01bc01e81030546) (ReplayFast.packedGroup 6 0x121c68583e911ed107647488b10fca227a1a5c12b012e0d2a20bc48707d3117c26a82728697092c11bc1a102df2fdc11b412b839202fc095828100460e0402983ed117a1ff40b785a285030064453412b803a07240118053025604ca0bdc2511a1605ea11dc1e112d9072601c80d5007209da05fc0bf0169040e7238879002a2aba05fc039030e02fc04f80d59c7a2aba05fca8d003a2c0a049c909003a236201cc0bf00710136490809f124500e6026810301b2008c182803901b2024c15c81c901aa1dc2081cd050099017602e801903ca2a5202ec95103c625d2026c05d09ae0134140801b113a26244b3823b0206249211dc23b11390a06026805d09ae23ec5a1828115de339c1f4404d80ba135c02681bf016a0d2c00d8017082e343c408434b809a06fc02e84d70696105e0818e1c869701340ed80cf023205120edc1db12d10136011805d04020d2c026801b082e226c4528bb5112d105e00d841712ee24b44a6441787c21032026c34b0046080400d804d11363a84452404d809a105a20cce0112ed105e7498bb312750d2e02e802304020d2c1f088b114161036256825a869702b410a81a7023204541a5840c846f389420b417b82f6007411b4417924e2752107cb43147a2bbc1078506881b24444608bb511d10d2e06782ef176628aa177c0cf02121de20cec8d3003a23ea099ca89002a216a02ec05d017f0c3405f40e382662aea05fc3cb08be06bc000836505e5017602e80bf01b2038c0df8c7d033a244447d8291176223a20cec05d01c602fc00d819d113a229c25f88a481c7017406c8d9f017f017407180d91aa202fa10dc199049e185205fc19d017e25a4009885b18fa07fe6438a2a833b006c0538c7d05de24ea071c05d061a036407180b5033a032c4968dfb1bfd02d605a8e411be22052071c0d90495017602e80e3115e22e445b84bf1159038e20380e300ba008c67881ff0402086c48288fb120e22fc10783fd174a050c3ca89008437008c0ff8201040e086c4898c0b1181086e00d88971816229a0ffcd0f0ffe005c47d41bf837e2004009889e837f006c73f40e380ba0c3401181bf068a07fc10d82010196038c46988e511c2315c44c40e38032038c44e421b868a0b5400c80e31c5d07fe47b88d111ce07fc47a41bf80ba363402e8dc080db086c00e81be80bb01b41a5805d1aa2279a02ec34b00da01740318023040212b450889cd04a22f2202ec06d00460d2c02e8e1c881320a41dac01312450d2e1da84090696103411d8b62881b008c100823b1496102e0cc8c3a8697008c1008aff069628a2204c023076a01b4204805d868a0c143c58039012601740ab8d44881338ec718886c876b01b468783b5080f0ea42cb43b5876a0fd658783b7803625e21dace9f05132c3400d8976814f005c6d0406d814e01b414483b513ca12fc4f143b5803231c449a428993a2006449b8019126a0064186802305120804065825107fa313a053c0a71c0204ac11d8aa8814f029c54380a70032262c18680a71c5e008c10080cb06970ff461a40a7814e098c54c40a78696006405383b7137d029e00c8015061a029c01183f4814f208c1a281550b2e0e5c41080a7197220721a5c34b00460ed4201cabb003625921dac30d07ea0ed21a5c01d0032008c4cd830d06960fd610080cb021209441fe80e682f705ec55c43f3802a220a1f6c24f17190fa64fd8103820630d21f3c1e3197102fe06c8aee80b302fc15f802300b200421f2c45f1d290f0e19d8ecc86730ce416b43b7841607440f0897886f707844b441cf87fa11ea055c32d196102a6044809f01522a8405588db1c02276c075800d033a24b406540ab813e0de407540a9813e346c04f8abf013e02a468b88da81530af4044809f069e03aa044c09f001a022456580a9157a065408d8aae81530224006809f159602a40558e791cb502ae006809f040e0efc055895881530224006809f153d0226054809f076e02ec044811b12a9022605483b701760f9404f83e906f62ae410483eb078602241fc88d507ce0d6c0e78ab486f7027c22f837b03362ad46aa8cf5061f0c3c40243eb878202aa1f4c11b076d0f9605483b70176027c08d8ab0876f027c1db83e507d206541e1833715590fa6662821f13450f9673a80a8815702ac1c143b7813e256c00d8ab1043e2afa054c09f076e02a40ca811b15350ede04f80a907ca0edc19b8dd8876f02a41f28195013e0efc54d83b719310f9604f8a9c8153027c5504089832a027c034811b13aa1f4c3e883c307f20f9455c820907ce2ad41c2831503a22ec418b839d065202a4123808887cf027c045838487cb2f1c1e843e3857e06da1f0c4d7080a1f821efc08d1b950eee02383ba860f0c1c1eec99f017626421e9c20718c90a6625b832702d20a62080c45b02010f1e6938d78878b2d1c1bc887087770af400f8010877330243e741b9861206e21dbc3bf19650e565b2833f10f10dc616c835f034e0da435f4367890a129c6de4359857a0eda060c2bd01810cfe021806e866f0d4c63940e39146369444a40898112038a19ac24d00a90c1e0aa899e85f30fe45e14277803237520a4c149180d0716011830708ba323a070c4ad16d9034e22f8be480ef0d7c0d080e080df0afc011801080b736ac02d400d830e0034037807701a6072a097c04b067e))) (q (ReplayFast.packedGroup 6 0x3360078027012e06bc03880e501b2036c1bc80e718f2042c10480cd1761039601383cd012e0392073cb2115e6094407381d281b7009c1e6800f032e106c15b40d9801e009c04b80f701b60de406c801d002e05cc42240f7801e009c04b82bf036e0de406c8e45190e003c013809706f2390406c40e589a2064c2d740d9804e025c00780d9057e06bc0db807101ee039451e40f7857e003c0138097035e036c0db80d900e203dc1488c8702132ec452c40f7801e009c04b81af01b601c406c8379061a032c148806117620fca06dc027012e003c1bc80db035e01c400b886b10d2073c1c5882e81cb2d140e78b4281b7009c04b800f06f20364038838b161e216c4b48291145603dc1fe80e4811f007400b884280e30f8401340659a521f12030cbb51571009e007802700e2117c1e584d505e20184737808f00ca003c038845f079613cc03084d5057e09cc245808f0716044c03383450f5a321c057ce431675023e007802700e2117c1e584d500c239bc17882bf09e609cc245810f0f9e036a030c07109aa117c15f800f004e09cc0d78007079612146fa8109015e0b1c08a842508420182032c0db17c607ba030c13900c20ab409b406182720184032808f02fe37f40b5411588be0bc41f2815b08f2084c2ba8ed6822701c41e587cf00e202bc26a845f001e0f2c1378e6f01b60d341d58c3f0719036e11980db0a65043e26a852b075615941c684f5083607b46b48123095502be038800f09aa117c15f802704e606bc00383cb090a0b1c6fa8425084208cc46385750212043c1568db902b202ba087ccfb0272084c1f24109801e01c40d7800707960b1c2128421118e0422085c9ab00262232084c4070169041e4bf801b167503b65858cad12d1039e11d8a8c81bf082c0e882fb0a09033612881a080e3046c03840bf84522a1a03ec20717d101c6038807d13ce027c0b989d280fb01f40388ea113722d0a03ec15300e3003c01381fb00e201f44e68e7913ed01f60d4825a80e3003c01381fb00e20a2473c828280e33a8467c8d08809f07ac6e54039865a30ca007c17b007201c41e6809701be17a40d7807d009e232446688cf117a22fc2b68209001e232c2d783ef010f093c627404f82f600e4038809700fa0f342f4804f01d901f602c80be809f05ec01c8071012e00a40d783cd0bd202fc02980df010e09440ea81f5059e074c08381d701ce0fbc14e804f17260c8c03e831b055e0acc09d8edf0319021e47c8bb5123901c601c808700e222f445f8e75115101c6038817b06ae00e406680ed91ce367448340cd990e02fa038c0cd0072021c45f80cd0072021c45e80711891033601c80cd120a239c6818c48819b00e4066825101da22dc5d888ac81db09446858e7511ed033601c80ed0a8100e62038038816f005c4174075802e216201cc0ed0072033408484d500ea02da084c0cd007203b40bd80bf0212037c0858d511451042e0bd80df021612b41318a848217098c51d4109810e27344e789c5097e270a06fc4110096013e5c9804e819b00e407680d703e6037c08484d500ea03344f38d9d13fd033622f84d500ea035c1e5811309ee069c1be82d9049a043c0cc81450f261dec0fa81f70036042c28a83c90bbe167c0668d930ec5043e11e89f8821303b4749810f033230ec74980ed0212037c014817b012e014c00b8876821f08f457f410981da00e408489e7081627fa084c24d081a0c6206fc0d701da04641488166816f021c4e78263138900e60bd80ad010e043c01c80df09aa117c1be82bf021202dc13984870036392a084c11501bf0a5c5154039815a021c087845f0796135408980ed034e04240b08039035d036e1588578807302b4043845f0796135408984f703e605ec01c837d057e000405b861105e609cc6c98487063a094c3c3838d0eb21094211820501be089c1ff80da82c3069c0f9811905221dea089cd3302260a8428c410f821e05844dc801b083105865868e011685043e056817b010e02fc107810f016e006c00b8161130a00ac4094161841605840158bb3102105862568972822b005c1518160821f008c076817b015a021c08a820f042a014c087801702c320bc7008830821f042400b81f302c22fc43be408782f6012c04c810f082210a4043420f815a085408a820e81db05ec207848906e603b400385bb05d2246c768420f834e046427b820f05de12b4515417b807205ec47e834b1232093c0bd803911fa0cfc48b84d500ea22d462388ec869705ec01c833f122e23f476a80671cf223b219fc17b007223f419f88b511da0d2c25f891886970f340bd80391a8e019c5da88ec867f00e40bd8ea111d908de42f801312d905ee08d817a83df04e467b852d03dd072600b888c82f705ec6a880be83432e1c65689ac82f700e41cc8b02817f101c05f416f8046014c05a412d890e04b2095c33f020502fe05f8c9d1bde02fe0e480bf025605bc4688e7519d622ac04b8381035e22ec5da88e282df100c0b7817b012e08da0bdc1a11c020514104817b0052014c0d7839082f706bc4f1416f82de0afc1a58099012e02dc50989d11526105c0bd434b82de0a0600b802300a6210a0b7ca8903420a0404b816e850306bc2568ab88257072405f812b0132025c1a58281083a02dc1f48e751b521ebc45443e9857e22b445e88f304a2) (q (ReplayFast.packedGroup 6 0x3865478a1d1b3a2b6a066c04b06b102be1af8d6e80af001c02b4091890e0244024823911c9024619d8d30807b00f454f407d80fa0eec46c407d857a0d7c62f89d90692024201ec07d007902a60ca82dc813b0894716407d80fa2a7464e804b06b206c44e94087864e356a03eca9f010e2a1c5508a9d00fa234c04c82dc80fb2a8c03e835f0b862a6a045c2c3069e02d2043ca9f007b00f4543407d9546068c552833b1a0d00f650a800d1b3a2aaa013c30d00790046007801100e22d2c03e811b002201c40138067057e008c1c480ae80fb065408d8b3a80e3046c0238173002201f4043801100e101f6008802700fa032a038c00f00e22cf2023c011001e011c0278af4808f0044023808b01270654577408b8022009c01182bf15de28a41c48074810f06546ff407d80460afc1c48e29002e008c15f83891c41011e008800f15e9004608d807d004e00f4033800f010e004405d80951a1e280a008c03d004e019c0438023057e0e2400880470126390c045409388be024c0d481c881270384484408b804e00f403382bf00fa008c0088047010e0b641ca890906422da42568b6d173e086c5b74087804e00f40338023057e021c1c48e431605021e00780bb160501f608d8027007a019c007807d155e02ec095407d807a09da027c30500460b4c28b8397064e2e8201ec11b00fa013c15f800f0176008c01e80111aa2021c1c48047037d021e03e804f007a009c7228d51001e02ec1bc801b112d00f6013807d1c82003c05d8023057e0e2400e803c80fb013c043808b00460afc04e80a90126221403e81b701c901f603e83f7049e0afc0718047019a0042072c24f19da2ec46a8834d07a22442071c8b103321852049c0a900460afc1a483890126093c1fb8c47019b033422f8804819b12fc50540a9801e2ddc127828d001e0afc1a48c471409027615f80b50692038c127805500fa2752049cd0f1419022e043804f001e0afc045809300b22dc404e8b7b08be2e7c5bc819b1aaa2fdc1a683d1140d027610484ad121a06dc50383eb1325024e04f82bf156611740c7834d0126134c1a3819b1aaa2ad2049c7cf076611740078d13013e008c15f8ab91cee2ad40358179156d022e043804f0116008c15f8093019a354468780a908be03941a481850139039615f88b1008e066c6aa8cf5061e0042066c2bf0152117c5cf819b17ee28241f18d51121d02a615f8d511a1e349448881b71415027640081b71055024e00782bf03522dd422f8b9f16e635644858d0f07c62812045c09f0046003c15f80890712211c045845f09a609cc0c284851569022e04f8ab9057e12b446a8ea1036e2752043c04f004e003c52880870522296c62389c701ca0422043c0870196294c15f808b08be2e7c52a819b0b8206146ac8cf502d220cc3f488c08117003c528802314b239dc52a8a5904122ec411f80fd0115013e0278093002e008c15f800f01760e246d04093804e3422043c0590139013e013808712d2024c0278b0700b20732049c00f160a09e4587824f001e34341cb8e99099a14fa027c463145625a422f800f160a1f6c3ee8023057e134c049827311d212141f18b09098a27a425e8019151202a440283f1030a216c6e6808d009e0bd458583b11d3203b412a846916922eb43a881f90406148c1948241036a172a027cdcd011a0bd412a8147009d024e26982731ab212145844087801e2c140138a2b00460afc58680cd08ba2c1c04980e704f2021c58740e7961a39dc584803b072e20ec4f481b711d204641ad875706cd036e1ad82fd05320c4a066cb0d001e2c140138a2b00460afc06d8a8900b22c1c04980cd04f2357c4f4834903b5024e4b48b0b1d32024a06dc96903c2036c5a98b0e81b72c340078b0500460afc0668b0b1d320f9c1dc8b06819b39dc0358b0881570e8468640a994562a240238c628127079465c408b94ae32b449f40278236022c013810681232564009884a8117009c00782bf0126024405d8c87011502460488027190e2aba049c091004e321c5464091813e00740138b028117040c1268bc9069e024a013c11b004d016e054809f15a5009e02d802701160244055819506f204fa048c05b001e02440458027019a0c0c3d6801710e10336007805b0116009c16c801707890246045805b1bf5022e02d808b001e2cf402c8aef07f2035c01187d70b820c545c6845f02d20c9c1488b43026e02440ab8b3f09922f82045cdff00b7321c06682cd019a071401187d708be09241fc8023001e0b641c28317062a0d341b5811f070e0ecc1ed843705da0bd4073805b01b62ae45d8825101162aea073c7f115662dec00c8dab074d036e1ed805b156a1f4c55c844704aa2ec40a8814f048e090c2e6405b87b600640a6893308da160c02d83a6819b321c013800f019a02ec1bc800f0529009e06d82cd01b6009c76588fa81b7009c0078b3d001e37ca069c01310d5009e6438027059a003c68c4027801e009c5b380d301b503963fb83d081a703340698c3511d22444752891281b30d6c6764027804e0d940c7402781b20b3401340db986a23ea013c00f004e027c76588e881b3003c06c8ad301522a3a06cc01d019b003c6894071801e380a013cab11d962352007c0d9001e009c15f81b701b6019c03880d901b603340728c871b3a2d42072cc8715e5) (ReplayFast.packedGroup 6 0xfdc3b740ef86c203bc1bb40298052045604a838082270cb46bb4037826e33dc6158036821f0e5c6a6410b8a12151a084c35506260b245ed410785460042081c4bd093211ac2a8851b09e104062448d7280cf0d2403340fd849e353a07bc01f07bd0196162806481eb0104463408f811e04ca079c20b07d503b6116822a813b007c6f34047861a011a025c04b013903ae00783028177003c05d40e593b6003c4eb40db86aa1ddc6c8831681af2e3c6c88ba681ab0eb45dd40c987ba06544c640b5878239b2048c30d0021022619d8bde80fb10545ef804b085203ca038c24d041901861a98c0e80bf0f0c76d8ece80470efc2f28c5e801b00f4006800f192a0034007803d00be235c54e8957004600f4007807100c22af2038c00f0382049450c8e051589017e006800f007a2a2c54e838f1cf22862024c09700f9003602480110046003402f8a87151202ec140405f8236012601e8c95007a012455e802300be235c030c19f007a356406d8ac280bf00f40248abd157e2a74011805f15822a2c0cd80890776030c50c405f857a05241848a19077606dc6e6822a809300f4011800d1515008e01e8023001e2a740248a19001e25f2024c03d0046012400780d68093008c04c803d001e0eec64a4023804601245558a871d7a2e32024c05f002202d4024806100e2099c05d816e80e3362c08680c900e20242064c89912a2203c190895e80e30fec1288bb9047a1fea030c0b500923a4c472404980be004408d8361009202d403880ed15120f4403040b580be008c49c811b1cd1017e011803d153a2b2450c805f047a235a02fca19157e255c02f8db71559017e50c8957157e315c56283fb00be0c2c55e405f943209fc10c805f0b4501c605d806e804700f4011830d00e2255c5648abf07ee34341cb83a1042e2ab2011c03d01aa0b0406480d70236008c05a83810692039206bca9d1592098c46b40c98582035c0db82dd0192046c072c0ed017637ea06ac0111579032654e8a8b1cea268a04ec0990822098202dc2c3012e016a045c3fb04a2313a01ec03d00da022c04e8dfb019239e412540c98132333204ec06d0116026401e8a9b142e39e4544408b807a01b404582311535022e036808b032a0272045c03d01162ac40648aaf18ce2ac407289d481930034544408b80da00f404580c91bf6026400d8c591271032604b80ec811701b404581951ce1027600d8e511cea2a3a045c03d15762a6c1278b8d151101b604e808b00da032401e8d9f186e114a04ec08b007a035400d8dfb013a259206aca9b1576098c46a409d849e03d2045c0c9007a022a036c03d01aa027407580c9007a0b7400b80f70252369c097806d1d26211207bc2dd01ee367c07e8ebd0fbd03f65138e93155503de00d804b1b4e03dc4b287df049e37ea07bc8ab033a39d446840f58fbe2262075c03d155e03b401e82250169039e16181b6819300f468d80c9007a03b407a80e718ce03ac17f819b185a04044f140f581da03d44e983bf19c60e0a07ac2cb13b20bfc0cd800d0fc62792076c9d5153639d454440eb86a6319c2e189dc81cf319c4e940c9819200f468d40c9813a0c3407b803d013a03941a9830d05b203241b481a70496066c35f83491c8103265c783b30192092a072c3531512066c6398a17061a0b8c1d980c911aa0dc41a480b4819303240fa8c48813b039404e8a9f1b62032a04ec03d044a0274172803d013a089400b82dd105a3a4c3fd40e581ca008400d838112b1039601e802107022aba070c2c100b701240a0403d80b600f410f8a9e80fb0f3c12e405b843e00f454680ed00b60a9c07a405b80fa2a3c02d8e7513b5016e03e803d15960d4c54782bd00b60d24075405b9596038402d816d062501f601e82bd00fa0d4c0728c6701ce274465289e319da279468b848509a622ac1ba827313ba022422680f681cb00f407280fd1a2e0b545e982f5096103f615e81b701ef0cdc06540e5807a0af419b80cb069206dc07281ab074901f601e8a8d00fa03b673a89d880fb00f454680ed012a01f207ac03d151a0af416c8acd01da0d240db884b031623641b481a702ea0c92076ce7900cd039e4e882eb13bd039646882eb11bd038656883168123098c46d40778aa6126201ec03d12a200f403b821904d100f603b81b905b20c3401e800d0122259407b800d057a3124009820710ae0d244f2409185b20c341f6803c80ef01dc0768a8680ef0244070800d01ca0fb44b28e7903ca074400982070412215c4f2831115da000c22d807711c903964b0801313fa214a070c0e1063e2a92070c00d1556066c6ce8d99142a211470f82f505be0d34708409185b20c3401e80e101fe0484006819b0fc60242070c0e705b20c3401e80e112a22a3c54a8a9315222eb4646876f097a08fc12683bf07de284c05789d101ea2342070c0e705b20c3401e800d01fa03844b28ae315b62ba473c876f034635745d68a2707de239466e89e481c300341278e7501ca03340708bad12be314449c40fd83361f8c57540e785b20c3401e80e7090e0cec3c280fd12a22a547028a1281fb121c19d8785001a0fb407bce79144d039e16c830d007a0af407380ed92a22a545d6824f049a2a640e08a1281cf00341f6896515c62ba473c8013144e068c42b8099069e2392072c921175a2782071c3a31d6d)))) (q (q (ReplayFast.packedGroup 6 0x108c25484a307363b6a05fc089002102861058cac810725ac640896b014a057a01bc01712d100ce68b8066803f003c10f8af0800b007c0928c85064e001401981731dce02640338c33145100ce002803182ba02fa002cc85024a0a7c1d9801f075a003c7738099000a032c2688da303ae0362002c51705ea0c9c0b9800518660b845164029803224a200fc15d003e341407a401f82ba00a4033815d003e01e4007803112d634140af401f875a0b1c7738097001e007c1ec403184ca3212014c3ad014203e200fcee70a2e04941178c8518fe135400f838f001e0b1c155840506c63724041842701b200c40198d6309de00dc014827503d903be1268ec881bb057457840d98842053a058c96b01ba2c5c00d8b01198a28b415e830d12d6004c42e834900c608d40798b15163635646618c8300420fbc11f815702a215440c681a50aea1522057c0990776345c01040a3816204f40578b1901460042057cafb00be029408e405f857a2cc402f8b2707362cbc64381b1097a28dc4fa81b7013b02bc010405f813a048410f805e814702744ba80a3025902a66ac8020813b2cdc04e802101522c9c09e81df00ce003c58c838f189a28da054c09d00422cdc054806701b22c2c0ca811319da219c1a9837916310366054806700f62cda054c09d004203644fa80a901de06c458c40a981522c2a06cc975013a008459b80d9004a045457d8a37049e0fec6a68bb9072e2eec43340d996160654070409d813a2c9c06c806703be04f206cc00f1632036468b8b0a81b3006c4ba409d966e03640868b0b032a0df408f8b3105fa05a40ba8d3710ce0a8c112809d1631047e61c84871a6e3ae42648cbe821b2cdc1cd810d01b30364033410d965e067c09f8b3117da0bf41af811f021a2c6209ec97500362c2a096c01310cd047e433817516610476433801312e9035613180208163087454a408d82e209f2033c3991606001611b8223151a017c58f8af300222c4400281b1190e019c4f64081800a0d2203fc23d0041017e682823680170d3c002c2c1057e002c1b180048017017c0b98021057e0b041b481a700fe067c35f4005800a002c0468bab01020a9408e81a480ff0d7c1ad8b1080bf057402f406b807a2a2a02fc2bd049500a628580b1001e0f5a010ccf100fe23bc01088f9005201ec47640218052004401088eb057a00a4476807f11de3b04633833702f222b41a488bc804323ac1cd8021057a00a4476807f11de01ac01d8461072e3b0469e812d115900860148185004223ac03f88ef009e23b2014ccf1023e035447c8029030a362c479855300fe23bc44d83a302aa23c425e825f09d212640f38d4b001900a601488f701aa23e4266811f021a017c3fe88e701fa23ca08fc07f11de035447c88eb036222b444d8123117a3534009839717761ff2014c029072e0ce2014c07f11de035447c8d4d0f8220ec45e88eb005222b206accf101460352010c89b00fe23bc16c88ed19de05f408f8d5d11ee22f447c88ad09a63b04010412d80fe23bc0968337117904b603f88ef030e134c010c021057a04f4189832702f2301c242836f0ac60b9a02fc07f11de04b4770805f072e24bc2af88bd1a9a23e20c3cced11f106160c2800d0032228a0c2c17311e903560c2889a80ff01e447c807f11ce026445e82511136006c4748187175a004c47a80d50ff901fe6788ee711ea226c03c88f91c16239a03cc4d700fe001c0c4840f19760dcc2dd807908420e320c4c15d030f23b444d818702ba003c10f88ea830f006c474418580261ff203fc15d001e23ac26b8185024201fa0c2c15d11d2003c47584d7002e1ff4094807e83030e5c01d8e9882cf05cc748415f8026217208bc4d708460e4a07bc13501122c1207ac0d312f103ae04f803c81d3027c0b340c7802625aa017cb1b13d600bc10585051ce620ec0e8851b19462c62062c173013e2ab205ec173013e2b02034c01d0019014620489230032018c4e840418082014202ec3611c2101060938011020e0104086818701d623a41318b0e807f37ac01f405182da014415e8349003225cc6f5893a80a3049c0b6805d00a2340202ec041073603dc0a8405182da02f45ff8069018a0da41af8069034e049c0cf80c70402014402e81f10f21031e093833501950316022833d1976098c0bd40bd97fe02740fe89fd072e02f469e8b2503562c7a05ecd1713d902761af819f096e060425e818480ff035c4764041811a010416e807f0316308c06380bd018a027446e80f501d2116c23c836d0552144a07ac1c31b7d03a60af82b51b9d01fe16e8117011a007c020809b031201fc074834101e906260c681a5055e06241a08c6881ef06340d282b102be03da0c6c2b9037a03da08bc08d00820b0c1c7834f012e062c6e88116831704740d282af1b9d06164f88c5f164506064f98c5f164905de0bb826a82ff218c2e1885a82f700644bc41798ffa303c479416f824e0064142416d824e092a0b5c01d02cf05cc01e4161813e00320aec09f02b705cc0064157897a1264746849682a70ebc2cb415186c62eaa0a7c42709e905361618097029300941bf4145890a35020a0c147060104fe19d805f08460b5a099c2bb03023ae2097c24502ba34dc691830903fa0ab413d84ed038d04ae0ae83c71a6d048e0108114824302841d480f8823f) (q (ReplayFast.packedGroup 6 0xf040498383072e037a02bc057000f000400380951639015e02b80950002336a02bc0950002015c02f8b17012a00040138a2c80af02540008b1b0126015c04181d703a608fc0e881f5097a123402c807b0112025c2b584b3069a0254000809300820df401f80ad013616e4035409780820df401f80ad07aa144a044c44909a636e4275810a80f70254000809300820db4035c0b100cd015e04a8001008206545804007812a00040208195160201ac0518007162e015c03d8066810704ec09c8169028101ae0208001012a06545808093049e01ec0338057162e353c10c885c800f025400080410126038c4b540018002001a02fc04106fa379401f40078082065404c805f007e0efc00383871882317c1f783f9161e0d342dd806680bf010402f806b00ce00fc02083bf00b2024c0ca80070fb61f7458389691a7a317c011839d06a20d7424385eb088e0e1c2008b090bae2d4c5f480fd066607740ec820309821732035c03f18ce010202cc39b012a010402c819505a101660208195012a01640418b0280b30254020805905b201ac01f8093032a02245878e9f161a34f402c82d9012a01041be803f015a3a641ea80968113010402c803f000e0222052c0271455020e020803f18ce016604a8041032a2c040088095008206540528b0f012602d4586824f00b22a245d780a30366020a02cc0950082065402c8b00816b02540208195014a2c3c04980b5007d029604a8041032a2c0422e8093007e02941ab80f1019e028c66b80591511029604a8041032a004458040958192024a000c093007e081c0a18147007e01041df8093040e00041708e330171024e04a804106fa05740494099807e06c402040958082017c0ae811b15e1017e0d8803e80830574052804100be35fc72a40719ae2170c1d9834d06a63b4c033405f814a017c02080710019022e002808a80e301c464380991a12025400280a3013204847058a3a814b017c4b3801b15de007c0ef806680e3003c5788099001e2a2c6438a2c808308a4093805f0132001c038893b0196078400a882f014a01041a18b531bed02960528a3880e3017c093824b000a36cc051405f81ee017c57a81731541017e02f80f701a202fc05d807102362c1207bccfd18ea00fc1038c6d01ee375c02f830681ef00fc0568d110135034655f8173162502fe01f80ad013625bc0b98e4c80bf017c63b80bf019339d401f40bf80be33f454740a59b6a00fa02fc17312de2bd402f80be812f133401f80ad08b603ea02fc03f015a026c0528097012a017c0f28b531656084414540a5814a0a2a04bc09504320a2a04ac21f00cd022e5d680a280e300640ad403f822a025c0ae803f00e22a3c57a8095190e28c2038c09f007e006472c403f80e2046c01f407182ba06540388a89022a025c049809503fd01c608a8097012606544b4809500e228aa01fc195022a02540ae80c9024e022c5158d2b01a2015c01f8a3481a3045404a80ca81170324093815d0116019c662824a811703240ae80d102da09b45dd8489072e022c6a68afe8117034408a815d019205b4136848900ae0254020803f166a022c59940d18192049c0ae824b02ba015c04680d11bc22be2068c15d1bd6045c4b340c98192043c01e815d032a045404a80f7023a28ac49d8057146a034451d81011c16086451b411f85360082080c24f022a02540ae8d4f105d034608a809502ba04740ca8a2b1276001c08080d0823b321c07bc15d022a025404b80931452015c57c811d15fe35341cb8bbb01ee216208ec15d022a025c0498967000e040408bc01310b1043e0ae810f00ce045404a815d1452025c6628092821f03240ae8067022a02540ca810f043e28aa087c15d032a09341fc8cc512d2397c1c240c9832a043c0b981bb021e032408b80dd023a33144ce411d80e2056a087c0c9032a045c5888cc51601032608b80c902e625ac0af819502e62c0400381011776043c58e40c9822e037408a8097023a03244ab80571bd6268208ec0710019045e08a8095145a185c0b98e9a822b05740284113803200f2086c17300a103e600e803c81ef05d42d140d1802620ba05fc01b16090226244802281072c240f48b0e80db2bc466d87a903ae36bc516808316a62c7201bc0990295009e0ae8037090a02fc044806d05820dd406880a301ee009c58683bd06fa06041c140f7873e006c3e0897681a31214036815d006e0b041ba841501a1031603a8aee817f057401b81351d0a3ab407b408982ba0222036c15d00da0b64044406d817e04d401b80bf0132009c0b9809f00da05cc03480c4817f02fc0ae8082817f009c07480370b720d3405f8b050246036662f89e8817f03a401b8e85004e16e41a6801702fd024e0498af4806f019c01b80bf004e022400d824b192224c44b840bf804e036401380370112121405f8d6701f208840c08b050496020469e8062817f009c01b825704b2092c0c18159026500de0138037017d03e61d884d70132045c2a640d9882606041f78385160900de0098036817f009c6d0885a811302240538089004e076a044c0831d0a0042041c7d5004f020c04480d900ce03e401380bf17fd03e604480d9017e004457840838106003206cc08302c102fe041816101b1020e05f808302e6036606c832701120a3c033408382e6020a06cc2d7090a) (ReplayFast.packedGroup 6 0xf469b8169000a2bbc00b8859001600da01cc00f000200cc0ae8041004a2be40b880b3000b00146038087014500a6010800b105d003e0ae802900ce00e4012800f00932c5c6ac80b8805300e403d815d008203040148263029a008201cc039061a003c01280bf162e21740ba82fd02ca008404c824f018100e605f8025001e2c5c033885d02ea0cbc004c4af02c50006012800f000200245c18b1702e6066c2e88ac28013003c000800905860304014803902e6321c51681df036e02a40334039801e00040048005018200e40068049013e028a024c029001e0b0c6f5817103c6005417e80890262039c0104039817a2c52004c001001e002459c800f19d10026004802900020094007815d162a2c5c58084bd029a217402e817509350026000800900f20574012800f033e030c58b8a2d1ab204d40334009800200241278263171a0082004c029004a003c5c2891505fa35640ba8b81012a2222000c03901d20004577800901d2087c0454009800203a401c802106be067c01284b705be0bf417a8af9035605d425e8067160e387c4314001809203a401c8025005202b4000802118c21f7c0cf835f04c60ecc12680731d8a01046a38009145628d40258a32809303a402a800101d2009401e876501d20134033803d003203a402a803d12e205dc024404d804a01340748055007a0c3404c805f011a006457b8973097a01da02fc0e90016015601e802100aa067c0128e8f15f10156131805518c2010412683b31a8e018c065404d80720094026803d02e6028c0028b07161212f404e800502e600e40008aee809b00e40ae80a3000a2bbc0128b0902e20bf4000802080970d7c14d8c61097a12cc17a84f905a611ac193814719260a1a01cc0f9007205cc6ed4039809600e400b804d02ba2162026c19102d6000466a404b81f2002c0b982f7023d00e607c8173004a2cb407c8173004a2be401c8071008100e60b9800104c63352012c025001e00e4060804b02e6347458e404b80720a9c0078069037500e601c805f007a05cc012804c8073017c153815d150e2bbc01c806100cd00e6012815d00820a9c577804b00720082025c02502ba0104025827115f900e6005838f10b200e45144061805601d2025c15d004a01040578067090e012c035807f1451017e0ae82a701660094020801d06f62d4a024c00b10210096153802509ae05cc01380490056002c033807902e6003c058805b945a321c5784049804a0124013805b02e6321c05b405b804a05cc0624049804a05cc01380c9145500966f8800d013e01a442d807b00ce003c58084d7011e02c403c400180be0b0c014800102ba0194012885b161203f40308098804b00a4024815d0586009401e8001006601940028d1d00b606dc04c808500c20282032c0330092003c2308025007a057404d405f806601240078461004a00f40ae805f00ce0a3c032809b828a013202fc09b005100960ae8033009200a40938025002a023c02d800500be0212024c15d005201241f78ba7011701ac0334033806605ac0538021011600f4069cc391a6d029e019802905860004053408b803a00ce045803d01a6035401080d7006600a404a816e81af0354045824a81ab022c07540d3811600f404f808b007a034c603806b064e0a3c11140d38016022c01e802910b603bc0738a2a811700a416181731a6e05a40458001036e04bc6f08a2a811734dc0b48173006f0bf4010402982ba00dc0458028816b321c41740a1990e28d2045c0d7061a02640208021024204d404580171d2620ba045ce93145501465848d4f10b500de014807b0082002c06a402981160144007815d005225ac00d8b01000a028c01b80a11635022e028800f02ba28b4126896b0036022c5804051805201440b983d3007902be26a80b480a3019c0288d1d0082135c05a405180ce00f419a80cb015e092a026cd1d008100a6086805100520df404f80e480530134014817300ae034c06bc06b01a9034e0b980570082048412d409980ce020c020402981a605cc17f80d302e627a40148d17190e026401040d380520136089804c813302644e14029801e0df4028817300520392068c173014d033e0ae8aee8193321c57740c1801e037205fc173001e03b2047c00b011d02ee0d8892280cb002c03240b980160082000c001029101f6000807c816b000406b40b18002036a04dc00101c1026600083ba80df000403740978002030204ac0010449024e00082a280070004001408980020b6a041c001039501ee000812880d7000416e4063800217a202fc0010221017642e8331162d010602e806700820fd202ec97901a600fe02e8b2b00020edc587833d05a60bd401f811f05462c72029c00100a5002e000800a80bb34141fa405982e6018a02bc17300cd01060208047163901060008d170042002c07a403f80020de40018b1d036227e2017c001020d001e5f68b06800302540038041032a00bc586800100ae019c1ab8b0f01260df401f80ad0136076c02e80d480af000404a8046805f02540178093008200fc73980a30416065402b8be900be133c5874057812a00bc0498041007e39cc0518153000100be04a805900820654583800782360006003800100b2025458a4007812a0004020809306fa00fc056805709ee39cc00380a3099e00ba02fc03f0082))) (q (q (ReplayFast.packedGroup 4 0x321c08480288017009c51483f9070a2ef41cb8014801300340b3832b02e6006c00481751022003c00580130212008200cc00d0022003400c805702e600746a680d1008a006c49d810500de00c4491401d8002003400c805702e60e5c1d08d2d003a05cc758401d82e600ac4b98967190e2d4c5f4893b03ae041409c813b006a051c0b484cd0aaa040c4b8401982e600440558d1d12cd004600081731a75000e0018011003d005601d80a28007005400c8811003a00644b4800301fe25ca001c16d004a00cc0338003009e004a019c06b035a0082001c03302de000c0108d17012a019a019c01901760092018cd3d0025007e00f816c805f01f4515401f8032259c00f806702de006419a833d01fe24ec5ef897303d205ea00fc01f004b000467e401f82de08a400980b906aa0074186812700320cd4065804312d2025c62f89228027007c04f80130019007e66d80138026007c0b9885c803f05cc063401382e6004c033806d0091004e186815d00ce2ffc545805b0a962c044b5806b00422bc4009885d0422098c01f400f802e00bc408400581422be2000c0050002003c019812700610016002801f004a01e200fc00f000a057400080330106019c00f8aef002e002c42c4025801e00f40698000800b0574000800f0066009457c80410072) (ReplayFast.packedGroup 3 0x5cc0d883b4801300040068007002605cc43081b1001603344144007801a002400380cf02e6003c3d481d703a6093c12680a5161d003e0b981da800f0024006800f00ae05cc5848aef000e216c07e805105262c3c11f802e800f00040b98b09160a01ac04a8093004227a400983bf12d232340518aef01e62c34095811906be001a007c009001a05cc584800f00260044694828e802305cc05c800102e62c141aa82f91456020406c400f82e6011a004c00d00320024008805702e601042448173002e006c408804501260254009802300b1002e0b980b510b1002600681730032010400480270022005c048800b0026)) (q (ReplayFast.packedGroup 2 0xc00380010236004a000c007001a000410f80568003001c08d800700260014000800d02e601ac11c8020800b00340b9800700d600840298e1f005a30e409b400180120004006800700d605cc0108005019a002c0078b24800b00340b9806b00420014007c17505f9001600681730009002e0098007001a) (ReplayFast.packedGroup 0 0x2ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24092 : (runProg 6 (evenMask 217) (s24092,get4 s24092 0) p24092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h83 h85 h89 h110 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24092 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z6891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1371,Z7353,Z1371,Z1371⟩,(R Z2319 u46 46),Z3863⟩,⟨⟨Z348,Z6998,Z348,Z348⟩,⟨(R u96 Z1559 96),Z7482,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2678 u114 114),Z4192⟩,⟨⟨(R u110 Z706 110),(R Z7123 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1844 u4 4),(R Z7588 u83 83),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4546⟩,⟨⟨Z1139,(R (R Z7241 u74 74) u89 89),Z1139,Z1139⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7775,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R u48 (R u32 Z3283 32) 48),Z5250⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6914 u74 74),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1420 32),Z7406,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 (R u110 Z2385 110) 112),Z3988⟩,⟨⟨Z472,(R Z7046 u74 74),Z472,Z472⟩,⟨(R u96 Z1604 96),(R Z7515 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2776,Z4306⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7174 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1920,(R Z7611 u83 83),Z1920,Z1920⟩,Z3061,Z4616⟩,⟨⟨(R u55 Z1167 55),(R Z7260 u74 74),(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2145,Z3451,Z5746⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6945,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1471 21),(R Z7436 u89 89),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u48 Z2411 48),Z4070⟩,⟨⟨Z544,Z7072,Z544,Z544⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2853,Z4394⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z7193 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u110 Z1959 110),(R Z7694 u89 89),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z4706⟩,⟨⟨(R u96 Z1236 96),Z7293,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2205,Z3595,Z6313⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6964 u83 83),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7456,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2626 u83 83) u119 119),Z4142⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z7092,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7555,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2965,Z4470⟩,⟨⟨(R u21 Z1044 21),(R Z7212 u74 74),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2016,(R Z7731 u89 89),Z2016,Z2016⟩,(R u110 Z3190 110),Z4936⟩,⟨⟨Z1315,Z7317,Z1315,Z1315⟩,(R u48 Z2249 48),Z3733,(R Z6415 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6899,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1375,Z7357,Z1375,Z1375⟩,(R u110 Z2329 110),Z3876⟩,⟨⟨Z377,Z7008,Z377,Z377⟩,⟨(R u32 Z1574 32),(R Z7491 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2724 113),Z4218⟩,⟨⟨Z735,Z7129,Z735,Z735⟩,⟨(R u68 Z1860 68),(R Z7592 u83 83),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3030,Z4562⟩,⟨⟨(R Z1143 u85 85),(R (R Z7246 u74 74) u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2116,Z7824,Z2116,Z2116⟩,Z3335,Z5266⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6919 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1430 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 (R u110 Z2389 110) 112),Z4006⟩,⟨⟨Z478,Z7053,Z478,Z478⟩,⟨(R u96 Z1608 96),(R Z7520 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2785 u114 114),Z4326⟩,⟨⟨Z894,(R Z7179 u74 74),Z894,Z894⟩,⟨Z1927,(R Z7616 u83 83),Z1927,Z1927⟩,Z3080,Z4652⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7269 u74 74),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u110 Z2167 110),Z3456,Z6109⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6950,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1480 21),(R Z7441 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u113 Z2511 113),Z4084⟩,⟨⟨Z564,Z7076,Z564,Z564⟩,⟨(R u2 Z1725 2),Z7538,(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4422⟩,⟨⟨Z990,(R Z7197 u74 74),Z990,Z990⟩,⟨Z1969,(R Z7699 u89 89),Z1969,Z1969⟩,Z3154,Z4732⟩,⟨⟨(R u96 Z1244 96),Z7299,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2215,Z3618,Z6345⟩⟩,⟨⟨⟨Z300,(R Z6969 u83 83),Z300,Z300⟩,⟨(R u32 Z1523 32),Z7462,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4152⟩,⟨⟨Z645,(R Z7097 u83 83),Z645,Z645⟩,⟨Z1808,Z7560,Z1808,Z1808⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4494⟩,⟨⟨Z1095,(R (R Z7217 u74 74) u83 83),Z1095,Z1095⟩,⟨(R (R Z2029 u111 111) u119 119),Z7743,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R u110 Z3204 110),Z4994⟩,⟨⟨Z1333,(R Z7322 u83 83),Z1333,Z1333⟩,(R u48 Z2259 48),Z3759,(R Z6507 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z6904 u74 74) u83 83),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1385,Z7397,Z1385,Z1385⟩,Z2339,Z3880⟩,⟨⟨(R u68 Z385 68),Z7028,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1579 32),(R Z7495 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2749,Z4246⟩,⟨⟨Z761,Z7135,Z761,Z761⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7597 u83 83),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z3046,Z4582⟩,⟨⟨Z1148,(R Z7250 u74 74),Z1148,Z1148⟩,Z2133,Z3395,Z5513⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z6935 u89 89),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1445 96),(R Z7416 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2403 48),Z4022⟩,⟨⟨Z519,Z7058,Z519,Z519⟩,⟨(R u96 Z1644 96),Z7524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u55 Z2807 55),Z4354⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z7183 u74 74),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1943,(R Z7624 u83 83),Z1943,Z1943⟩,(R (R Z3103 u108 108) u128 128),Z4666⟩,⟨⟨(R u32 Z1212 32),(R Z7273 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R (R Z2186 u74 74) u108 108),Z3510,(R Z6193 u74 74)⟩⟩,⟨⟨⟨Z262,Z6954,Z262,Z262⟩,⟨Z1485,Z7446,Z1485,Z1485⟩,(R u113 Z2515 113),Z4102⟩,⟨⟨(R Z590 u4 4),(R Z7082 u83 83),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1759 u114 114),Z7545,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u113 Z2927 113),Z4438⟩,⟨⟨Z998,(R (R Z7202 u74 74) u83 83),Z998,Z998⟩,⟨(R u55 Z1983 55),(R Z7711 u89 89),(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z3158,Z4885⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7307 u83 83),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2235,Z3656,Z6361⟩⟩,⟨⟨⟨Z320,(R Z6985 u89 89),Z320,Z320⟩,⟨(R u32 Z1534 32),Z7467,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2659,Z4166⟩,⟨⟨Z668,(R Z7101 u83 83),Z668,Z668⟩,⟨Z1815,(R (R Z7579 u83 83) u89 89),Z1815,Z1815⟩,(R Z2994 u114 114),Z4518⟩,⟨⟨(R u21 Z1102 21),(R (R Z7221 u74 74) u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2041 48),Z7748,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u55 Z3229 55),Z5072⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7326 u83 83),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2306,Z3763,Z6547⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6909 u74 74),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1413,Z7402,Z1413,Z1413⟩,(R u112 (R u110 Z2375 110) 112),Z3976⟩,⟨⟨(R u65 Z450 65),(R Z7039 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1599 96),(R Z7500 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4270⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7151,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1900,(R Z7602 u83 83),Z1900,Z1900⟩,Z3051,Z4602⟩,⟨⟨(R u21 Z1160 21),(R Z7255 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2138,Z3434,Z5636⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z6939,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1456 96),(R Z7421 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z4038⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z7067,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1652 96),Z7529,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z4370⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7188 u74 74),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u110 Z1955 110),(R Z7688 u89 89),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3109,Z4688⟩,⟨⟨(R u32 Z1221 32),(R Z7285 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2200,Z3566,Z6257⟩⟩,⟨⟨⟨Z276,(R (R Z6960 u83 83) u89 89),Z276,Z276⟩,⟨Z1508,Z7451,Z1508,Z1508⟩,(R (R u113 Z2521 113) u114 114),Z4126⟩,⟨⟨Z621,Z7087,Z621,Z621⟩,⟨Z1765,Z7550,Z1765,Z1765⟩,Z2946,Z4454⟩,⟨⟨(R u68 Z1029 68),(R Z7207 u74 74),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1992,(R Z7717 u89 89),Z1992,Z1992⟩,(R Z3181 u46 46),Z4926⟩,⟨⟨Z1310,Z7312,Z1310,Z1310⟩,(R (R Z2240 u108 108) u111 111),Z3708,Z6377⟩⟩,⟨⟨⟨Z334,Z6993,Z334,Z334⟩,⟨(R u96 Z1549 96),Z7474,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2674,Z4178⟩,⟨⟨Z692,(R Z7106 u83 83),Z692,Z692⟩,⟨Z1824,(R (R Z7583 u83 83) u89 89),Z1824,Z1824⟩,Z3005,Z4530⟩,⟨⟨Z1121,(R (R Z7226 u74 74) u83 83),Z1121,Z1121⟩,⟨(R u48 Z2048 48),Z7754,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z5223⟩,⟨⟨Z1363,(R Z7331 u83 83),Z1363,Z1363⟩,Z2313,Z3830,(R Z6884 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z6894,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1372,Z7354,Z1372,Z1372⟩,(R u110 Z2326 110),Z3873⟩,⟨⟨Z349,Z6999,Z349,Z349⟩,⟨(R u96 Z1560 96),Z7487,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2680 u114 114),Z4202⟩,⟨⟨(R u110 Z717 110),(R Z7125 u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1847,(R Z7589 u83 83),Z1847,Z1847⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z4548⟩,⟨⟨Z1140,(R (R Z7242 u74 74) u89 89),Z1140,Z1140⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7782,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u48 (R u32 Z3284 32) 48),Z5256⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6915 u74 74),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1424 32),Z7408,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 (R u110 Z2386 110) 112),Z3990⟩,⟨⟨Z475,(R Z7050 u74 74),Z475,Z475⟩,⟨(R u96 Z1605 96),(R Z7516 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2781 u114 114),Z4308⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7175 u74 74) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1922,(R Z7612 u83 83),Z1922,Z1922⟩,Z3066,Z4618⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7264 u74 74),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2146,Z3452,Z6041⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6946 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1472,(R Z7437 u89 89),Z1472,Z1472⟩,(R u48 Z2465 48),Z4078⟩,⟨⟨Z545,Z7073,Z545,Z545⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2866,Z4400⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z7194 u74 74),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1960,(R Z7695 u89 89),Z1960,Z1960⟩,Z3135,Z4714⟩,⟨⟨(R u96 Z1238 96),(R Z7294 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2209,Z3614,Z6317⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6965 u83 83),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1519,Z7458,Z1519,Z1519⟩,Z2628,Z4146⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z7093,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7556,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4476⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7213 u74 74),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7732 u89 89),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R u110 Z3192 110),Z4968⟩,⟨⟨Z1316,Z7318,Z1316,Z1316⟩,(R u48 Z2253 48),Z3735,(R Z6493 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6901 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1376,Z7360,Z1376,Z1376⟩,(R u110 Z2330 110),Z3877⟩,⟨⟨(R Z379 u4 4),Z7011,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1575 32),(R Z7492 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2731 u85 85) u119 119),Z4224⟩,⟨⟨Z739,Z7130,Z739,Z739⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7594 u83 83),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3031,Z4564⟩,⟨⟨(R Z1144 u85 85),(R (R Z7247 u74 74) u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2125,Z7825,Z2125,Z2125⟩,Z3337,Z5267⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6922,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1432 32),(R Z7413 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 (R u110 Z2390 110) 112),Z4010⟩,⟨⟨(R u2 Z479 2),Z7054,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1640 32),(R Z7521 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R Z2786 u114 114),Z4334⟩,⟨⟨(R u2 Z895 2),(R Z7180 u74 74),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1930,(R Z7617 u83 83),Z1930,Z1930⟩,Z3082,Z4654⟩,⟨⟨(R u32 Z1206 32),(R Z7270 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u110 Z2168 110),Z3460,Z6111⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6951,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1481 21),(R Z7442 u89 89),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u113 Z2512 113),Z4086⟩,⟨⟨Z565,Z7079,Z565,Z565⟩,⟨(R u2 Z1727 2),Z7539,(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R (R Z2892 u104 104) u128 128),Z4426⟩,⟨⟨Z991,(R Z7199 u74 74),Z991,Z991⟩,⟨(R u110 Z1970 110),(R Z7705 u89 89),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3155,Z4734⟩,⟨⟨(R u96 Z1245 96),Z7302,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2229,Z3619,Z6347⟩⟩,⟨⟨⟨Z308,(R Z6970 u83 83),Z308,Z308⟩,⟨(R u32 Z1531 32),Z7463,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4154⟩,⟨⟨Z665,(R Z7098 u83 83),Z665,Z665⟩,⟨Z1812,Z7565,Z1812,Z1812⟩,Z2985,Z4506⟩,⟨⟨(R u21 Z1096 21),(R (R Z7218 u74 74) u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2032 48),Z7745,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3211,Z5000⟩,⟨⟨Z1348,(R Z7323 u83 83),Z1348,Z1348⟩,(R u48 Z2260 48),Z3760,(R Z6521 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z6906 u74 74) u89 89),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7398 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2340,Z3881⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7030,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1580 32),(R Z7496 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2750,Z4254⟩,⟨⟨(R Z771 u80 80),Z7136,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7598 u83 83),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z3048,Z4584⟩,⟨⟨(R u21 Z1149 21),(R Z7251 u74 74),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2134,Z3399,Z5536⟩⟩,⟨⟨⟨(R u68 Z186 68),Z6936,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1446 96),(R Z7417 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2404 48),Z4024⟩,⟨⟨Z522,Z7059,Z522,Z522⟩,⟨(R u96 Z1645 96),Z7525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z4358⟩,⟨⟨Z920,(R Z7185 u74 74),Z920,Z920⟩,⟨(R Z1946 u46 46),(R Z7625 u83 83),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z3104 u108 108) u128 128),Z4668⟩,⟨⟨(R u32 Z1216 32),(R Z7275 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2189,Z3512,(R Z6205 u74 74)⟩⟩,⟨⟨⟨(R u2 Z264 2),Z6956,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u21 Z1486 21),Z7447,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u113 Z2516 113),Z4110⟩,⟨⟨(R Z591 u4 4),(R Z7084 u89 89),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7546,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u113 Z2930 113),Z4442⟩,⟨⟨(R Z1010 u4 4),(R (R Z7204 u74 74) u89 89),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u55 Z1989 55),(R Z7712 u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3163,Z4904⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7309 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2236 u108 108) u111 111),Z3660,Z6363⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6987 u89 89),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1535 32),Z7468,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2671,Z4168⟩,⟨⟨Z669,(R Z7102 u83 83),Z669,Z669⟩,⟨Z1817,(R (R Z7580 u83 83) u89 89),Z1817,Z1817⟩,(R Z2996 u114 114),Z4520⟩,⟨⟨(R u21 Z1104 21),(R (R Z7222 u74 74) u83 83),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2044 48),Z7749,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3234,Z5146⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7327 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2307,Z3764,Z6557⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z6910 u74 74),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1414 32),Z7403,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 (R u110 Z2376 110) 112),Z3978⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7040 u74 74) u83 83),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1600 96),(R Z7512 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4276⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7155,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1901,(R Z7603 u83 83),Z1901,Z1901⟩,Z3052,Z4606⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z7256 u74 74),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,Z2139,Z3436,Z5637⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z6940,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1457 96),(R Z7422 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2408 48),Z4042⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7068,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7530,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2840,Z4378⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R Z7189 u74 74) u83 83),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1956,(R Z7689 u89 89),Z1956,Z1956⟩,Z3115,Z4692⟩,⟨⟨(R u96 Z1229 96),(R Z7286 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2201,Z3569,Z6293⟩⟩,⟨⟨⟨Z287,(R Z6961 u83 83),Z287,Z287⟩,⟨(R (R Z1513 u85 85) u89 89),Z7452,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2603 113),Z4130⟩,⟨⟨Z622,Z7088,Z622,Z622⟩,⟨Z1770,Z7551,Z1770,Z1770⟩,Z2958,Z4458⟩,⟨⟨Z1030,(R Z7208 u74 74),Z1030,Z1030⟩,⟨(R u55 Z1993 55),(R Z7720 u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z3182 u46 46),Z4927⟩,⟨⟨Z1312,Z7313,Z1312,Z1312⟩,(R u48 Z2243 48),Z3716,(R Z6409 u83 83)⟩⟩,⟨⟨⟨Z335,Z6994,Z335,Z335⟩,⟨(R u96 Z1556 96),Z7476,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2675 u114 114),Z4182⟩,⟨⟨(R Z694 u46 46),(R Z7118 u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1832,(R (R Z7585 u83 83) u89 89),Z1832,Z1832⟩,Z3006,Z4532⟩,⟨⟨Z1134,(R (R Z7238 u74 74) u89 89),Z1134,Z1134⟩,⟨(R u48 Z2050 48),Z7757,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z5224⟩,⟨⟨Z1364,(R Z7343 u89 89),Z1364,Z1364⟩,Z2314,Z3859,Z6887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z6895,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1373,Z7355,Z1373,Z1373⟩,(R u110 Z2327 110),Z3874⟩,⟨⟨Z352,Z7000,Z352,Z352⟩,⟨Z1572,Z7488,Z1572,Z1572⟩,(R u113 Z2712 113),Z4210⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z7126 u89 89),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u68 Z1848 68),(R Z7590 u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4550⟩,⟨⟨Z1141,(R (R Z7243 u74 74) u89 89),Z1141,Z1141⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7790,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3331,Z5262⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6916 u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1425 32),Z7409,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 (R u110 Z2387 110) 112),Z3998⟩,⟨⟨(R u2 Z476 2),(R Z7051 u74 74),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1606 96),(R Z7517 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2782 u114 114),Z4314⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7177 u74 74) u89 89),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1923,(R Z7613 u83 83),Z1923,Z1923⟩,Z3075,Z4628⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7265 u74 74),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,Z2156,Z3454,(R Z6049 u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6948 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1477 21),(R Z7438 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u48 Z2466 48),Z4080⟩,⟨⟨Z550,Z7074,Z550,Z550⟩,⟨Z1712,Z7536,Z1712,Z1712⟩,(R (R (R Z2887 u104 104) u119 119) u128 128),Z4414⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z7195 u74 74),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u110 Z1967 110),(R Z7696 u89 89),(R u110 Z1967 110),(R u110 Z1967 110)⟩,Z3152,Z4722⟩,⟨⟨(R u96 Z1241 96),(R Z7296 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2212,Z3615,Z6319⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6966 u83 83),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1520 32),Z7460,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2647,Z4148⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z7094,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1796,Z7558,Z1796,Z1796⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4486⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7214 u74 74),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z7733,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,(R u110 Z3201 110),Z4971⟩,⟨⟨Z1317,Z7319,Z1317,Z1317⟩,(R u48 Z2254 48),Z3739,(R Z6497 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6902 u74 74),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1378,Z7361,Z1378,Z1378⟩,(R u110 Z2331 110),Z3878⟩,⟨⟨(R u68 Z380 68),Z7014,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1576 32),(R Z7493 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2734,Z4232⟩,⟨⟨Z747,Z7131,Z747,Z747⟩,⟨Z1871,(R Z7595 u83 83),Z1871,Z1871⟩,Z3032,Z4568⟩,⟨⟨(R Z1145 u85 85),(R Z7248 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2130,Z3339,Z5306⟩⟩,⟨⟨⟨(R u68 Z177 68),Z6932,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u96 Z1440 96),(R Z7414 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u110 Z2399 110),Z4012⟩,⟨⟨Z512,(R Z7055 u83 83),Z512,Z512⟩,⟨(R u32 Z1642 32),Z7522,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u55 Z2795 55),Z4342⟩,⟨⟨(R u2 Z897 2),(R Z7181 u74 74),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1931,(R Z7618 u83 83),Z1931,Z1931⟩,Z3087,Z4658⟩,⟨⟨(R u32 Z1209 32),(R Z7271 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2170,Z3465,(R Z6177 u74 74)⟩⟩,⟨⟨⟨Z247,Z6952,Z247,Z247⟩,⟨(R u21 Z1483 21),(R Z7443 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u113 Z2513 113),Z4094⟩,⟨⟨(R Z586 u4 4),Z7080,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u2 Z1730 2),Z7541,(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u113 Z2921 113),Z4430⟩,⟨⟨Z993,(R Z7200 u74 74),Z993,Z993⟩,⟨Z1977,(R Z7707 u89 89),Z1977,Z1977⟩,Z3156,Z4737⟩,⟨⟨(R u96 Z1247 96),Z7305,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2230,Z3620,(R Z6349 u83 83)⟩⟩,⟨⟨⟨Z309,(R Z6982 u89 89),Z309,Z309⟩,⟨(R u32 Z1532 32),Z7465,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4158⟩,⟨⟨Z666,(R Z7099 u83 83),Z666,Z666⟩,⟨Z1813,Z7566,Z1813,Z1813⟩,Z2988,Z4508⟩,⟨⟨(R u21 Z1099 21),(R (R Z7219 u74 74) u83 83),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2035 48),Z7746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u55 Z3222 55),Z5001⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7324 u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u48 Z2261 48),Z3761,(R Z6529 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6907 u74 74),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7400 u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2341,Z3885⟩,⟨⟨(R u65 Z443 65),(R Z7037 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1581 32),(R Z7498 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2754,Z4260⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7144,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7599 u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3049,Z4594⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7252 u74 74),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,Z2135,Z3432,Z5537⟩⟩,⟨⟨⟨(R u68 Z187 68),Z6937,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1451 96),(R Z7418 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2405 48),Z4028⟩,⟨⟨Z531,Z7060,Z531,Z531⟩,⟨(R u96 Z1648 96),Z7526,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z4362⟩,⟨⟨(R Z931 u114 114),(R Z7186 u74 74),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1948 u46 46),(R Z7626 u83 83),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3105,Z4674⟩,⟨⟨(R u32 Z1218 32),(R Z7280 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2191,Z3531,(R Z6221 u74 74)⟩⟩,⟨⟨⟨(R u2 Z265 2),Z6957,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1489,Z7448,Z1489,Z1489⟩,(R u113 Z2517 113),Z4114⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z7085,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7547,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u113 Z2933 113),Z4446⟩,⟨⟨(R Z1015 u4 4),(R Z7205 u74 74),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1990,(R Z7713 u89 89),Z1990,Z1990⟩,Z3167,Z4909⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7310,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2237 u108 108) u111 111),Z3672,Z6365⟩⟩,⟨⟨⟨Z330,(R Z6989 u89 89),Z330,Z330⟩,⟨(R u96 Z1546 96),Z7471,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2672,Z4170⟩,⟨⟨Z670,(R Z7104 u83 83),Z670,Z670⟩,⟨Z1818,(R (R Z7581 u83 83) u89 89),Z1818,Z1818⟩,(R Z2997 u114 114),Z4524⟩,⟨⟨(R u21 Z1105 21),(R (R Z7224 u74 74) u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2045 48),Z7752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3250,Z5147⟩,⟨⟨Z1360,(R Z7329 u83 83),Z1360,Z1360⟩,Z2310,Z3827,Z6641⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6911 u74 74),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1418 32),Z7404,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 (R u110 Z2377 110) 112),Z3980⟩,⟨⟨(R u2 Z470 2),(R (R Z7042 u74 74) u89 89),(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1601 96),(R Z7513 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4286⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7172,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1911,(R Z7604 u83 83),Z1911,Z1911⟩,Z3054,Z4610⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z7257 u74 74),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,Z2140,Z3437,Z5733⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z6941,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1458 96),(R Z7434 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2409 48),Z4044⟩,⟨⟨Z539,(R Z7069 u83 83),Z539,Z539⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7531,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u55 Z2841 55),Z4386⟩,⟨⟨Z941,(R (R Z7191 u74 74) u89 89),Z941,Z941⟩,⟨Z1957,(R Z7690 u89 89),Z1957,Z1957⟩,Z3121,Z4698⟩,⟨⟨(R u96 Z1232 96),(R Z7291 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2203,Z3572,Z6295⟩⟩,⟨⟨⟨Z289,(R Z6962 u83 83),Z289,Z289⟩,⟨(R (R Z1514 u85 85) u89 89),Z7453,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2604 113),Z4134⟩,⟨⟨Z628,Z7089,Z628,Z628⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7552,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2959,Z4462⟩,⟨⟨(R u68 Z1031 68),(R Z7209 u74 74),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u55 Z1994 55),(R Z7724 u89 89),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R Z3184 u46 46),Z4929⟩,⟨⟨Z1313,Z7314,Z1313,Z1313⟩,(R u48 Z2247 48),Z3722,(R Z6411 u83 83)⟩⟩,⟨⟨⟨Z341,Z6995,Z341,Z341⟩,⟨(R u96 Z1557 96),Z7478,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2676 u114 114),Z4184⟩,⟨⟨(R Z695 u46 46),(R Z7120 u89 89),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1840 u4 4),(R (R Z7586 u83 83) u89 89),(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z3009,Z4534⟩,⟨⟨Z1137,(R (R Z7239 u74 74) u89 89),Z1137,Z1137⟩,⟨Z2083,Z7760,Z2083,Z2083⟩,(R u48 (R u32 Z3274 32) 48),Z5247⟩,⟨⟨Z1369,(R Z7347 u89 89),Z1369,Z1369⟩,Z2315,Z3860,(R Z6888 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6896,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1374,Z7356,Z1374,Z1374⟩,(R u110 Z2328 110),Z3875⟩,⟨⟨(R Z374 u4 4),Z7004,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1573 32),(R (R Z7490 u83 83) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2713 113),Z4212⟩,⟨⟨Z724,(R Z7127 u89 89),Z724,Z724⟩,⟨(R u68 Z1854 68),(R Z7591 u83 83),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4554⟩,⟨⟨(R Z1142 u85 85),(R (R Z7245 u74 74) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7816,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3333,Z5263⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6918,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1426 32),Z7410,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 (R u110 Z2388 110) 112),Z4004⟩,⟨⟨(R u2 Z477 2),(R Z7052 u74 74),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1607 96),(R Z7519 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2783 u114 114),Z4318⟩,⟨⟨Z883,(R Z7178 u74 74),Z883,Z883⟩,⟨Z1924,(R Z7615 u83 83),Z1924,Z1924⟩,Z3078,Z4642⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7267 u74 74),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R Z2162 u46 46),Z3455,(R Z6051 u83 83)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6949,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1478,(R Z7439 u89 89),Z1478,Z1478⟩,(R u48 (R Z2471 u46 46) 48),Z4082⟩,⟨⟨Z551,Z7075,Z551,Z551⟩,⟨Z1723,Z7537,Z1723,Z1723⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4416⟩,⟨⟨Z989,(R Z7196 u74 74),Z989,Z989⟩,⟨(R u110 Z1968 110),(R Z7698 u89 89),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3153,Z4730⟩,⟨⟨(R u96 Z1242 96),Z7297,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2214,Z3617,Z6321⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6968 u83 83),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1522 32),Z7461,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2648,Z4150⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z7096 u83 83) u89 89),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1797,Z7559,Z1797,Z1797⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4492⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R Z7216 u74 74) u83 83) u89 89),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z7741,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,(R u110 Z3203 110),Z4992⟩,⟨⟨Z1327,(R (R Z7321 u83 83) u89 89),Z1327,Z1327⟩,(R u48 Z2255 48),Z3758,(R Z6505 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6903 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1380,Z7364,Z1380,Z1380⟩,Z2338,Z3879⟩,⟨⟨Z382,Z7017,Z382,Z382⟩,⟨(R u32 Z1578 32),(R Z7494 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2748,Z4234⟩,⟨⟨Z749,Z7132,Z749,Z749⟩,⟨Z1873,(R Z7596 u83 83),Z1873,Z1873⟩,Z3035,Z4578⟩,⟨⟨(R Z1146 u85 85),(R Z7249 u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2131,Z3393,Z5423⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z6933 u83 83),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1444 96),(R Z7415 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2402 48),Z4014⟩,⟨⟨Z518,(R Z7057 u89 89),Z518,Z518⟩,⟨(R u96 Z1643 96),Z7523,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u55 Z2797 55),Z4350⟩,⟨⟨(R u2 Z900 2),(R Z7182 u74 74),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1934,(R Z7620 u83 83),Z1934,Z1934⟩,(R (R Z3101 u108 108) u128 128),Z4662⟩,⟨⟨(R u32 Z1210 32),(R Z7272 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u110 Z2179 110),Z3467,(R Z6179 u74 74)⟩⟩,⟨⟨⟨Z261,Z6953,Z261,Z261⟩,⟨(R u21 Z1484 21),Z7445,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u113 Z2514 113),Z4100⟩,⟨⟨Z588,Z7081,Z588,Z588⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7543,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u113 Z2924 113),Z4434⟩,⟨⟨Z996,(R Z7201 u74 74),Z996,Z996⟩,⟨(R u55 Z1980 55),(R Z7709 u89 89),(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3157,Z4743⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z7306,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,Z2231,Z3654,(R Z6351 u83 83)⟩⟩,⟨⟨⟨Z310,(R Z6984 u89 89),Z310,Z310⟩,⟨(R u32 Z1533 32),Z7466,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4162⟩,⟨⟨Z667,(R Z7100 u83 83),Z667,Z667⟩,⟨Z1814,(R (R Z7578 u83 83) u89 89),Z1814,Z1814⟩,(R Z2993 u114 114),Z4516⟩,⟨⟨(R u21 Z1101 21),(R (R Z7220 u74 74) u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2038 48),Z7747,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u55 Z3225 55),Z5061⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7325 u83 83),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2295,Z3762,Z6541⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6908 u74 74),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7401,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R Z2347 u111 111),Z3886⟩,⟨⟨(R u65 Z447 65),(R Z7038 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1582 32),(R Z7499 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4262⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7150,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7600 u83 83),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3050,Z4600⟩,⟨⟨(R u21 Z1159 21),(R Z7254 u74 74),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2136,Z3433,Z5633⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z6938,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1452 96),(R Z7420 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2406 48),Z4030⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z7066,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1649 96),Z7528,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z4366⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7187 u74 74),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1950 u46 46),(R Z7631 u83 83),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3108,Z4686⟩,⟨⟨(R u32 Z1219 32),(R Z7284 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2192,Z3563,(R Z6223 u74 74)⟩⟩,⟨⟨⟨Z267,Z6958,Z267,Z267⟩,⟨Z1502,Z7450,Z1502,Z1502⟩,(R u113 Z2519 113),Z4116⟩,⟨⟨Z618,Z7086,Z618,Z618⟩,⟨(R (R Z1763 u66 66) u114 114),Z7549,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u113 Z2936 113),Z4450⟩,⟨⟨(R u68 Z1027 68),(R Z7206 u74 74),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u55 Z1991 55),(R Z7715 u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R Z3179 u46 46),Z4923⟩,⟨⟨Z1307,Z7311,Z1307,Z1307⟩,(R (R Z2238 u108 108) u111 111),Z3675,Z6367⟩⟩,⟨⟨⟨Z333,(R Z6991 u89 89),Z333,Z333⟩,⟨(R u96 Z1547 96),Z7473,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2673,Z4174⟩,⟨⟨Z676,(R Z7105 u83 83),Z676,Z676⟩,⟨Z1821,(R (R Z7582 u83 83) u89 89),Z1821,Z1821⟩,Z2999,Z4526⟩,⟨⟨Z1114,(R (R Z7225 u74 74) u83 83),Z1114,Z1114⟩,⟨(R u48 Z2047 48),Z7753,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3260 u111 111) u128 128),Z5186⟩,⟨⟨Z1362,(R Z7330 u83 83),Z1362,Z1362⟩,Z2312,Z3829,Z6709⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6912 u74 74),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1419 32),Z7405,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 (R u110 Z2378 110) 112),Z3984⟩,⟨⟨Z471,(R Z7043 u74 74),Z471,Z471⟩,⟨(R u96 Z1602 96),(R Z7514 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2775,Z4294⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7173 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1919,(R Z7605 u83 83),Z1919,Z1919⟩,Z3060,Z4614⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z7258 u74 74),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,Z2144,Z3439,Z5745⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z6943,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1466,(R Z7435 u89 89),Z1466,Z1466⟩,(R u48 Z2410 48),Z4050⟩,⟨⟨Z542,(R Z7071 u89 89),Z542,Z542⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u55 Z2843 55),Z4392⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z7192 u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u110 Z1958 110),(R Z7692 u89 89),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z4702⟩,⟨⟨(R u96 Z1235 96),(R Z7292 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2204,Z3589,(R Z6307 u89 89)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6963 u83 83),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7455,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2615 113),Z4138⟩,⟨⟨Z634,Z7090,Z634,Z634⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7554,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2962,Z4466⟩,⟨⟨(R Z1037 u83 83),(R Z7210 u74 74),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u55 Z1996 55),(R Z7726 u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3189,Z4935⟩,⟨⟨Z1314,Z7315,Z1314,Z1314⟩,(R u48 Z2248 48),Z3724,(R Z6413 u83 83)⟩⟩,⟨⟨⟨Z347,Z6996,Z347,Z347⟩,⟨(R u96 Z1558 96),Z7480,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2677 u114 114),Z4186⟩,⟨⟨(R Z697 u46 46),(R Z7121 u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1843 u4 4),(R (R Z7587 u83 83) u89 89),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z3018,Z4542⟩,⟨⟨Z1138,(R (R Z7240 u74 74) u89 89),Z1138,Z1138⟩,⟨Z2084,Z7767,Z2084,Z2084⟩,(R u48 (R u32 Z3280 32) 48),Z5248⟩,⟨⟨Z1370,(R Z7352 u89 89),Z1370,Z1370⟩,(R Z2316 u46 46),Z3861,(R Z6890 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24092 ok24092)
