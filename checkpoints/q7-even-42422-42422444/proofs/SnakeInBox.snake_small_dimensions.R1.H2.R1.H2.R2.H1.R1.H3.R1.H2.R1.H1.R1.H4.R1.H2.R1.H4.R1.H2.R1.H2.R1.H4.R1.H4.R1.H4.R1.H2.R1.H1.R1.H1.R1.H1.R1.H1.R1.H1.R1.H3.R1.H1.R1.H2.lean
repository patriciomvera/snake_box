import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38949 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391789) (lf 16509747220) (lf 286731)) (node (lf 1433647) (lf 927851479636181059) (lf 9076843034835289964626) (lf 1433647)) (node (lf 14698537165) (lf 9298086853637220974644) (lf 14698537165) (lf 14698537165)) (node (lf 1621361843598065704) (lf 135250735710316) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 11745353871) (lf 3318163) (lf 9224263832052555104278) (lf 11745353871)) (node (lf 846777897163571364) (lf 6346382606463792283672) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522266157846519874) (lf 9372081013107238862932) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16577880275) (lf 16509894774) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673631771) (lf 711647908310794256) (lf 11006738468) (lf 32437673631771)) (node (lf 138001260109979) (lf 9371864809538799108124) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901719) (lf 1157540562485264398) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 9529622542) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319057) (lf 1116985074618007587) (lf 137450899849266) (lf 1319057)) (node (lf 2105533) (lf 9298059825442386935848) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 13154656324) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 9076680867865308987406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490069641) (lf 3391803) (lf 1108000964973576212) (lf 13490069641)) (node (lf 3288719405) (lf 963886874261880867) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 9371873831031705026614) (lf 13758931085) (lf 13758931085)) (node (lf 7449976939) (lf 882783601417551886) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 3506539) (lf 8781397861293667696666) (lf 114908697059465)) (node (lf 101717107957911) (lf 9371765728147973521432) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 17248092180) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 115457848606802) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073901723) (lf 927825091357073432) (lf 7748524313849688014884) (lf 120409073901723)) (node (lf 12685107381) (lf 6862963501421172195358) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 141301337702420) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 7748308128972945932302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125356406538405) (lf 1080958476085649452) (lf 127557442535506) (lf 125356406538405)) (node (lf 1459212463857246274) (lf 7379508371979579588652) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070879) (lf 15972966510) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 9224416950041839468558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42334217707533) (lf 3342661) (lf 738672809508896790) (lf 42334217707533)) (node (lf 11879653521) (lf 1117024657037197379) (lf 11879653521) (lf 11879653521)) (node (lf 16040714439) (lf 9298122885732774887482) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 135249057988628) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 3178869) (lf 9076599809669085937690) (lf 30238650343447)) (node (lf 8120639543) (lf 7895918118056491204636) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 141303217193070) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371592886) (lf 6567716507153875517452) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121506572230797) (lf 1080949679992627228) (lf 130853024677926) (lf 121506572230797)) (node (lf 4228309023) (lf 8043600158137004769310) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 141297311449110) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 7305649321597894688782) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128487) (lf 1116988373153112110) (lf 135255903092846) (lf 57727649128487)) (node (lf 118211393167559) (lf 9371864818334892130348) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1157560356110778418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195163) (lf 82470620020756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 25840603766799) (lf 3162451) (lf 130851950936086) (lf 25840603766799)) (node (lf 133053390700723) (lf 6862900443329807499280) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 9298276015816687157320) (lf 7583965201) (lf 7583965201)) (node (lf 131957436039342) (lf 801730902752641060) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782210711) (lf 3187075) (lf 1125984577426128922) (lf 118209782210711)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 141296640294924) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153058409375531192) (lf 9396125708) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664369572614550798358) (lf 954849988058570782) (lf 9224317884044176670758) (lf 86441664369572614550798358)) (node (lf 516157) (lf 8043744273325080887326) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 1157522971775352868) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 115458251046926) (lf 1056881) (lf 1056881))) (node (node (lf 8560081976655523119240) (lf 1116992771199623222) (lf 1107993268392394820) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 9298077843139431333934) (lf 110514274869385) (lf 110514274869385)) (node (lf 876611) (lf 1157560357452955718) (lf 876611) (lf 876611)) (node (lf 3178789) (lf 90167738400788) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1237129) (lf 3457327) (lf 97863783038996) (lf 1237129)) (node (lf 91277957943850287122137102) (lf 1080976068271767587) (lf 1126015363751706706) (lf 91277957943850287122137102)) (node (lf 1786060) (lf 9298122882434240004148) (lf 1786060) (lf 1786060)) (node (lf 136904835899593) (lf 1126030759531855982) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837191354318991) (lf 3473761) (lf 9224317875248083648534) (lf 927837191354318991)) (node (lf 103366442524836) (lf 9297861658262689251352) (lf 103366442524836) (lf 103366442524836)) (node (lf 133055269994707) (lf 9298276023513268551766) (lf 133055269994707) (lf 133055269994707)) (node (lf 16309182643) (lf 1071954576976756786) (lf 16309182643) (lf 16309182643))) (node (node (lf 50031738724379) (lf 783705504496336912) (lf 137449960325156) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 9298122869240100470812) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 78073983500302) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 945833992576466958) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1351717) (lf 810742495423397932) (lf 13154222148) (lf 1351717)) (node (lf 1450145) (lf 8855401018067335692328) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 13288611910) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 891790798793261070) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 135247850012692) (lf 92919001391241)) (node (lf 3288702993) (lf 1144030862041055299) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989720716) (lf 9372062982216054931510) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930667) (lf 78074453262350) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 97866870046746) (lf 7674638256168252850316)) (node (lf 135802505322675) (lf 9372026936926361485336) (lf 135802505322675) (lf 135802505322675)) (node (lf 120960776315090) (lf 1114145) (lf 120960776315090) (lf 120960776315090)) (node (lf 1684415537855774774) (lf 1071984263790706792) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119859250954395) (lf 1143997876692082712) (lf 945846089486581796) (lf 119859250954395)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978131) (lf 135250735710228) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946108) (lf 9076473702282449567758) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1324083581899038754) (lf 1135001672419401772) (lf 135254024044626) (lf 1324083581899038754)) (node (lf 1026937276964864197) (lf 7896017206044386557996) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587343) (lf 2105460) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 1125977980356362254) (lf 3326229) (lf 3326229)))) (node (node (node (lf 95118293082253) (lf 3260743) (lf 91269531746326) (lf 95118293082253)) (node (lf 1466419) (lf 1144046255204073539) (lf 1466419) (lf 1466419)) (node (lf 16040714383) (lf 9371927876426256826426) (lf 16040714383) (lf 16040714383)) (node (lf 62129856700463) (lf 882787999464062998) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252030385236410391) (lf 3211639) (lf 8781532969282489057306) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9297870667660967264284) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 76974471151628) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393817) (lf 7748326142271943819276) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615939724) (lf 1144000075715338268) (lf 7231925408891845099558) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7600896314765679738910) (lf 8523341855) (lf 8523341855)) (node (lf 14967070931) (lf 1157516374034399258) (lf 14967070931) (lf 14967070931)) (node (lf 140204578824383) (lf 9224110705267177717774) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318121824421) (lf 837768491234181172) (lf 137455463252086) (lf 97318121824421)) (node (lf 117661570236615) (lf 8855419034664868462636) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 141300398456900) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 10334978068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43432789794827) (lf 3293523) (lf 7305712376390724501526) (lf 43432789794827)) (node (lf 29140480991253) (lf 8043492064049366286352) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 9372062994310682837068) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 801732002264268838) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301653) (lf 3391869) (lf 6567788577942053109796) (lf 31337759301653)) (node (lf 67624059232283) (lf 7896026204447548293148) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164759) (lf 88520215658510) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979451) (lf 137448349712396) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191075032088930599054) (lf 1080950779504255006) (lf 9076870032243798425638) (lf 8191075032088930599054)) (node (lf 466993) (lf 9371927861033094037534) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 1157560355171254308) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 9530408974) (lf 2105585) (lf 2105585))) (node (node (lf 1417261) (lf 900822184887869498) (lf 945864780647383110) (lf 1417261)) (node (lf 128107132035269) (lf 9298140893534214635566) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 141301337981010) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 891803990382395412) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1368207) (lf 3277107) (lf 1044943972181000212) (lf 1368207)) (node (lf 131404458745999) (lf 1135019264605519939) (lf 1126015363751772242) (lf 131404458745999)) (node (lf 44535388872717) (lf 7896044233139708969014) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 639588122027474956) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035244966473436872716) (lf 3162467) (lf 6125057707475405668378) (lf 10035244966473436872716)) (node (lf 34638307680295) (lf 7895918115857467949080) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 9298276025712291807322) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 945863683014803524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738707979) (lf 954842291477438480) (lf 8560090981101837107236) (lf 50031738707979)) (node (lf 4094124085) (lf 9298140883638609985564) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1125988427059118094) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 78073110364174) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447600162) (lf 918828887084392492) (lf 137452107808836) (lf 1315079681447600162)) (node (lf 565315) (lf 9372026945722454507560) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 17248698450) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8560235084195285319694) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294652559497) (lf 3506497) (lf 7231817313704694988822) (lf 900812294652559497)) (node (lf 7583703057) (lf 1117010363385823299) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 8043699252721969889338) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930637) (lf 90169080578068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 3285391) (lf 127553684439066) (lf 46731190542357)) (node (lf 135801968320663) (lf 6420178592157042720796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 97867340513330) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 7748272099076415275020) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 783712101566103580) (lf 9076870031144286797860) (lf 33537051025429)) (node (lf 16980091053) (lf 9371729702649489375262) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 17248206870) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243729007) (lf 7305604285601620901902) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11745435815) (lf 900815587817930787) (lf 15570206824) (lf 11745435815)) (node (lf 125358554316997) (lf 9297969755648862617644) (lf 125358554316997) (lf 125358554316997)) (node (lf 778333) (lf 16778215457) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 1125977980356427790) (lf 3293463) (lf 3293463)))) (node (node (node (lf 94568470151309) (lf 3457353) (lf 747680009300525078) (lf 94568470151309)) (node (lf 1378133375436873762) (lf 1144052852273938467) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 9371864833728054919240) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 10335879194) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10256777044239291973655) (lf 3342711) (lf 891797395863027738) (lf 10256777044239291973655)) (node (lf 12416639145) (lf 6641602571436743295004) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 10805673996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 738667312487628812) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870935) (lf 783713201077731358) (lf 7305793449980110340134) (lf 34636696870935)) (node (lf 17114325179) (lf 8855274911780210950174) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 891801247240732698) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099734106302) (lf 747675610717143054) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447402121) (lf 1116991671687872547) (lf 9224317890641246437426) (lf 128104447402121)) (node (lf 57729259987013) (lf 9298276000423524368428) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 1157540566243360838) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 84669643309076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9961593105863934074890) (lf 3359063) (lf 801723204829069334) (lf 9961593105863934074890)) (node (lf 64325255864357) (lf 7896026197850478526480) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 9298239990318203011150) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 11946491954) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774806) (lf 3539325) (lf 747687705881919524) (lf 10330573028833030774806)) (node (lf 67623924949019) (lf 7896044218846057807900) (lf 67623924949019) (lf 67623924949019)) (node (lf 8191327264458147414166) (lf 9529729038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 891789699281633292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1318945) (lf 1134993975838007326) (lf 107764085456946) (lf 1318945)) (node (lf 1564861) (lf 6641602578033813061672) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 891803996489564198) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 801718806245687310) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307602444) (lf 963872580610580538) (lf 1044943972986585158) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 7822239241346715402292) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 141302814310504) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 11945787412) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1630375) (lf 3424565) (lf 1107994367903711252) (lf 1630375)) (node (lf 1071961176731410574) (lf 1117005965339246659) (lf 9224480053213180903534) (lf 1071961176731410574)) (node (lf 12249124504285802504204) (lf 9297996782744185028662) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1080992018976014504) (lf 1107962483274858508) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10035389090458612408332) (lf 3309923) (lf 91269800181786) (lf 10035389090458612408332)) (node (lf 65424633159703) (lf 9371729699350954491928) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 9372081032898448162936) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955171892) (lf 945864782526431302) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426501148682) (lf 1143993478645571600) (lf 9076599815166644076580) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 6862945487022662680606) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 1318932) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366109) (lf 82472901722126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229502117) (lf 963864884028997667) (lf 130855172161606) (lf 125906229502117)) (node (lf 46734412161093) (lf 8855220876281263800364) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 1319020) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 9076743918260092289038) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155085) (lf 3195205) (lf 9224065673668950442006) (lf 1155085)) (node (lf 16174686383) (lf 1080983764853276739) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 8855364999165921312826) (lf 14027448519) (lf 14027448519)) (node (lf 13429788193594314408012) (lf 107761266884628) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1243039678521868309) (lf 3457393) (lf 135250265948186) (lf 1243039678521868309)) (node (lf 9076626847213796245654) (lf 7379409283991684235292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 115459526557778) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 945832893064839180) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85835946946058649289785356) (lf 927827290380328988) (lf 108862791794726) (lf 85835946946058649289785356)) (node (lf 4228341807) (lf 8043591150937750011934) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955625000986) (lf 1157540563022135318) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 115457138711704186634747966) (lf 9224065669270903930894) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1384489) (lf 927837185984978990) (lf 950380) (lf 1384489)) (node (lf 12027664488512367419458) (lf 8043618180232095678508) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761945) (lf 1157532868319674418) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 10066509844) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918828892453732493) (lf 3457357) (lf 108861718052886) (lf 918828892453732493)) (node (lf 102266796671155) (lf 5829873768000938803216) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 8855401035659521736776) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 945840593270620186) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282175639) (lf 3449251) (lf 9224263834251578359834) (lf 12282175639)) (node (lf 12416622745) (lf 9297933718055750565916) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 891801246301208588) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 107761535320076) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 52231030431771) (lf 900806791724818462) (lf 945847188461338662) (lf 52231030431771)) (node (lf 12819226783) (lf 8043681222930297585694) (lf 12819226783) (lf 12819226783)) (node (lf 16846119067) (lf 1157562553523453978) (lf 16846119067) (lf 16846119067)) (node (lf 2105473) (lf 9224119712466432475150) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160357) (lf 954863182198259747) (lf 891820486144081988) (lf 128105521160357)) (node (lf 12101532535098593321028) (lf 8043618181331607306286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777825) (lf 108862456561734) (lf 1777825) (lf 1777825)) (node (lf 3440927) (lf 801730896981164052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13892722831) (lf 3359067) (lf 8560181045397803286550) (lf 13892722831)) (node (lf 93091568025198314593222676) (lf 7896134284241535614992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 9298122900026426048596) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 15570370664) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 972878685320454294) (lf 3441023) (lf 107763145932836) (lf 972878685320454294)) (node (lf 103916399648923) (lf 9297996768450533867548) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 801718802353233934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946297033705294348346) (lf 9224263826554996965388) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 270353) (lf 774711499381112872) (lf 11946262578) (lf 270353)) (node (lf 2105535) (lf 9371765736944066543656) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157560355305472038) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 8560172033800502018062) (lf 3285391) (lf 3285391))) (node (node (lf 96768634421388) (lf 1116994970222878778) (lf 1126008766681940038) (lf 96768634421388)) (node (lf 8560226109437932765320) (lf 9298077846437966217268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1126027460996972648) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424553) (lf 15570108436) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 548875) (lf 3457325) (lf 16778215444) (lf 548875)) (node (lf 26941189316623) (lf 1080973869248479299) (lf 9224416987425234813010) (lf 26941189316623)) (node (lf 14631420108) (lf 9150539922645040398388) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803301) (lf 137449758998636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892837519) (lf 3375457) (lf 8560235088593331830806) (lf 13892837519)) (node (lf 103366442524850) (lf 6862891440528599253016) (lf 103366442524850) (lf 103366442524850)) (node (lf 120410953392339) (lf 9150666042126304673878) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 16778330234) (lf 16577880243) (lf 16577880243))) (node (node (lf 50029859676187) (lf 711647910458277904) (lf 130852890460196) (lf 50029859676187)) (node (lf 855787295844221082) (lf 8043708243428550230044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401625) (lf 1157552657113350158) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857179) (lf 801718802353127438) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 303139) (lf 1116985074618228776) (lf 108864805060676) (lf 303139)) (node (lf 1515697) (lf 9371846801737359360040) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 17248583748) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 9224254820455253835790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342651529) (lf 3506491) (lf 1126027458379579412) (lf 11342651529)) (node (lf 3288719401) (lf 1080980466318344227) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 9371900852629469298742) (lf 14832738445) (lf 14832738445)) (node (lf 8255283307) (lf 891790800672309262) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316510998665) (lf 3178861) (lf 747682208323780634) (lf 97316510998665)) (node (lf 135802102669491) (lf 8043618169236979400728) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785989) (lf 88520753479702) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 1071972169162801234) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102265185861787) (lf 954846689523687448) (lf 8560181053094384680996) (lf 102265185861787)) (node (lf 12685107373) (lf 7527046288075924013086) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 10805411860) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 8559964868217642598414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125356406571173) (lf 1116987273641295907) (lf 14093746258) (lf 125356406571173)) (node (lf 117111747322053) (lf 7527082324569524437036) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 17248927854) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 1071934784022609934) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 8781388851895389683734) (lf 42334217805837)) (node (lf 16174686377) (lf 1135039055815114787) (lf 16174686377) (lf 16174686377)) (node (lf 13893165199) (lf 8855419042361449857082) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574827) (lf 693636815114158102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47830836387863) (lf 3277173) (lf 9224173762259030786074) (lf 47830836387863)) (node (lf 3825639465) (lf 8043492070646436053020) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 17248092276) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280234678) (lf 7305586270103599759372) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 846764701413228684) (lf 1116978477548199964) (lf 11141021734) (lf 846764701413228684)) (node (lf 8523341879) (lf 9371765731446508404766) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439131) (lf 1107974029086474262) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889951) (lf 738668411462385678) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10920724719606218145828) (lf 1135002771931029550) (lf 137454926381166) (lf 10920724719606218145828)) (node (lf 13893181639) (lf 8043708252224643252268) (lf 13893181639) (lf 13893181639)) (node (lf 1827037) (lf 1157540566109143108) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 82471156891668) (lf 3244315) (lf 3244315)))) (node (node (node (lf 43432789811215) (lf 3195219) (lf 10067279894) (lf 43432789811215)) (node (lf 1482805) (lf 7526983229984559317008) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9372081006510169096264) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788145326) (lf 945846090828759076) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14429905047) (lf 3219847) (lf 1071941381495046170) (lf 14429905047)) (node (lf 1531963) (lf 7822230220953321111580) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 88520082227212) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 130851279847436) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 954849988058832926) (lf 1071947978162143270) (lf 86441664369572614550798350)) (node (lf 516153) (lf 8855419026968287068190) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 891802896977936420) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 127552879132686) (lf 2105599) (lf 2105599))) (node (node (lf 8560118005452542083208) (lf 1135007169977540662) (lf 1071964471239229508) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 9371864819434403758126) (lf 128107132035271) (lf 128107132035271)) (node (lf 194620672196642) (lf 1157562556476244038) (lf 194620672196642) (lf 194620672196642)) (node (lf 3195173) (lf 1107975676205760532) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1368201) (lf 3506479) (lf 945863679390810132) (lf 1368201)) (node (lf 97318524477583) (lf 1080976068271767619) (lf 1071972167820623954) (lf 97318524477583)) (node (lf 1786062) (lf 9298239976024551850036) (lf 1786062) (lf 1786062)) (node (lf 136904835899561) (lf 1157562559160598638) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3490145) (lf 9224416954439885979670) (lf 1187857)) (node (lf 1499191) (lf 9371648634557661675544) (lf 1499191) (lf 1499191)) (node (lf 133055538430163) (lf 9372081014206750490710) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727597867093) (lf 97865662627890) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673615371) (lf 837748700024881168) (lf 7231925407792333471780) (lf 32437673615371)) (node (lf 1126003273486450842) (lf 9371909845535072895004) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901705) (lf 1157555955648282638) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 1044913185855012878) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29140078370853) (lf 837764093187670060) (lf 130855037943876) (lf 29140078370853)) (node (lf 2105521) (lf 9150548923247225389096) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 17248600134) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 891790799330131982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 6125012669280108625942) (lf 110511187435657)) (node (lf 7583703085) (lf 1080981565829988387) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 1071934785767456782) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 107762474844186) (lf 7674638256168252850312)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 118761551708356) (lf 1319048) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204444672243) (lf 6051171644292049518604) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119859250970779) (lf 711654505380560924) (lf 1071946878650515492) (lf 119859250970779)) (node (lf 12685058205) (lf 6862972508620426952734) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 1157516373765963798) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606779068) (lf 9224047654872394416142) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1324087979945549858) (lf 1144008871808360492) (lf 137453047332946) (lf 1324087979945549858)) (node (lf 116561924391109) (lf 8043591158634331406380) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 16510099574) (lf 14966972575) (lf 14966972575)) (node (lf 3162391) (lf 1071934784425279502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112710479126669) (lf 3293511) (lf 7231871356900223533078) (lf 112710479126669)) (node (lf 32439284441139) (lf 1135043453861691427) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 9298239979323086733370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 945838394247364630) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252047977422454807) (lf 3252619) (lf 882790197145141274) (lf 1252047977422454807)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151174) (lf 725162012774154252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393785) (lf 9224065668171392303116) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990895282853224588) (lf 756691601501478942) (lf 8560090982201348735014) (lf 990895282853224588)) (node (lf 12819325111) (lf 7822257243650597011486) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 10335035418) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204310388959) (lf 91268994875406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101716168335525) (lf 918833285130903604) (lf 7305793456577180106802) (lf 101716168335525)) (node (lf 1646665) (lf 9298140892434703007788) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1157560357318737988) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 882790193923571732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863536651) (lf 3342675) (lf 8560090973405255712790) (lf 43433863536651)) (node (lf 64324987412517) (lf 6641602564839673528336) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 9372081008709192351820) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991999184944) (lf 882796795557085222) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 48932092846101) (lf 3416479) (lf 7231871364596804927524) (lf 48932092846101)) (node (lf 34638576115739) (lf 8043600157037493141532) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 1157507577135939598) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002875) (lf 7305712370893166362636) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8191210140627843104918) (lf 1116979577059827742) (lf 9224443984833743274022) (lf 8191210140627843104918)) (node (lf 1056825) (lf 9298239963929923944478) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 11141390374) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371))) (node (node (lf 59926403915789) (lf 918836583665786938) (lf 8781596043866528170054) (lf 59926403915789)) (node (lf 114912455598217) (lf 9298239972726016966702) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1108000967859552338) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 945847186716147732) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1630351) (lf 3309875) (lf 108858899480596) (lf 1630351)) (node (lf 855780697969049742) (lf 963883575726948419) (lf 9224480037820018114642) (lf 855780697969049742)) (node (lf 59929625468997) (lf 8043618185729653817398) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835670185) (lf 9396355084) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389081661512728588) (lf 3195235) (lf 90170288537626) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 8043492068447412797464) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 9298276037806919712880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407239156768852) (lf 1071964472581406788) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404224882845128286218) (lf 1080943082922860560) (lf 801730900873592868) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 9371927859933582409756) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 141297310679060) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 1107963581577723918) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99517413531813) (lf 927836086473351212) (lf 115462009143366) (lf 99517413531813)) (node (lf 581699) (lf 9372062974519473537064) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 15570575464) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 945833994321805326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006739467) (lf 3522881) (lf 693636813235109910) (lf 1006739467)) (node (lf 11879702701) (lf 1135024762163740707) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 8855355991966666555450) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 91268592222228) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 3309935) (lf 10335649818) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 6641539521041959993372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254355) (lf 141299190661170) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775308983) (lf 693631310173995020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 819740898585133084) (lf 9224443983734231646244) (lf 51129237069845)) (node (lf 16980091037) (lf 6862999530218191224862) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 1157522970835828758) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663455) (lf 7748326143371455447054) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12282306727) (lf 900815587818102830) (lf 135255500439656) (lf 12282306727)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 16778535034) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 9224480000436622770190) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112160656195725) (lf 3490121) (lf 9224119716864478986262) (lf 112160656195725)) (node (lf 102816619602099) (lf 1144052852273938499) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 8855392028460266979400) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 801725405194502170) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1252047979033116695) (lf 3375481) (lf 8781541976481743814682) (lf 1252047979033116695)) (node (lf 12416639129) (lf 6862963500321660567580) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 17248124940) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 91268860657676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 819741997224189982) (lf 891803992932794406) (lf 52228882915351)) (node (lf 12819292335) (lf 9150422816960100646942) (lf 12819292335) (lf 12819292335)) (node (lf 16846119123) (lf 891797397272313882) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099733975230) (lf 8781397854696597929998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 1135006070465912884) (lf 97864320385074) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 9372080991117006307372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810593) (lf 1044943976006484038) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 84670180179988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9961593105864873598986) (lf 3424599) (lf 9224173760060007530518) (lf 9961593105864873598986)) (node (lf 33538661720085) (lf 9371765723749927010320) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 9372026966613175435342) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 13154451524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028833030774804) (lf 3359103) (lf 9076545771971115532324) (lf 10330573028833030774804)) (node (lf 11584834534455804051482) (lf 8043618171436002656284) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 10805690382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 67627146502203) (lf 8781541968785162420236) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 270367) (lf 1144001175226703902) (lf 108863597101106) (lf 270367)) (node (lf 1564857) (lf 9150368779262130241576) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1157540564095877158) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 801718806782558222) (lf 3227907) (lf 3227907))) (node (node (lf 97318390243469) (lf 981886979388497978) (lf 9224416980828165046342) (lf 97318390243469)) (node (lf 128107668906121) (lf 9371765743541136310324) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 1157555961688080488) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 13153894420) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 891803995751956616) (lf 3359031) (lf 1126008766681628692) (lf 891803995751956616)) (node (lf 8781505959783715618958) (lf 1135020364117164099) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432133) (lf 9371783759039157452854) (lf 14027432133) (lf 14027432133)) (node (lf 1117020815994978472) (lf 78074452541454) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 79724190736521) (lf 3342691) (lf 6567788572444494970906) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 7822230218754297856024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 88520216551438) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 1044943974328762438) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 711652306357305368) (lf 7305793448880598712356) (lf 102815008792731)) (node (lf 4094009373) (lf 8043537107742221467678) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 2105364) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366077) (lf 6567716508253387145230) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98967590600869) (lf 963864884029186092) (lf 13288505414) (lf 98967590600869)) (node (lf 11953868503918762827842) (lf 9297942734051098345516) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070935) (lf 1056876) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 9224317870850037137422) (lf 3457297) (lf 3457297)))) (node (node (node (lf 15944059559947) (lf 3227973) (lf 6125057705276382412822) (lf 15944059559947)) (node (lf 11879686313) (lf 1117012562409111587) (lf 11879686313) (lf 11879686313)) (node (lf 16040730831) (lf 9298086856935755857978) (lf 16040730831) (lf 16040730831)) (node (lf 13429788193594314407980) (lf 108860778528788) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1243039680132481045) (lf 3482023) (lf 137449289236506) (lf 1243039680132481045)) (node (lf 9076653869361651826838) (lf 7526983236581629083676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 141301338144850) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050661371822294) (lf 1125976880844013580) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127663781805736280084) (lf 954848888547205148) (lf 115459861659686) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 9297969747952281223198) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 1157552657650221078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 6125057700878335901710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786663461) (lf 963865983540813870) (lf 16509747308) (lf 26940786663461)) (node (lf 1468216364308684866) (lf 8855274919476792344620) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 761937) (lf 891810593559330866) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 882787994900283412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171471) (lf 3539277) (lf 115458787917846) (lf 1171471)) (node (lf 1089973376620331187) (lf 6862891436130552741904) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448785) (lf 9150548940839411433544) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 84671523029018) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782161559) (lf 3473785) (lf 8560235090792355086362) (lf 118209782161559)) (node (lf 16711622837) (lf 6715398554930970476572) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 945844441829752844) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186360) (lf 108861046964236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 34636696838159) (lf 900806791725080606) (lf 8781596026274342125606) (lf 34636696838159)) (node (lf 17114325167) (lf 8043699237328807100446) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 11007172644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056895) (lf 97866064740366) (lf 1056895) (lf 1056895))) (node (node (lf 128104447385737) (lf 963870381587218467) (lf 9224263857341322543172) (lf 128104447385737)) (node (lf 114912455614661) (lf 8855274920576303972398) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 141300532609094) (lf 2105553) (lf 2105553)) (node (lf 3473695) (lf 882795691481792532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 96217938927759) (lf 3391835) (lf 891795196839772182) (lf 96217938927759)) (node (lf 101716973740197) (lf 9372026932528314974224) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470404365078758056002) (lf 9298239993616737894484) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731607728) (lf 1114220) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7969822190145161576584) (lf 3473791) (lf 108862657576996) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 9371783744745506291740) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 891801246435426318) (lf 1777753) (lf 1777753)) (node (lf 13946306040904549089338) (lf 675618010907705358) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1319071) (lf 900812289283219496) (lf 130853829984306) (lf 1319071)) (node (lf 1548473) (lf 8043618178033072422952) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 11945787425) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 882783599538503694) (lf 3293443) (lf 3293443))) (node (node (lf 103365905588364) (lf 1135009369000722467) (lf 1071965570750857286) (lf 103365905588364)) (node (lf 8560262138234951729288) (lf 9371864822732938641460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098120) (lf 1157562558757945448) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457321) (lf 884756) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 141841429446666) (lf 3359023) (lf 891810587452260372) (lf 141841429446666)) (node (lf 61026049777679) (lf 1117002666804314147) (lf 115456506429522) (lf 61026049777679)) (node (lf 14631420108) (lf 9298113875234985246772) (lf 14631420108) (lf 14631420108)) (node (lf 132506789388489) (lf 141303217029230) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892968591) (lf 3408225) (lf 945838392368316438) (lf 13892968591)) (node (lf 101167217918116) (lf 7895909108658213191704) (lf 101167217918116) (lf 101167217918116)) (node (lf 133605361361107) (lf 9298239994716249522262) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 945853787410153522) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437539397643) (lf 774698305241579536) (lf 11006804004) (lf 32437539397643)) (node (lf 1126004373065261234) (lf 8043735265026314502172) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385289) (lf 78072573599758) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 882783596853755918) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 319523) (lf 1134999473395925027) (lf 115461874925636) (lf 319523)) (node (lf 1515681) (lf 9371864816135868874792) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 13288128545) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7748524301755060109326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490135177) (lf 3522875) (lf 7785512980) (lf 13490135177)) (node (lf 3288719377) (lf 1117009263874179107) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 9372026953419035902006) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 945833996200853518) (lf 8255299691) (lf 8255299691))) (node (node (lf 114910844559501) (lf 3195245) (lf 9076545766473557393434) (lf 114910844559501)) (node (lf 105015642841255) (lf 9371864807339775852568) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 91270270746662) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923154006) (lf 115457848672338) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119857371906203) (lf 963853888912646168) (lf 891802893958037540) (lf 119857371906203)) (node (lf 12685107357) (lf 7895981169550786134046) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 17247862804) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067049149) (lf 675618016679084046) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1368103) (lf 1116987273641484332) (lf 130855977467986) (lf 1368103)) (node (lf 125907840344261) (lf 7600869300864496861228) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 950305) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 78073111085070) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887652997286160605194) (lf 3211591) (lf 9076536757075279380502) (lf 9887652997286160605194)) (node (lf 16174686353) (lf 1135039055815114819) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 9150566947541339553850) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574799) (lf 738672811387944982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447000599) (lf 3309941) (lf 7305793443383040573466) (lf 47832447000599)) (node (lf 3825639449) (lf 8855148809891132719132) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907527) (lf 137449759113338) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 675616917167456268) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1116978477548462108) (lf 135251071254566) (lf 990879889489084556)) (node (lf 4228243487) (lf 7379535385880762466334) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 1157560354231730198) (lf 16846135515) (lf 16846135515)) (node (lf 140204578889919) (lf 8781388847497343172622) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10920940896786848227366) (lf 1144009971319816227) (lf 16509747316) (lf 10920940896786848227366)) (node (lf 14430052551) (lf 9150539918246993887276) (lf 14430052551) (lf 14430052551)) (node (lf 1827033) (lf 141300398391364) (lf 1827033) (lf 1827033)) (node (lf 3277083) (lf 1107967979624251412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 43433863553039) (lf 3227987) (lf 135249997512726) (lf 43433863553039)) (node (lf 33538661834789) (lf 7600770206279531741200) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 9371927886321861476428) (lf 14027448521) (lf 14027448521)) (node (lf 139654017433774) (lf 1125990075923906596) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 963870386419859607) (lf 3244411) (lf 9224443978236673507354) (lf 963870386419859607)) (node (lf 33539064487963) (lf 8043591149838238384156) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116164807) (lf 1107974028415385612) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979499) (lf 9396191244) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664369572614550765582) (lf 963857187447529502) (lf 1107976775717978150) (lf 86441664369572614550765582)) (node (lf 516145) (lf 9150566932148176764958) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 1157540563961659428) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 9530343438) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123400) (lf 1144014369366392867) (lf 1126007667170377796) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 9298086850338686091310) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 1157552661676752978) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 11140382740) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1630345) (lf 3162419) (lf 1107993268392067092) (lf 1630345)) (node (lf 131403519221927) (lf 1117004865827602467) (lf 9076870056433054236754) (lf 131403519221927)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 141303753916532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 3514795) (lf 82471157596182) (lf 26939175854093)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538446547) (lf 9298239996915272777818) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 1125997772505301042) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859659787) (lf 927820693310300176) (lf 7305712384087305895972) (lf 50029859659787)) (node (lf 1126004372998078618) (lf 8855419025868775440412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 88520216444942) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 78072573493262) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1315075283132653602) (lf 900814488306475052) (lf 13154287684) (lf 1315075283132653602)) (node (lf 2105505) (lf 9150666016837537234984) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 14093533217) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 9076689875064563744782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 84672461881366) (lf 110512261177481)) (node (lf 3288670225) (lf 1080981565829988419) (lf 3288670225) (lf 3288670225)) (node (lf 44535523106831) (lf 8043681238323460374586) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 78074453327886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 108861986488346) (lf 7674638256168252833928)) (node (lf 135801968418983) (lf 6198817663272125448220) (lf 135801968418983) (lf 135801968418983)) (node (lf 120960574963908) (lf 1114241) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905775538391) (lf 78074720927756) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286173) (lf 711654507528044572) (lf 90167738990628) (lf 1286173)) (node (lf 16980091061) (lf 8043564129339985739806) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 10066599958) (lf 67626206978075) (lf 67626206978075)) (node (lf 140754468700348) (lf 6051225688587089690638) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1324087980348203042) (lf 810743594935025710) (lf 15570141288) (lf 1324087980348203042)) (node (lf 125358017413317) (lf 8855247897879028072492) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587295) (lf 16509837430) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 9224443971639603740686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552868493) (lf 3342663) (lf 747680008763654166) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 1144050653250650147) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1712209) (lf 9372026955618059157562) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573198) (lf 1071939183813967894) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10256777044239291973655) (lf 3277175) (lf 7748524308352129875994) (lf 10256777044239291973655)) (node (lf 8120639513) (lf 6862945485923151052828) (lf 8120639513) (lf 8120639513)) (node (lf 103366625961301253300994070) (lf 1157507577001721868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077753) (lf 90169349013516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 774706001822973982) (lf 801732000385220646) (lf 1302559)) (node (lf 12819325103) (lf 7896044219945569435678) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 10805788698) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388927) (lf 7305658328797149446158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 92919941079177) (lf 963869282075574307) (lf 891810590539431986) (lf 92919941079177)) (node (lf 44535120453701) (lf 9298239971626505338924) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 1157562556342026308) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 891797393312530452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 3391829) (lf 801723204292198422) (lf 43433863667727)) (node (lf 64324987412501) (lf 8043555114444149587984) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 9150539936938691559502) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 945847190340386854) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10330573015638421454868) (lf 3441021) (lf 747687705345048612) (lf 10330573015638421454868)) (node (lf 67624193450035) (lf 9371765730346996776988) (lf 67624193450035) (lf 67624193450035)) (node (lf 122609976533143) (lf 747686058359308302) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 7748524300655548481548) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104910) (lf 1116979577060089886) (lf 1107976775718043686) (lf 8191210140627843104910)) (node (lf 1056817) (lf 9372026940224896368670) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 17248337958) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 137448483930126) (lf 3187075) (lf 3187075))) (node (node (lf 11068316686594672459788) (lf 927843783054745658) (lf 9224317901636362715206) (lf 11068316686594672459788)) (node (lf 128107668906181) (lf 9372026949020989390894) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1157560358258262098) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1044926379994693652) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1368215) (lf 3326259) (lf 1071965570347876372) (lf 1368215)) (node (lf 1071961176731410598) (lf 1080977167783411747) (lf 127551134335080) (lf 1071961176731410598)) (node (lf 59928551661581) (lf 8855274924974350483510) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621449416) (lf 801717708613107724) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907429036952849072140) (lf 3228003) (lf 6567779565245240213530) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 6641602569237720039448) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 9372063014101892137072) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768820) (lf 107761267277892) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404368998033204142090) (lf 1116971880478695440) (lf 8781451909986754379812) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 9372026939125384740892) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 141297579147284) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 1125977980355641358) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125905692598437) (lf 954857684640038947) (lf 127556637229126) (lf 125905692598437)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 8523604047) (lf 17248878696) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 8781596013080202592270) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1812045835) (lf 3547567) (lf 8781343815899115896854) (lf 1812045835)) (node (lf 11879702697) (lf 1144031961552699427) (lf 11879702697) (lf 11879702697)) (node (lf 12322920488879407095878) (lf 9371864826031473524794) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129722466349) (lf 1114132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 3408241) (lf 130852219371546) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 6715326497336932417564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 141300398620740) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 9395404812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025421) (lf 837755297094647836) (lf 97867675353126) (lf 33537051025421)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 891801246972297238) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663423) (lf 693632415188598798) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12282355879) (lf 918829986596020270) (lf 137454523727976) (lf 12282355879)) (node (lf 47834058006599) (lf 7896026213243641315372) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 16778272890) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 738672804676943892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112161729937549) (lf 3539273) (lf 97866601611286) (lf 112161729937549)) (node (lf 133602945179827) (lf 5756068777307456864272) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465169) (lf 9150539933640156676168) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 882790198487318554) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985504407) (lf 3408249) (lf 891797396399898650) (lf 100615985504407)) (node (lf 16711622839) (lf 7822194192156302082076) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 882794047046451212) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 6567788564747913576460) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696870927) (lf 837756396002107422) (lf 891803993469665318) (lf 34636696870927)) (node (lf 12819292319) (lf 9297996769550045495326) (lf 12819292319) (lf 12819292319)) (node (lf 14698569883) (lf 1157552657918656538) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099197104318) (lf 747675611254013966) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104984289445) (lf 1144013269854871604) (lf 891820485607211076) (lf 128104984289445)) (node (lf 12101460473106039095364) (lf 6863008546213539004462) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777873) (lf 1157552660871446598) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 747687700647411732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10671497359) (lf 3490135) (lf 882787997585014806) (lf 10671497359)) (node (lf 64324987297813) (lf 8043618164838932889616) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 9298276019115222040654) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 13288669254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828750302635278472) (lf 3383707) (lf 9224119724561060380708) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 8855274910680699322396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 9530515470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306041455445885018) (lf 891789699818504204) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 270365) (lf 1144001175226966046) (lf 115460666966066) (lf 270365)) (node (lf 1564849) (lf 8855247895680004816936) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 141298385190950) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 9224173755661961019406) (lf 3252619) (lf 3252619))) (node (node (lf 103915460010125) (lf 1080966172667043898) (lf 1071965570348187718) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 7822257255745224917044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 141302814376040) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 13288128532) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 10268844169) (lf 3408183) (lf 1044950569250865172) (lf 10268844169)) (node (lf 1071961176664227982) (lf 1144027563506122787) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432077) (lf 9371846809433940754486) (lf 14027432077) (lf 14027432077)) (node (lf 1117024664621220008) (lf 675618018558132238) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015053) (lf 3178857) (lf 7748380193164053757978) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 7896017195049270280216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 141296640524300) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 1071965572093034566) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407194837147) (lf 774702703288090648) (lf 7748515306650433257508) (lf 120407194837147)) (node (lf 8389107757) (lf 6420241643651337650206) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 141300398063636) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419772) (lf 7231799294908138962958) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026919682631073957) (lf 981879282807103532) (lf 135253218738246) (lf 1026919682631073957)) (node (lf 1459208065542299714) (lf 6715425585324827770924) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967070927) (lf 2105452) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 1044913186124136462) (lf 3490065) (lf 3490065)))) (node (node (node (lf 24740957921293) (lf 3260741) (lf 90170020102166) (lf 24740957921293)) (node (lf 11879686289) (lf 1144034160575987779) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 9371873833230728282170) (lf 14027448463) (lf 14027448463)) (node (lf 13429734148749316948012) (lf 127552476479508) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1243039680132513813) (lf 3506545) (lf 7305712378589747757082) (lf 1243039680132513813)) (node (lf 9076653868811560468630) (lf 7600770212876601507868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 141302814539880) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371822262) (lf 6124994649384040972300) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 85837127663781805736280076) (lf 963856087936163868) (lf 127554489745446) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 6863008537417445982238) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185242) (lf 88520753250326) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 115457138711704186097745982) (lf 90169483231246) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833174565) (lf 1080959575597105187) (lf 16778215532) (lf 31338833174565)) (node (lf 1468220762355195970) (lf 9297996777246626889772) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056861) (lf 1157540564901183538) (lf 1056861) (lf 1056861)) (node (lf 3522841) (lf 891795194289242132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 25839664226315) (lf 3440975) (lf 127553416003606) (lf 25839664226315)) (node (lf 133053122248883) (lf 8043483056850111528976) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965257) (lf 9298239987019668127816) (lf 7583965257) (lf 7583965257)) (node (lf 139654084813006) (lf 1107970179856252954) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 12282224791) (lf 3506553) (lf 8781596019677272358938) (lf 12282224791)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 1157540562351046668) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315055288) (lf 115458116829196) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52228882882575) (lf 927828389891694622) (lf 945847188998209574) (lf 52228882882575)) (node (lf 17114325151) (lf 9371864810638310735902) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 11006910500) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 107761669537806) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 1080963973643788342) (lf 1044942873474957380) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 9297996778346138517550) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 108862456627270) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 891802890870751252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 113810124972175) (lf 3490139) (lf 891795197376643094) (lf 113810124972175)) (node (lf 103915996995749) (lf 9372080975723843518480) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522263958689046594) (lf 9372026969911710318676) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011328954544) (lf 15973023854) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 972878685320454280) (lf 3506559) (lf 115459727441956) (lf 972878685320454280)) (node (lf 105015911276699) (lf 8043681221830785957916) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 1157533965415399438) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 738668406630416398) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319069) (lf 954855485616750627) (lf 11946328114) (lf 1319069)) (node (lf 1548465) (lf 7822320299542938452008) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 11946696754) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 8781532962685419290638) (lf 3318163) (lf 3318163))) (node (node (lf 103365704188044) (lf 1135009369000796218) (lf 9224444002425929318470) (lf 103365704188044)) (node (lf 8560262142083443769480) (lf 7822347327737772490804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 141303216980076) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506473) (lf 15972810772) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 1171593) (lf 3440943) (lf 1044932977064558612) (lf 1171593)) (node (lf 11142328850567662002190) (lf 1117002666804314179) (lf 1108000964973789266) (lf 11142328850567662002190)) (node (lf 1687756) (lf 9371900851529957670964) (lf 1687756) (lf 1687756)) (node (lf 132506789388457) (lf 1157560360137310318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113811198828687) (lf 3440993) (lf 8781596017478249103382) (lf 113811198828687)) (node (lf 103366241173668) (lf 8043483061248158040088) (lf 103366241173668) (lf 103366241173668)) (node (lf 119861130461395) (lf 9372026971011221946454) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846315699) (lf 97865662562354) (lf 16846315699) (lf 16846315699))) (node (node (lf 50029725442059) (lf 783705503086960656) (lf 135250937036836) (lf 50029725442059)) (node (lf 9224227824150620029082) (lf 8043744272225569259548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 88520216379406) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513306) (lf 891790796242714638) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 417827) (lf 783720897659125804) (lf 127556503011396) (lf 417827)) (node (lf 2105529) (lf 9298113868637915480104) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 13288874054) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 8560181040999756775438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490266249) (lf 3350935) (lf 135247849947156) (lf 13490266249)) (node (lf 7583703087) (lf 1135023662652096547) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 9298276005921082507318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630370142700273771) (lf 1044913188003184654) (lf 1630370142700273771) (lf 1630370142700273771))) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 9224119719063502241818) (lf 7674566190327676371080)) (node (lf 105015642841239) (lf 7896134288639582126104) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217476) (lf 141298385354790) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684412239320891446) (lf 1108000966181830738) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983952629915) (lf 1116976278524944408) (lf 8781596025174830497828) (lf 981886983952629915)) (node (lf 16980091067) (lf 8043555122140730982430) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 17247928340) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 675618017215954958) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 30239724216359) (lf 1135001672419213347) (lf 14093811794) (lf 30239724216359)) (node (lf 125908377247941) (lf 7822230229749414133804) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 1319028) (lf 14967038111) (lf 14967038111)) (node (lf 3293461) (lf 1107963581578444814) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9887797121271134789642) (lf 3227975) (lf 9224110709665224228886) (lf 9887797121271134789642)) (node (lf 8855234388183685070992) (lf 1144046255204073507) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14966972559) (lf 9298140900131284402234) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574767) (lf 10067443734) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 3342709) (lf 882790196608270362) (lf 47832447049751)) (node (lf 8120639541) (lf 9150296715071022415900) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 725157614727577612) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440393833) (lf 84671790792716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224602) (lf 1134992876326379548) (lf 137450094542886) (lf 990895282853224602)) (node (lf 8523341871) (lf 7527109338470707314718) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 1125988427595989014) (lf 14832853147) (lf 14832853147)) (node (lf 140204578824415) (lf 738668411999256590) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10920940896786848227364) (lf 1144009971319988270) (lf 16778215540) (lf 10920940896786848227364)) (node (lf 14430101703) (lf 9298113870836938735660) (lf 14430101703) (lf 14430101703)) (node (lf 1827025) (lf 1157555959272161348) (lf 1827025) (lf 1827025)) (node (lf 3293467) (lf 738675003700232212) (lf 3293467) (lf 3293467)))) (node (node (node (lf 25840603750411) (lf 3277139) (lf 137449020801046) (lf 25840603750411)) (node (lf 33538661834773) (lf 7895918111459421437968) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 9372026965513663807564) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 11141185574) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 3277179) (lf 91270471270436) (lf 1253401)) (node (lf 67624059232307) (lf 6863008536317934354460) (lf 67624059232307) (lf 67624059232307)) (node (lf 118211661586583) (lf 1125988426924900364) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979483) (lf 135249326424076) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7010483411371519295630) (lf 963857187447791646) (lf 1125991174495895590) (lf 7010483411371519295630)) (node (lf 1056831) (lf 9298140884738121613342) (lf 1056831) (lf 1056831)) (node (lf 8389369941) (lf 141298250973220) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 130851414065166) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034107016) (lf 1144014369366499382) (lf 8560235114981610897478) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 9298113871936450363438) (lf 128106595147913) (lf 128106595147913)) (node (lf 1982692) (lf 141301337915474) (lf 1982692) (lf 1982692)) (node (lf 3260709) (lf 882796790993436692) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1237135) (lf 3195187) (lf 945864778902454292) (lf 1237135)) (node (lf 131404458746023) (lf 1135019264605519907) (lf 9224444009022999085138) (lf 131404458746023)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 141304022384756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898509) (lf 3539297) (lf 9224443976037650251798) (lf 44531361898509)) (node (lf 65424767508503) (lf 6862900447727854010392) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 891820487486259268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 927820693310562320) (lf 7748434241857140441124) (lf 50031738740763)) (node (lf 1548349) (lf 9150566931048665137180) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1107974028549603342) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 1071934784021889038) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1315079681179164706) (lf 918828887084204067) (lf 135253084520516) (lf 1315079681179164706)) (node (lf 9445588753034933305504) (lf 9298239969427482083368) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 14094180434) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 9224263827654508593166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 6567734527049943171094) (lf 110512261243017)) (node (lf 7583703081) (lf 1117010363385823267) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330887) (lf 9298059835337991585850) (lf 61029271330887) (lf 61029271330887)) (node (lf 59930564993069) (lf 1107963582786486286) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 29139004497941) (lf 3244399) (lf 115459056353306) (lf 29139004497941)) (node (lf 135801968418967) (lf 6346391615862070296604) (lf 135801968418967) (lf 135801968418967)) (node (lf 120960776315076) (lf 2105480) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204444672215) (lf 7305550241306580729868) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 774704902311346204) (lf 1125990074984267812) (lf 15944730714125)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 10805755926) (lf 67626341195859) (lf 67626341195859)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 837765192699297838) (lf 130857453863016) (lf 100617059377319)) (node (lf 125358554284229) (lf 9150395803058917769260) (lf 125358554284229) (lf 125358554284229)) (node (lf 9371950412022486253726) (lf 17248993398) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277079) (lf 1107963581578510350) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112711552966797) (lf 3424585) (lf 8781397859094644441110) (lf 112711552966797)) (node (lf 1378133375302656034) (lf 1144050653250650179) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 9298276008120105762874) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573166) (lf 1107967980832997398) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1252047979033067543) (lf 3309943) (lf 8560181047596826542106) (lf 1252047979033067543)) (node (lf 12416639157) (lf 8043537106642709839900) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 747686058225090572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 6567779557548658819084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 783713199668355102) (lf 8781451911086266007590) (lf 17044242358287)) (node (lf 12819325087) (lf 8043618172535514284062) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 17248239642) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099734106334) (lf 7748380186566983991310) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447402149) (lf 1080962874132160564) (lf 8560235103986494619698) (lf 128104447402149)) (node (lf 48933166964805) (lf 9372026947921477763116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 945864784204152902) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 945840589646282772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9961593097067841052682) (lf 3424597) (lf 8781451902290172985366) (lf 9961593097067841052682)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 9298113889528636407886) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 91268592795686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 8781397866791225835556) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 7600896313666168111132) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571270) (lf 1157516373229092878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243630651) (lf 8560181039900245147660) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8191210140627843072142) (lf 1134993975837745182) (lf 1125991174495961126) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 9372080983420424912926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157522971909570598) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 7305712371992677990414) (lf 3195139) (lf 3195139))) (node (node (lf 11068532865974057410572) (lf 954865381221621818) (lf 1044943972449714246) (lf 11068532865974057410572)) (node (lf 119310502109321) (lf 9372080992216517935150) (lf 119310502109321) (lf 119310502109321)) (node (lf 127558718357668) (lf 1157562557281550418) (lf 127558718357668) (lf 127558718357668)) (node (lf 3211559) (lf 1107976775717404692) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1630359) (lf 3391797) (lf 108859436351508) (lf 1630359)) (node (lf 1071953480082833550) (lf 1080977167783411779) (lf 1126030756914561134) (lf 1071953480082833550)) (node (lf 12249052440094493409292) (lf 9150422830154240180278) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621449384) (lf 1071933686255829004) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10035389090458612408334) (lf 3260771) (lf 8781388854094412939290) (lf 10035389090458612408334)) (node (lf 65424633258007) (lf 7822194189957278826520) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 9372081028500401651824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675405039931916340) (lf 1107993269600436292) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10404369013426366930954) (lf 1134986279256612880) (lf 801730901410463780) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 9372080982320913285148) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 270356) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 6124994650483552600078) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125906229469349) (lf 954857684640227372) (lf 13288439878) (lf 125906229469349)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 884769) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 945833994858676238) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812062219) (lf 3178821) (lf 9076491721079005593622) (lf 1812062219)) (node (lf 11879702673) (lf 1144031961552699459) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720590862) (lf 8043708259921224646714) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792233005) (lf 97865662087188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243022086335823893) (lf 3441009) (lf 10335715354) (lf 1243022086335823893)) (node (lf 9076653869361651925142) (lf 6862900449926877265948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 141300532838470) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 882782497342128140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069837) (lf 918820090991370268) (lf 107763280150566) (lf 51129237069837)) (node (lf 4228341815) (lf 7896017198347805163550) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 1157533965952270358) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186634747998) (lf 693632415725469710) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 100067236446375) (lf 927837185984806947) (lf 15972810860) (lf 100067236446375)) (node (lf 12027664488512367419458) (lf 9371765739143089799212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056863) (lf 17249026170) (lf 1056863) (lf 1056863)) (node (lf 3424537) (lf 747680004065902612) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112161730035853) (lf 3391821) (lf 107762206408726) (lf 112161730035853)) (node (lf 133603213615283) (lf 7895891089861657165840) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448841) (lf 9298113886230101524552) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 891797397742075930) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 3424633) (lf 9076689881661633511450) (lf 118208171548823)) (node (lf 12416622761) (lf 8043555121041219354652) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 882782501436162060) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 97865930522636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 52228882915343) (lf 837756396606275614) (lf 8560235097389424853030) (lf 52228882915343)) (node (lf 17114325175) (lf 9371783745845017919518) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 1157555956453589018) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 9076545759876487626766) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168319113) (lf 837769590745808950) (lf 8781541999571487998020) (lf 101716168319113)) (node (lf 12101532535098593321030) (lf 7600896323561772761134) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2105561) (lf 108858899480609) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 11006148628) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11745239183) (lf 3539287) (lf 882787998121885718) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 9371864802941729341456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 14093975634) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711134344) (lf 3408255) (lf 97867541135396) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 9150422815860589019164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 17248141326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306041455445884986) (lf 9076689873965052117004) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 270361) (lf 774711497837576227) (lf 127555295051826) (lf 270361)) (node (lf 1564833) (lf 9297978760649094119464) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1107976778603741222) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 7305793436785970806798) (lf 3260675) (lf 3260675))) (node (node (lf 103365905588388) (lf 1116994970222805027) (lf 108859436662854) (lf 103365905588388)) (node (lf 7969930299079227113608) (lf 8043618184630142189620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1157560359734657128) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 14093533204) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11342585993) (lf 3506487) (lf 115456506216468) (lf 11342585993)) (node (lf 1450033) (lf 1144027563506122819) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 9371864823832450269238) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 9530572814) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697059469) (lf 3211625) (lf 747682207786909722) (lf 114908697059469)) (node (lf 101717107957927) (lf 9297969744653746339864) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 141296774742030) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511223) (lf 1044950571398529106) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 783709902542848024) (lf 882795694703280164) (lf 120409073885339)) (node (lf 8389107741) (lf 6641602572536254922782) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 7305586271203111387150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125355869667493) (lf 1080958476085461027) (lf 137452242026566) (lf 125355869667493)) (node (lf 1459212463588810818) (lf 6862999537914772619308) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587355) (lf 15973228654) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 9076842997451894620174) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42333143965709) (lf 3293509) (lf 6567779563046216957974) (lf 42333143965709)) (node (lf 16174686381) (lf 1117024657037197347) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 8043744288718243676218) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845393964) (lf 9127755796) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3539313) (lf 8781451904489196240922) (lf 1237015)) (node (lf 3825655833) (lf 7822131141761518780444) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 17248092268) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028513516011702) (lf 82472767504396) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 85837127663781805736230924) (lf 981870486714081308) (lf 11140956198) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 14832853203) (lf 88520753315862) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711701987074490430) (lf 6567779558648170446862) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241189) (lf 1080959575597277230) (lf 15972860014) (lf 57727112241189)) (node (lf 1468220762757849154) (lf 8043681230626878980140) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1056857) (lf 141299190497330) (lf 1056857) (lf 1056857)) (node (lf 3162395) (lf 945838390622994452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 43431850270731) (lf 3457359) (lf 10067214358) (lf 43431850270731)) (node (lf 133053390684339) (lf 6346391609265000529936) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436416017) (lf 9372026963314640552008) (lf 5436416017) (lf 5436416017)) (node (lf 139654084812974) (lf 11006967844) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 14429708439) (lf 3539321) (lf 1071941381092376602) (lf 14429708439)) (node (lf 16711622825) (lf 8043564128240474112028) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 88520082161676) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 127552744914956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52231030431767) (lf 927828389891956766) (lf 9076743931454231822374) (lf 52231030431767)) (node (lf 9371806279240076607646) (lf 8043708244528061857822) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 17248321572) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 108861181181966) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123428) (lf 1116992771199516707) (lf 1071964470836559940) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 9371783754641110941742) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 1107994370789785670) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522847) (lf 945846087204503572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 113811198713999) (lf 3539291) (lf 9076689879462610255894) (lf 113811198713999)) (node (lf 846777897163571364) (lf 5829873772398985314328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522266157712302146) (lf 9298276022413756923988) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16846348531) (lf 1114228) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269787) (lf 3539327) (lf 127554355527716) (lf 1269787)) (node (lf 138001528610995) (lf 8043699236229295472668) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401673) (lf 945844441963970574) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 747675606019375118) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1319065) (lf 1080956277062393896) (lf 135251876560946) (lf 1319065)) (node (lf 1548449) (lf 7896107275837910876200) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 17248436274) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 882783600075374606) (lf 3326211) (lf 3326211))) (node (node (lf 846773498580074636) (lf 1144016568389754938) (lf 8781695129655400267858) (lf 846773498580074636)) (node (lf 8560262142083443753096) (lf 9150512901047276126260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 17247928428) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522857) (lf 950292) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p38949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c1c68387059a308498e44598ec61d9c6148c230eca30ac3458cc30ec61d9c6148c230a0e1d94615868b0eb21b4c46b87850f321da461284590c62307c3198bb70bb61744996866b08520fc46fa466b807201345398179264d11663b1876718521da4612876518561d6465f8df107ce0fc49968459116e1e1446b8c210cd6308c34585070da54cbe924884298430b2c1668b79005e2a82335ccbf1be20fc499444598ec61da461287590bb617442e486710cd6116422984610c82307c6108a730852026c225532d845e08c45bc802d14e54cae3b18769184a1d9461583a3183e18c465f83f11be14ca62eb85d1095d4c9e2308098a64b0c643915323863e15bc36987232643235498fc8eb11d14c7607e8aa0a6371fa441fc881107d4c6630a8df4a62f190410c53118eca1d8c6158767262230a298ac78b0f794c4e1ce88378bc620dc4708890a623308c3458da8a61f175c1c6838701f2002407e530d8ba20e341c0814aa6171a1c180826090cf1794130484589021dde002886711621dda0d6c7ef03591fde3fb884507794c261c58379002a003c109530784ea064256cc7630b52177a569c23b03260772189cad3062e0c4c56c4ad395a60c7457c530586de1b44981d2d710594bce23592f2a5bf17243b192dea6030de42e4816ca5ff05f40a352fd8eb6157c37892f98b824be439d52fb8b824aa497cc8f311054bde0be832506960e3a97ac23303f54bce1d183f6a5e3146425452ef88ca167497385df080214641d8467d8ed211c433e52ed83620772975c67f056d4ba63b4867ca5cf15c42b983b0a5cb20ac1b752e38cd21942967d2cf06dd4b8636086bd0d020f1427852df8cbe112a7f7c2931fdd4b76341825ea5b719fc35d52bb8a024aea96cc78b111d4b5e3c288d6a57717043e588eb110904e695d8138a5ab06c410952d382fa1604027814891171e2444585c0a5a30dbc95492cf905223ce47a88f28f831f043d6c8e30f594b360f292cb80320ff2964c119258f21943e1c8cb0f854b162f483aea5871a1c13052c18c261b8295ac17f256a175c1c74819827e09e43e688d910314afe33f85e6a57b064c194828081eb05fc07a416782f6059a95dc7d106de1e2441852b99afe35f41c74d6d9ad635b41c7524d86960c0a68dd24d0f59346668c8d1b071d4ade34385e6a56b05fc07d52b382f60d3c0b352b180e64ab442352af8fe24ab64658794a5571d04361473f8eb6165439f52a98eb61cfa953c8eb0f954a963b0866f06de22e445d882ea54723ac45a52a19196239294fc3df07914a7634185e690e323d4438529b8d061afa3bec8690d321df446248a391c2228a94cc7ef0351224e44985e2a52f1fcc3d7c8b10f5d31c63b487650ec631dc3238c7097c31d945c68be0a52b081467b52658d024992126c1a50ed21d8c1c58379049a197432f84490425212e440884a8fdb1f843f652938ee61f0a948c00703c9320e3b4876719051e063c087f6a51f1fdc1df88458f0221323b8c771072621141df528d872a49e2945c14f023201cc3e0879391c61e4a931c18524c606b2408c84b11021fd23bcc8110ef24a263bb8004a50b0e549424c838bee17e464152878ed21d8c32e5285897e49e61df848124b32114926c8e310c509363b2876307020de4126870b0e0e1a1c1815225806a2dd61d0876d906e1db43b5c76b0009225e0c2925888ff18842f1424d8aa6093423f8da28fd71e043f5447f9b22149c9118395030a178c44b877910ce11fc5b9cda9092a360a126c24d16e6179c3438d7e96e7154c6c885270eca1d8c2f287090bd236546ce838106f20c0c0d2838b042a17a41c385ed03be17940c287690ece1d8c6d18da9244a488c3348b730d8e49e46d7924d16e94a0e21083b0a5030e5423f527fa492218293ec035247948fe002923f03211e8647087a0822f00d40978116a4db0614936527b910221a293cc39524ef1a3c93a5273a4e6178a93ac5e308fe49ce44b8c279162219a126c55324e619fc6c88da924ea06941248379070e0ad46d18395030a149c1268779112e488c2f1424d872a1d9c3b2881110ce0934613847e8fdf178c3f788e3112549d614a8daea4e709243b2876307020de41818708a4e30e54240825124df21a44408812a4db08140d6526b9c1a12546e55269837e06aa933c185052a49162f1924504a149963b38763070e0de435d86bd09d20aca613c68f0d22309a931c7ef0ee2203c1285261825e02f292fd229101d4976126880f0ee21fbc0d5525b8526351292cc29504a1495e44b85e2a4ab20343f0c8e10fc1494e92892450bc54946135824e8f1f23843c7524f84da178c1279245912e2e6645888108ee7232c3b94b93804202aa5c6c7690eca49145cc4b738ed21d9c3b18b93171a191c5b9524d84a61af2925c773000949264708836a48f1d9c3b184e50d7549163b487650c6a18dc5f55237835a2e6e91b87ee97332e6c3188b98a487178c44c877b8efa1dec0025241800a48fe3f088e10ed548f60978046a4770efc91cc845246f1dc43b7c76f000948d6449923391c621123bac775246322542f1522f8d760abc278522d89ce1232915c8cb112948a647187eea44f06146b652259b2a06fc6af52238c423672910c1850359487e0c3824c88f70e5423d521d88ba08bc2fb866ea437176c2eb83c107e9) (ReplayFast.packedGroup 6 0x4fa5c1c68d264909e66df8d75070e0de46a082b304f12d763b4876316ba17cc5c14b5d8ed21d8c5ae8c5e98a32fec4414c358f0e1e6a60fc78b10fd30763ea816297f723d43ea4be381e6307409f4bc18d52203c464c8e311912ede1789244970b060c0c38d60954b061492e42ed8ed21d943b182ed154a325a5c1c5f917212d762fa8b8287ff1d943b1876719321da464b85db0bae0ffc5a1cc630be632f2580c4f10d752bb63b387650ec632643508c8a954b18d45e942ed8ed21d8c1764a7787160e1c1c083790016005495a482b8ed21d9c30e8763192a2e4462f85f9197920666e0925b1af10bb63188637179d012602487630ed2319c3b28c6b05da18cc5a18bc0902f0ac4360427f870e0e0413f43b787e20eb2176c049183e37fa13cc29302bd09de3c5879e82370e2c02487630eca31ac3b48c67070207fc5e086331b3901263b1876718d21d94635876918ce01245c285f502362f040cf86330bd637c20f8c3b702b748d42f1411b8ece1d8c634876918ce01245c285f50236365208ec6870505046e3b3811b03321da4024861682371d9c3b18c690ed2319c0248b850bea1d946358bfb03421a342f58df480932bb401c81890ec61d9c634876518d61da463387590092314422e85f302362f040c9819517f61a3498c411b845618cc18e81f10ce24a8c400404995da00e40c487630eca31ac3b48c67009200b453b81790462118404c87970f06200408d8bfb03262f04319831d03e1046e3b18049005e2a940168a770ece31a43b28c6b0d1a046a024c7630ece31a43b28c6b0ed2319c024868d17f6064c0ad404995da00e40c487670ec631a43b28c6b0bae0e341c3811d14ee012458080570ade0c7c0c98bfb058e09dc0578bb684ef05d440c404995da1d8c3b28c6b0ed2319c024815b978218cc65f411d95da022c08e819300a904763b185d7071a0e1c5fd8bb702371d9c3b18c69058e1d9463583190ed2319c118817903121d642e8838d0702143c0ad80af1602051c4158783102e23a413b811b06de20b43c288d704f1046e12487630eca31ac3ac8be316ba046c08e8c3518ca0bb42b1871e97c71d8c1c38379068a0d045f1815f03624c24159482b8ece1d8c63482c70eb2235413cc6d30be230920adc7670ec631a428782c70eca31ac18c876918ce1184118817915da00e40c487590b920e341bc8279102e1e0c3cb87b510560254077836f00b602fc0ad816f16b92bb61c5838103f62bb2612c5db0bae0e2c1c3802725992bb63b1876718d21da46338aed0be631442fa8b85185229dc3b28c6b0ba20e341c08bc10c66338401e8c249853176c1c6838b005a02b2612c14b16012bb661487630bd61d9c3b485d1071a0e040a58b010c2e1d8c6128bfb18521d94635876918ce176c1c6838b0326076c5e080ad15da29da65ac5eb0ed21d9c0e78616984b1d9c3b18c690eca31ac3468dff0ec61d94635876918ce0e2c1c08c2498530e041c587630ed2319c3b28c6b1be2309631981fb1781224644885e2983f1d9c3b18c690eca31ac1c383810d1a0a245fd4c1d8f9623ac3da4bf38f0e22e25dbc0fd15492de61c3838105112d0e1c5838103ed2bb609681e90c6600f402c8ce0954332dc65a83d1197929ce45d8850916f1a0c35e466b802613da22cc38b070e4a420afc7690ece1d943b187590bae17446158c251852116460e845d0a1617cc988815f176e08ac3198671116e1e14427866b07b11ffe0c4828882bf1d8c3b48c250ece30a422c8c1d0be61d94615838707022d0c3468bf302be307c3188df10512187e3b487670332064c30f466b872e12ba0afc7630ece30a49878aa1059a05dc22c8c1d0a161da4612845d0ffe00e4027804d15da29cc118866b0f2e1e643cd87830f0a1e1c3e587b7105e22240af80f08fff1d8c3b38c290eca30ac5a1868d17e64c3c55082cd0ed2309422c8c1d0be6142c22e85db0ba20e2c1c0842903fe0e5c0c4819307b22de442a822f038e1e2c3ff4b438ec61d9c614930f15420b343b48c2508b230742f9850b08ba1d9461587590bb617446ff86d30c62236c60f878710a20f645a183970851308e0ed819e9843064c0fb4b4380721d8c3b48c250ece30a422c8c1d0be6142c22e8759059a1b4c46b8785168605dc3cc8aed009229cc1188098968700e43b18769184a1d9c6148459183a17cc285876518561d649918b430c6229cc0268c1e96871d943b18c2b063e15bc3b48c2508c208c40bc876718521d641c686d311aa235c3c187850f961e64443813d012a170407f815700b64c045a144598ec61d9c6148769184a1d94615838b070e11642f885f516f2308465f81e70c662edc0c98bf30d1a330a610c7630ed230943b38c2908b217d45bc876518564cb4017802d154229cc0bb84611842307c2b58631184600e404c879708331e0c42b841898471d8c3b48c250eca30ac3188ce1007e4c32610c7630ed230943b38c2908b217d45bc802d14e600bc5508c21265a176c2e88c2308520e8c988530da61a2bb2611c7630ed2309423087671852143c0bb8765185600e404c87970f321e6c3c187850f0e1f2c40087b7105e2224078815f15da013c5db8633063a07ba0afc0bf0eca1d8c61587590b920e341bc856f063e170409e836f02be03fc0b58b4288b3308c22c932b2651308e3b187671852)) (q (ReplayFast.packedGroup 6 0x1da464b831f0ade05d403b8767192a1d642ed838d07161a2c283871f11d223b447787830f0a1e243da888510de1f442e0849f18ca104408d840118e611542288a7b18be02b4614802b17222aa416580f283db01dc66987d50ec61da403b8381071607b40ff8bcf03d6357a3eac7630ed207b43ea878311d21d9464b856f0ece32543ac8b8316f230320f6c1ed0ff61f543c1886d0eca1d8c3b48c970ade01dc3b38c950bb617441c58381100210a41cb83a30bda31f43458507093e02c4554802f03f6067a400c04900ee0e2c1c088b71002338245bc0770ed21d8c1c5838100862d72400c1fb05d91ede2f683ae83db1d8c3b488b7100207b460680af0f6d2d760fd8bce90031fec3b487630ece32545ae861d001234ea0f6c7fb03121f543c188010ec61da40c98bcf000e1d943b18769192e0c7c03b85db071a0e2c0548a7b007a08a40f648b787160e1c1c083791a311fee3b487630faa1e0c42b8c7d19421fec3b18769071a0e1c2eb80fd155202bc60685db071601dc0568a7b10562f8c0c9803d179d215e3b187690bb60e2c1c68077015a29ec43687cb0eca325c2b781750ece32542e8868b0a0e215c632849f007e0e5c45b48578ed21d8c2eb838d070e02c442b4be380ee327242bc0fd15511fee3b187690bb60e2c1c68077015a29ec3ea878310ae1d9464b856f0ff60e5c1d18049007e116c20b47fb8ec61da42ed838b071a01dc0568a7b0bae17441fb87fb007e22de214811a8ff7005c66647d58ec61da40ba8767192a1ed49878aa90a1e0b3407847b7a61e2aa23cdc1770ade02bc632478d8ece1d8c15688b68f0f22ec3fd445982ee2f8a217c36f01e220b418ec8d90f6d051e416836e812317a430a4081a6060dba03bc0810122003c69887630ed202049878aa9012201d45b6807918e6165c03b8bed068a004c0038011254617c4007805b0ece3254166850f02ee00e43b28c970eb217441c6838707020de492e80c10d36057c36882b311a623543c687830faa1f2c0b180ff028e2c542b7810118ca31340578253181902463b187670ed232542ed838d071602ac010801f16ba18746ca40818ec61da49878aa90ece175c2e883870702344c9888081004e02440ed86150bd24c32048c7690ec60204005838b06f2001c53d9311004e317c22f8213001a176c96f842f18cd02163b487630bb64b7c3314081a6221d8c3b48a7b261e2aa42ed838b070e33ac0408c5f08be021404881dd03ca2a840d892df085d07763b487670ec60e2c1c386150bd64bb432f4091993e32dc3b487630bb617242258cc1086631ca042c7690ece0e2c1c3801108b237040ee4081a622344c3b1876914f61d9c64a930f15520b3428781770eca325c3ac85d1071a0e1c1c08c250be233f402d800f0022021463984550f0e2fb40408b6d0b2e02441b28229179e2b4c606868d015e1b4c58a88d3028e1e3407f8c1c81231d8c3b38769192a4c3c55482cd0a1e05dc01c8759070e0de404a8799063a1e141a080908f0f1d8c3b38769192a4c3c55482cd0a1e05dc01c8759070e0de411280950f320c743c2833f0123235c0af86d10d360aea042ccfd0022016c9888c250be21d8c3b4930f155229ec0bb8039010602145b68bed068a0894048831d8ec61d9c3b48c95059a143c0bb8765192e1d641c387990f361e143c388d7105e1b4c1b7868d063a30345698bce99fb1d8c3b4930f155229ec9888ceb0bae176c1fb838b06f2360c21792d525bd10be98887630ed229ec3b38c95261e2aa4287817700721d9464b875918e6496c5f6866300ca08946858cfd012a10bc3cd878708422224024856b0b81496e1c5837925a933ae3b487630ece17241c6838b070e0de400b8013003205bc0f281dd16da17ac92d8615190e0f0c0618c7300c633aa988c7630ed229ec9878aa902ee00e45c8822d262220ac98e87850f320264048845500b631cc1e18d82a63b08b43b187670ed23254166850f02ee1d642ed85d70f6e1fe446b80f1017e4c641fe85f1038a1b440d2869b24b94c663b487630b920e341bc83c3002631cc64f816f00c62db2988c7630ed229ec5c8822d261e2aa46898767192a0b34287817700721d9464b87590bb6175c2e885c9071a0e1c1c08379000e0024006800b006205bc5b6931101321e643c287b711ae03c492e80c301821a6c643815f0da21b3c27882b30be21a2c34683f518fa30341d1848304a6014c0958146a6231d8c3b4930f15521d9c2ed85d70ba20e1c1c0845b009210841fa86170bd64c3614484af181a02cc63e4d138ec61da453d8767192a4c3c55482cd0a1e05dc3ac85db0bae4c64986845b08aa117c0248c7318be0f0c0798ca10f76002400587891a262374210925d26220fd298cc7630ed20e2c1bc8225045a2fb45c881b11942001c10953118d3617c4368530d8ec61da453d8767192a4c3c55482cd0a1e00e4980c17701e60264966c7b711b21e62951c5db0bae0e2c1c381e507fa20aa92ec7690ec6175c2e4838706f213dc15d8c87018a057a92dc7690ec6176c1c6838b078e003463980ab14f648d60318c9e9b8317ac30a4d838ec61da42ed838b071a02ac53d85d708be116c62f804908420fda40dc8f5103535e61c683870bae03e26b0c4c1190d350616686cf01e632fe46e8c69911a1eea633cd831b160f446ca4c65863e) (q (ReplayFast.packedGroup 6 0x1fdc0d540fb8ec61d941c683870046003c2eb800701f62aac45b886d0ece30ac3e887670ec6175c2e484f109ee1a2435e47598ec61d941c683870046003c2eb800701f62aac00888b710da17c43b38c990b920de41598c2b0eb2031464584f124ca13da3acc50f059a05dc3ac80ef1a6634ac3dd8295111a237436848b7804622dc0038cbc916f22dc3b287630ece326403b85db0bae17cc2fa8c63172a009e01383fc916f004c011486d8ed21d9c048c3df012100963b28763071a175c2e8838707020a2407e8025095e303c5558d270166320242bc2cb038d1e7e340924682bb1d8c3b2838d070e175c07e8aab0ece326403b879f1986057465048518842014a3cfc50f08c208c40bc85f301320f643cf8785906a215224dc7630eca31ac03b86351bfe37140ae8d2483bb02c42b4845882bb1d943b185d70ba20e5c24e886c804b1d943b187671932175c2e8838707020a242578c0f0d1e3202011c7650ec61d9c64c80770eb20e342ed85d70b920de40128c6308ba17cc28581dd001a00240b78b6f10ae37d46818dd51a76057424d8aab003a008c53e8b950462018c1658c770896190433788b91176236c3c286d0893705cc3b287630ece326428580770be611743ac85d70ba2172416680c3191613dc34d86d111ae236c46e88d91176223444388510f7617041ec80f309360e5c436c4af1901215e3b287630b920de41c681dd001205bc5b781730016003403b87671932009463185f308ba1da43ac85db071622dc30e8a7d004608c455588570cde1904225821b10d9215e3b287630ece3264166850b00ee17cc22e87590bae172445c88bd1176223446d87b910a61b4407883d70f0b1a6c264885683bb01dc3b287630ece32640128c630be60e342ed85c907160de40558a7d0f0a006400b816f16de327c65e806103ba086c5f747858f0a1d8c3b285db07160e340558a7d004a1da43b385c906f218740ee844b10da06c410d486d8eca1d8c63b807717de192455447858ec61d9403b8767193200945a141dd8ed21d9c0ee861c804b1da42ed87850786009453d92de804b1e144768641078601dc3b1876514ee29f4230823102f21d9c64c8759071a175c2e483790012009c012816f172a2aac5b785f50596143c33788b91176236c3dc86d101e21a6c4364a7b8ed21d9c2ed85d707160de41fe83f70bd24b5430b47858ec61d9453b8a7d18ee1e1453d930915531d943b18c770ed22fbc33180651a1529ee3b2876318ee29ec53b8a7d071a17241bc816f246a2dba53dc78500ee114c3b1876514ee29f411881790ece32643ac838d0b920de4004802702de2e545b785f500c619bc04b88bd0f3b22343ce4a77871a176c1c58b928f0b1d943b180770ece175c2e4838b06f219043248bef043629dc0da801500322aac61592e10f0923b62ed85c911d30f0c22548b78ed21d9c1c685db071602ac010801f0c3921be1188461012921b6061885789ee322a415c7670ec61aea3c2c4f70f0920062b084168ff7375469d84c11bc91f560f480568fa31b043c2427f84fe01223e5c3e107591e163b2876315da1e14645478b911a1f423c2c0c51a89046e08d8b1315f6043c565411b82362d5c0818c488f07355c3348d548cd70e8c214449f9a9e36dc1788d7e85db1e2c3ef411b821204045b440778ed21d8c2e8838d070201dc08d814b162909fe1768ce083db141c0ba82cd01621e0a08dc11b04fe1da43b1866b191e15540f680bf0ed21d8c2eb85c9071a0e1c1bc8007001a05bc2788b6d190e030c3c2411b8ed21d8c13f81ed0cd6323c2aa87cb0ed21d8c24f811b18f9127e3b187670ed232541c5837907020e1c0f680bf256a2aa4166850f02ea02c424f885682371d8c3b485db07160e3403b80ad14f607b405f85d7193a4c6401f92f302351f2e3b1876907160de41c08387017e4ad455485db071a01dc0568a7b0bae17244158ceb197613c46b08cb68cd7149c13f812d0252149c13f80ff03da02fc09687690ec6175c2e4838d070e0de43ea87fb024a05bc07c87cb155202bc606825304ae057c0628c870ece1d8c2eb85c90d7a19aa3fdc38106f20c123e5c1ed017e1da43b185d7071a0e1c07c87cb15511f56293827f03da02fc3b287630ed2175c2e4838d070e0de418087070cfe1a1415b84f302be321c062878484ff07b405f87690eca1d8c2e4838d070e0de40b58b6d04fe323c08187d5155203040af87cb015e30343fd8d590e161c1c12992ea8ff71d943b18769192e0e041bc86e30dda313412983068f971d8c3b38769192a0b342878765192e0c7c2b7878982ea1e0e09d87cb093f1e0c3da80f284ff07b405f87630ed2175c1c683870f0a127c3b1876906f217240f680bf071a05ac5b687650bae174406180c1190e057c13f878918fa120c2ad84f30d6e1c2213fc7630ed2127c13f8c7d0f1302c468a449f8ec61da41bc85c903da02fc1c6816b16da0e040a98101189a1e2463e87d5155202c424f86e306111f560f680bf1af11e263b1876906f217240f680bf071a05ac5b68101189a175c1c3827f0f0b03e4554427f8ec61da41bc85c903da02fc1c6816b16da1d9464b8767192a1d642eb85d10a1e0b3406180c1190e057c24184f30ab61a6c35b86e30bce1e1434684a5181a17b4129827e8f0b0c7c2b7871f26421b3a24fc7650ec6) (ReplayFast.packedGroup 6 0x117c46b438d8aca0e32440c75f1a81077628481dc83db15a40f647bd8a121ef213cc17704f11d663ae875890fb05d463248358ece4b021d0c39107411b4e3af86d28da31d7c368413d82ea04f209dc17502751cee3ad873a8e7b1d6c39e47378eb61cda39cc75b0e71024e0bc809287370e441cd439f87220e7a1cec39107391b3e3af86ce8e3b1d7438e418d830606321dcc39307710ef61c983bc831f060c0c7409982f2026204ac179012919c63b0867081e705dc07940ed82ee03b2077c17701dd03c60bb80f08e3f1d7438f47238eba1c8a390c75d0e4119b63b0866c904b20d441247d3906a1f4a43ac88d10f9214e4468874904f223442947dd911a1f72002c8270009205641388148f67209c3d947a9904e1ea23e3c8810f8d1ec644087b08f4f22043d3485f9176217a42cc8bb10b1202645d8808900722ec401487391b221ca427c8d9109d21ee475887a904323ac410487991ea21e244ec8b111851f1645887c48f4b22c43d248999196229a3c8c8cb0f21223e471889e91132384460488791c22272313c8a10c4d178e44c85e28b83223c2e0488591121702441c8870b8120c644285c0905f220c2e0436f90620dba3bfc82f06dd00163bf80048a6f1d742c586e70ac614da23ec39508f912061ca848082c305cc0b0416382e6058a04bc179012d31360c39250849f061c12741ab830a06aa0d4c18503510efe1c983be82cb05cc0b248af8c4a22ba415c5a7105522de3b188b68fbf1d943ef48b9830222e23fbc1810fed00960bf802498930c8c97a486f82f221ba1ffc56507fd30f60c19306987314649794ad385ae2b4a615c2d7257929465288c70815b060405640a78302029a055c181015502a60c080a8828b05f40a2414382fa050a0a4c17d029105be0bd816e82d705ec0b5467b8ed219ea33cc7690cf130a63b0921c81fb05fc07e40f782fe03da07cc17f01f11cb63b2872c8dc31d9c37047578ec61d5a36fc7670dbd1b763b386dc8db71d9c36d46d98ece1b620b4c17b02d105b60bd816c8eab1d8c3aa47538ec61d4a3a8c7630ea11d3e3b1874e8e571d9439547298eca1ca2393c7650e4d0fee0c083fa81b705fc06d4c25865e4b4a416c36f105a1fe646c87f8983f1c44386483386de170496c8832905320a41b74c1d86de20d44194c17830a49a2457c621237908762f1922b115d085e10b837504391dce10284330ee52aae3128aaa900b23d44024b018d7a0ac45804c118cd2290a607c18724e121a60c387670ec61af41458868976f1d9c3b185d70b922eda434c5e3113249144408a7b10d106b61c981850c4a303c0d683be981f18941c9818502b51dd631287310ee906b652881ac84ff1d943b1827e981b1c4c6fa4bef8c4618946fe4bed8eca1d8c2ac867f0e0d2f8e919880e97a71a446444bcf8bd60a225e5c4c9077d2ede341922f0d792e561c983951ba12e4e1bc8387056a1d9c2eb85c9103213dc0af8c110d3a305a59fcb3f00c629c23b9c0370ee52e4636386a6971f15542054b8b8eca1d8c2a9870697130e4c1df86a71092233645888cc8323060c0c848e79162239a126c55904992e0e3238e0696f32de46d74b7f8ab21c1a5bccd91097e362a554c76715522de2576c71300452aa63b38aed19062aa2128c18704a10eee1c983ba96f32bb462d85f516fd2dbe3b4876500ee32343748c42912b188492b484796d2211a29bc5370e7621f444688fc88ff1894389847f0df24a8444a4b6d87264a3c9104b69919622ba472c3cb037218723bac6fb0eea23925aec18724892d5e1c9818503592d0e0c38bb6962f2c5c5ab8de0962f2c5c5a14b579ba2130c69b4b17897e132469c4aed8ed22c5a40ccaed1a56206414b8d6e94fb1da43b3876514f92d0e6f684c11a892c5e5c48c8318b12c5652887690ec630e43238c3c96270e4c91d46ef8dd61bbc0114afba4e61202434c86909012bb640c8295053234ca565c7ef03552aae3988652915b238c4564aa98be62e2a44dc89b0bc529f66498b8f0bf2317253dc6f10dda008a53bcbb90dd22f2a528c64b0c9201da476c18525311e56031806516591dce0a78073000a1dcc3ca47bd82ea02c416480f28f0b03cc1eb87850f79235e114803d260122e611e80a8916f167c3ab43fb88ea091405543f987f217541fd486d88d615cc2ef466f8ec219ba415c17f01ae05ba3fbc47301511f7e2bd872a829705f40a547d1847a07ea3ddc68309191d6618f8720876f17a41db40db81b60b4c012461f8a26168c23285de89371704628816487ff05d418a810902750e360ba858d0206031c0b0853b183e1f7a13cc503018603ba09fc179007e15b409f415d84d609d480240fb800a4a4c08940258a2e03e2011c2790046001c3b287630bae03ec2e884af19020e341c380fd1556009458b80b1194100963b187650bae03ec2e884af19021d9c64c8cc30d1e303c01280230072176c00983ff07ee318c30f815d17a629f4025849a84f3008c003827884ff19fc38442798eca1d8c1c685db07160e040568a7d04f207ec3b1876518d62f4c020827e84f3176c07d85d1085103ee01187650ec60e1c1c080070022003c07d828304f21d64607826d196503ee3b18765070e008c0078007002222dc43685e914a2294c3b4876706f203ec14582bb0d06185c30a882b03720f2c2588cb7194e)))) (q (q (ReplayFast.packedGroup 6 0x18c402486330ec60e2c1c08b2903ee07ec02785eb024a1e0a60acb8b01c602141bc80ff0b9205ac3208db706f20e041848765035a4dc45aa486799ee4b7a042c15f26ae149c66092df0856038c5c5838106f2305402d83091b461104042820117da4a2c24f81b510cd4a2e6988d4f006e4a2a9abccc108114b7e2aa84089983057c67b8449198133de2ed85e502be100424680e30ed21d9c3b185d70b920f1c27b92df0d7a06d45f64c159b46057c2248cf697af2d3459e80c5151d1e7e92483a082bf2e2c1c08379171e0c245c792871716057c0d6c5e50ece1d8c1c5838707020de46d18db7093e219c1458b930f3e1aec3c68d8b096206b46b64b939726367258ac6691b29057e0af8b1506f24a1c1c59356972736dc99e8aed95da36a20afd2871b45038e5c5838b07020de40af9287171e0c24071849f001e08646d18b15962a2f5a071c15f01c52e0e210840682bf2e0c274815e970717943b387630d76057e3b485db002e057c00a8bed25bd038e5c5837907022e3c18488670bca175c2e880e3080e122440cc3a7095d057e5c585e50ed21d8c2eb85c9070e0e041bc8011001e2fb415d84f70cbe12342aa830910ce206424f8b9302be30545c18bd48e371c6c41943b989620ee2657cd6d001632ba9bdc48f073d07c634e81f091c30a5c4704cd39b3a357c0f58cd29983001c660537991a623cc39d5377803213da9bac16105da17029b9c68906094dc63898da8a6df3c7431f536d986a1f6a9a1c1bf035134760e6819e98ab09d40c74c53a686370c24c8d1c96fb1da43b38c5516fa17d4629536b835e1af29b4c78d25714cee99d824e8fdb06fc0c687ed03514d9e145826304b94d960dc9292a6c70eec6c5533da67a368a9b0c18317d1327e64f83be97db1da43b1838b06f2085410984490cb909fe1c0837904fe2fb4181535f839a2a82352c6c70d492e2e3428b8aa6bb053c039531ba63606429adc7690ec6110432e535990960eea9abc219002208529aac40d073935ce6de878d1ae54d4e3f4818ca6a31254650534f840a06a29a6c0370ef54d2e24a847a97d320dc1cf4b6f8eca2dbc3238be917b14d2600b84f297d3191c5f45347830e178a9a2c78124412fae3228bea9beb06149184be98dd22fa25edcde5092a37d25ebcbdb17ad4d0e24a8d9097b71da43b18bdb17bd4d06312933f85262d726f7cded0e6237ba94ac38b070e0e041bc92951ad94cf66db87311b5d2f6e3228bda8c87190c2f1533ba4de4a0299cc18d0fc71f8c91481aaa6272e6c0d54de397e623ea6f0cde31b9a0f446fd472187a21c82391d32f07751c861dd8de110851b361e893128ce308c4230831f0ade05d447788bd0e421c8c33686710d9a1cd41b753378cb61d5a99ac179110a220c61a831d012e0da407953338afa0c940a45331865e07ea996c2390cf54cae00c8216a6530d640b642dd805e0b7407e53278a3214441e4532587ba0eba991c66926433c7431e531d8d8e17f298cc3cb0c314c4693d8480a61f12fc1df4be397c6487a986c4c308f94c1e247852709154c0e0848046a5fb0a540d552f385162d72976c4b125d7123c244482390ea208a970c48f0d314b661be838305054b5611d81faa5a70a5c128522f865208cc1c74cdd8e1e1c242ba922e99b7337466d838ea59f125434c52c1852a487a95ec6c70d294ad623692e8991f1a1c13e8c8ea547147407c5299847e19ea949c26303414a3e14a8dc1835606e46e05271919a1fca6e0cdc1034149a638d8563106535562618d54a4cb12fc1de525da59e1cf233ec5ed0cfa090c92dc23f033d49562939280917311bc45c525189620efa927c01900263d3a923c83f07414906920818ca48b1c343848357116d48ee3878707246b0c9c396522f865a1cb215ec2d50db90ae615e8373057148ae1e8839c896f0f3c25b83bc98cb0a6491086a90402319278dc299052a3c6a90ec2df0db940167168c3d1c35152e2a0854b0bbd3f862f483df07593f6e386872d06e21d5a60bc299182d3c7645188909c0f1a142464de1a4920e723b6c76d0739374642583be9b83098c90f4d8388da19ea6bfc4670cf517fe33485fe9af304940be81410bbd35be24c847c9ac30a5c6664d5787e24b126aac29901a5351616688329a83118c1d64d3b8026005c78e4d398532488269bc8631a671eb40694d258fba0dba45dc8bb119d345696b88f89a271a1c670485f90be22120adc15b0779342e24783b09a0717a496283ad0a2215e42ef4cfd8a2a1b72675c527090133862f485e6999b09ac90f4cc38796123c1d74cbd8d4e17e40d54cbb87a20ef265bc6a70d4a1d6c1a18cb391961cf2653c6c70d2d328645d85e2993f496423e4c9d819e1ebc9444c998ef6325e409921e992b12541d04c8f85f6097a646c885191729cc1eb4c89a43e02cc23e4c8784da487a641c5ed0345320623780aa98fb235498f871e98ef22244064c73884e0ec2638c263033531ae1aa816e98cb1cbc3324c63892a12647ed4c5fa23e125c7f04c5ba4f61fa262cc26911c5314624c826d08fa49bc90f48f5892e22c2475c26b11c7487c92a819091c3224c46486a691b30c8c0fd48d7892a11f2465c88b11f9230e2f683b091831a1c180825e917749ec23e48b188fa229e93f83a08f0b14343c2413982ea04e2450c33d25f9227e0c3924e911b) (q (ReplayFast.packedGroup 6 0x21a601b935c90cf2ec431a8c0a90331c4c6ce479f8fc2063a13fd2d7110509360c18d5e843b0874555421b892a0e7a0d6d25701c72e6490f40499032086c07180490bae17441c5838103ee17b42f58195094a093443381ad1b461da43b185db0bae17249ad865f07ea13bc6ca8aa926122c5a126c0e3043620641c0838b03ee17b42f581950ba2175c02484a510d217943b487630bb61724126827f0a4e4d6c32e865f07ea10ac5f6879f09de4c2458b8aa9251a3752434c5db0bae37f46e28dff1be24d6c24a83f51bb60f445be48678bb6175c7058dcd1c1e37ec9ad849507ea37845be427f8ed21d9c3b28dc71c0a37cc24a871318f631fc2fa8b86849b20641c58381081610ac3b187650bca1c1c2e881f70bda175c02484a50bd6086c07187690bb6368c6ce8da916e636546db935b0cbe1c4c3118d8b07ea319c5f6824d144e09fa40cc21b072a01242f287690eca1d8c2eb85c910324d6c32e865f1b1610ac5f68d9d0f3e13bc5bc83bf2466219c29387071b6e188c4498a33133218cc515486790324d6c6c587630ed2197421580490bca197c5f6879f16f24a3410d481981c6368a0d6c5e50eca1d8c0d687068f3f1d9c3b185d70b922c0213fc023072a17943b387650ec6318462b81f10bea49ac9b58b80849b17c43b487650bb6175c2f683f518ba4d7c53e421b80923642071c0491b22367431080e304fe086c1ca87690cd21d945219231113218e420685e50f3e1d8c3b386bb096221a41c5838707020de42048527049a4ae23cfc0e30dc619045c9478d8a4e1be213fc0e31b3a086c3718641172619a403b86e70c422394126c7670ec6179435d84b10f1a489c1ca8afa8437038c1268d9d0bca1d9c3b18d950bd2086c31987130c6e01dc6e487311c1a1aec25888668437038c01187310ba236542eb80490bd212942f58395049a367431087690eca086c7068dcb1ad212540c18c7b112218d43cf421b81c60e546ce8621009217943b3876307160e1c1c083790d7612c4434821b176e4ae210dcd9d0c42038c1ca85e50ec61d9c35d84b110d21af41458d950bd6086c6b38dbf03061e3444d8d7504fe4d1210dc5e51b3a188407183950ec61d9c35d84b110d217ac2f4821b170a4d446dc421b8f1a09fc10d8bed0f83008c3b4876517d62f9210dc27f0ba2175c02485e9094a19043b2838b06f2110c10d8c5317cd09fe5288443252909360718d9d103209fc07180491b3a206401187131bd21f042f287630ece093435d84b10bd23724433c8f51a4d20660248d9d01c6206412688670c4222946f286690c761c4c6f448a58092367440c86210bd217ac6e18de91aca0e440c188910fc230f46904867809222ac40a88a5245222643b387630bca1af414580e31b3a219c6de8d73176e49b40098d0090cf18843b48765030e48c41c882511b861ba42f48a450cd2379240cc24d01c63674310886710321b9c31f8899072a17943b187670d7612c41c5838707020de4434923126d2489a40cc3950ece1d8c2f286bb096218844fd92271152206499048a98ece1d8c2f286bb09621884454863f0e2635d24fdc78d13f520661ca8185103122a698888a893f717943b187670d7612c42408865113218fc472c7670ec6179435e828b0d7612c438986e9181e36fa433c40d01c6012420484070bca1d8c3b3824d0d7636741c5838110ce07dc2f685eb0332065490d88e5162a17442eb84a50ed21d9c3b28c9318f6302c53e8bdb0d1e4772472c5270ece1d8c2f286bd05161aec25887130dd2303c6df83c7176d219e20680e30dc60124203824d1b3a1da41c0837910ce18c43748bbb060a1e345db8bed08864a545c64867881a102429383950bca1d8c3b3824d0d7612c43b48765134e2f3440cd3110c8509360718d9d00921b8c12687c11bde0e5439887650bae17441c583811c1a1c4c40c85e90bd6372c252849503ee2f1a40cc6210ed21d946fb86690c76290c78e47c180ee18c4011424d8c421da43b3824d0e62008c389827f0bd217ac6e48d670722060c44887e124920634472839c849b37b470683950c421c4c31f88a9107e09342f48c951b9509363b487651bee3044126427f80ee008c3348c0c849b188444888a30c7e1c4c70640e38bca1d8c3b280e30e0e36da071c24d01c636da126c0490ba217242ad824d07160e1c1c08379195d06b63b387630bca1af414586bb0962149c02487650bae1724384824d01c60b8c0d684f104fe1e346a48d2b0f82004c67747c1829e00dc08c87c101a506b62f281ad04fd1e0e0c287ef24d906b63b38763055e1af2071c5e50eca1d8c5bf404980923672042c3bf0f3e210a024c5e50bae1744071808500922e2c1c08379061206b46db8d4f1b520e043b285d10e2627f44fd847f02064bfc57c41ad97160de41c08309010a19040d6415f8fc20642071c55525be2064245404982be038c2e48379182a01243c18b2917161da43b28b6b10ce15545b186e71b6d219e3b4876516d60e041bc83091ab21ba45a84783982a353c02480850c8e1e0c0af80e3171617943b285db0bae17442e4838106f2155496f81250256219c246848b060a110c27b83a70f1a10a45f6804f165e18cc58e478382be038c2e483791651012660a80850c82057c07185c906f201dc0118631009210043c18b29810605ba3c1c0770046) (ReplayFast.packedGroup 6 0x73c30d4bbd829e04bc4954b95829e246a5c9c389030a0ddc1c2837f1ada2e2e0058caa967f2cfc1d04b8590d611f25bcc40d07412cfe93f9280954f13049464a79860a048a537c18114f205ec533806d14de2a9c0608b3f017e0e141bb81b505752a9e0c0817b02fe2a9c52b806315212dbe344848895f711c433c4aed8b4e05a2550c0d3077e29ee3d9884c94a314444ccc5a3050123a63a086ba90db1a1c12f4867869e1684090816a906b1a1c12e481f830a0a4c989481980a6205e19792fe8ff71acc15e422b8c6608aa3e0c5150dbd1da627487678d0212223b2c2df1069035606a80f88ec70b1c34686ce845708ac33646ef8b4a0d5c35c87528c3f0cc439545df848a02b22edc52301f1175e07c80fd076e12ac25784e90d0215c424645d18a461b822e4c5eb0339152e1f6861a893f154c204438f8b9e17342e18011003213dc278868107160e1c2bb857d09150e2e2b9857909150e1e02b8053047a02aa1c0c423080d008e011922e86f3008c681430d804635e2185c0230a950ac6011886c853b008c30f428780464bba142c02325ed0a0601185de849b008c1c7407786160dc41864049850e0dec14240238092008c5c587650ec60e2c1c3838106f236441ca80771b5e4ae412685270e160b8c1408d8b26b6368c911926713310a06011824d0a4e01241c083790eca1d8c385840b08560b8c6d4838707164ae45c58d9100ee36bc2eb85c9076612fc277828110920efa140c7670eca2e64613824f08fa1a3c5e9424d9b3a008c5c58d9100921fec03b8395049a2de46c58481184e495c3108da3250e10ac946424d804636a45c58d9106f20e041c3838b00921fec1ca935b1b46488c2f1927b2502126468c40498046012495b40778046012495f40239b6e2944140935b250e10ac03b8a7b1b16008c6d786811b224a3452880231b5e1a046c8828126b6362c3b487630cbe2fb425884c1102e34c2011c281250e4d6c6c583931b6e01dc53d842b0d36008c6c88b7924f1008e528828126b6362c94383931b3a36dc03b86ef14f610ac3b387650d1236a43fd849f0e26224c2aa80232466324434e83be80ef09346ce82b100ee17443fd40778562093414e8db71b3a188c1c08379112648cc03b83050ba317242eb8a5105024d6c34184ef1b6e1da43b28da916f21c4c64240779b6e367412680770ed21d8c140865f17da4a1c9ad876507160e0462586e7188610046198637177607dc2ed8cb50ba2319a158cd9d049a29446db87690eca0e041bc8689060a4dc4625429d94a20a049ad876907020de45ca937313e909366ce829d049a0ac4140935b0726362a158cdb70c4601243b48767056218541e588932466176e140928708564d6c9b142b1853a0a04943842b26b636dc0248d9d0c4636546af8d8b03060e4c449889124661f841dd83cb18ce17dc1d6842119a6063214ecd9d053a07a43b487630502197c5f680490362067a14ec2b114a201243b2838b07020de440f85db0ba2149c204842103f60a745de45db8bae176c52887690ec60a0432f8bed196a4d6c1fa80490eca0e041bc800b154230bc1828257036206822e8ca510bae17443e088c30812121425447c1850229449438db700921d941c5838106f2100421081fb053a29da158caed1b6d0a760d1825706090a066d48db70502206401142819b3a294499e86830ff62e4c1ca8db717de49cc5c98a51267a1a0c6db828105621c4c6df86e70dd20e545f787670ec6120425892f30d810a06528933d0d061fec6d18b93072a36dc40f829d050229ec3e08642903f4dc46db47fb87160e1c1c08379030e4ae23e0c4b126210ac61588da317260e546db8bef0ed21d94521923111322da431c86510e6b103435bc42b080d0ac614084b1053a36dc53d8da317260e545f787690eca191c5218afa8503294499e8683053a36a46db8a7b1b462e4c1ca8bef0ed21d9c3b2876307160e1c1c083790d820a2c1408d950cd2290c649889b0bc6205493d92b9243e1a3c9404281a67a1d8c3b386c114a21a0c6d1837900921da42ed85c907160e1c30a8281042a0acc3e0800f11d10a063b387690092185c99e87630d822944341829d1b5236dc53d8da307020de41828b93072a2fbc3b2838b070e32d40d781f7170a0a043e08b6f08022f84433864724ee324a14ecdb71b461cd4399838106f2294499e8683060a2e4c23b80490ed21d9c3b2838b1896191c322866917ba30ec10a8219034a016c221808716aa0a7435b81af0562310430b87fa853b1d943b38c4f0d361d8c2eb85c90d82306427882c1017e0a740b287dd103d2e4e5c98a511b221a0499e4b9394a236dc0118b930d0237a43898de6979b081493148678ed21d944338bf8976f22945b34b8d82062be25c3c0330ef52e065ee8bdf0dce2f625bfc69925022df693d88c494a301242f347c194a21f025b9c421076d2dae0dc81a096b7110c2054b2f8722490a594c68909192c9e2cc834925f12c861a4873c963b12544584837906e0e82542cac101822a1257fcaff16b604046184b178aae049258acaaf164e04245904b01827a2b2e4378c350f9d2aa60dc8600906f060c41b4a7d859a143c368866f17e6236a515c185159527ee31b86f8902f1d9c3b18816933300646b648e58526487a455c3cb077522a636386691481229662381011621))) (q (ReplayFast.packedGroup 6 0xe240bf811b0eb62edc6ea8b4f14ea311c5798aa30b3215bc0b281f1045208c4116822514ee310c5bd8b8125324ba430786110cb231146168c370a1e117c0318885266a30d4097809283e305f457985d306fe1b8c3958c470ade0c7c0bd8b4f0b320d240bf8aa3030229d43ad81710bba0e246f3836f183a23fc46f92a90d3637a462192e90be207c4622860d185a117c286883283e305f457985d306fe1b8c3958c470ade1b940bd8b4f0b3205fc551818114ea27cc3ad8b9302e21a742878c3f11161b4c22f84550e2630b40f88c37078237626f4c171183a22fc0bf8aa3030229d42ec838508c2340c41985f10a1e1b7c6224de782f62d3c2cc817f1546060453a875b0bb205c416482cd058a2dec6228bf71bca310c2308da90be2184c3378c2d117a14344454de58bba0e246f0c60f25d105962e9837f0dc61cac0bd817d02362edc6ea8af3188e0c7c5a785990692060453a875b0bba0e24320867b1886191c1188461170205fc551818114ea05ec5a7817107120ddc10a821900b6059460981af16f60b246edc097186a1dfa0b2c0c1057e34940b24bb782f605f437886e9176d37560bd817d0dce2e365c68b549a4f0dfc1c481f6979f0ab4341825d0d060ab43a08d270d7a4aac16d85150bce2f3c3704dcd8d060982693c2fb1a4e0cb412d4dcb8d0e09844368357059e0aea6e4c4bf1add371e2bb92fe94af295c7da4c5f98c6317a6e2c577102d370e1ca83911d2136fe3e1811482b70e4c1e8815a9b7b0b6428e80fc9b73141c34586ce9b6f03842d3816a9b5f13fc2c785c0809f013c60c4da985b61b826d3c0370009368e0c280049b3b060c61e82750bc6365631686989b231024231840a905720ac28b80d706e603e26c5c5ad0ea530ce2b987b708d630ca6bcc25f059e09826bbc4210809359e2008c3094a3118c342838b0d0a381c528848a9a8712849624d35892e4a02671c621112120de1c8883699ab15fc3934ccfa462332e5b492e2998f0e5493a477187be17a430c41fd8ee2218a02ec1eb03190006000840115d207f4007805d000210ac6b38527251a13046974ae9830205f4029405d80ba07f40098d8680bb06040be80010802014a000cd690001000e3a0865c8003101c206805d030205f4000800303fa21446c08cf3006e35346cc8d930ab236cc311889124920e741e88a719b0e29be0068caa80bf1884991405d830205ec02f820100ba0224679405f9b22017c00781fd9af2334202fcd671b163644203840d08ee17642e5852709e6017c00983c91af20f7c67189c519a9017e2938d671b1636440fe80110bb2172c6b3847709e6149c5748d95251a35e46658cc700be29ba0fec18102fe07f453880071b2a1204431923324520ef41e58031037206a4667803319d907f65388d9508ee17642e584ef0902218c9148d351aee33946a181fd244134d66518d39194929c61bb8385057611dc2ec85cb09de06040be8cd91bbe34d46b884c3053229c26cac4bf0982350a6c8c407081a06040be88511b21362e203840d1b1633846c8cd670a4e36044e28da69b17359c2e985cb08ee19fc2ad867f0d0605ec0be837f06ee29e26bcc03319e507f60c0817b02fa05fc0fe4ae999b200cc67d4a6589820a4c628405d830205ec033806b00ba2992542c3cb0372186a0feca85007607f2538ca7100762ba26bac713093a09d434c4d679ace35a46794d73830205f40284d69800e32aa6b3c0371a9a15546c74d658d02179a6afc71326dd356609d816117f61f226a7c31d028d35262cc834902c534c618f871e9a57030469747798ef20942693c68705f61c2250ac4691429348629a848094af3bf40a78fc683fb299c0608a5683f307e41be81fc9a0708c4230866e89f30b3428780f1259a025a27ac4f90b8a13d2680c061068a059267bc2cd0d9d33be2d6816e99a7224c46486a899831a24669826125660d3c0b684e31981334e344835517be05b4660c5a1091932d629a9280995f1b0c35e84d90dc107ce0f981f504991f7e19687de992b110c2034c938892101a648c4c108f9321611e819e98ff11cc0554a47830e319c5234c7b88ce19e2633c00b1ce131862f681a0936f1ca439685c30aea1d5c387495d86ba16b40b6494f86ae1d52486c6c71711241e483895d129e2402483c9b7120e01b448649b780c2253c4db4c5d839e17ac16d81a0948f061c0c29134942b08dc03f80a8938b125459f49bd938a291c4de864b1429291e3238645136d28762cf87050ea5271650e8a470c92271262bc51f0a361eda526c35b1499314e396870a989f0d5c3a94c4b86a21d4a620c65d1877199411c92e89867166c14085130a221eda618c5ed118610241d685190b3a15c4232828097cf166c5f3494f80ca018c4a74c2f8e261a6260cc581029530562be814a85af068c16b819e96fb2df465341d783ae0682507c51109ed28262bc8280934f067c19481a0933f073c0cf498f933e28244c78633141d267e4cf86350c62269a4cfc99f0c6e290a608c6bd0d86303628a86e0981716a43aa4bf9864a0142526c5a9266d277e4ef8a2f0d46293216ec52105b92fbe2ce85a309192fb61e8839e97d7154c703482d83060614164882d03852f9e28982b097cb0c9408f92fe97c3107c1ee828097bf0d5407085a702dd2f7611d832304992f6e24e839e97a7) (q (ReplayFast.packedGroup 6 0x404534822d062a05c42ee83890eb60cf42968c1d06de04bc47f879d013216d4230873d16c61c5e320867a86c705ec08e8101030229a453b816502e205f41bf85d30e2e1eec1b182bf059a2d045b28de516c61184358811b159e1a6c3598b610b221cec47e888b0e5a2a4a567c5d905791ac62ec86b105791eee08e810102f605940be87bb06720cdc19e8b2d1682046c0d78ac3159e2b5c2e5838506ee1d4c15a8adb8d0e1c3256bc7411b652b3e1c4837704292b0e1bf85d30e5929762ee838911e3195c33d47bb823a040438b818102f629a40b2817102fa0dfc2ee85d307121eec1128231165a2d8c33d86110c82196432b8b5916be046c629845f0b2a1cac39e8a9311951eee08e81010e2e06040bd8a69062a29dc2ec8171028e0dbc18e879d0ec62d643dd876516c91eee08e810102f629dc0c08a6902e21c5c18a8147063a0dbc3ce876316b218445b18c1d11e20dfc2e9872d023a0c54080816502f605f41bf838915262d9c3ac871f0d1a18cc59c8c21162918462ee83890c224ba23b1c45f0e3b03cc38cc12f01311c5e0bd87610ebe2d8c6f28b64823b05f41bf85d3023a1cb45884567863a03ca296c22d0453353c07941f18072026208ec17b02fa2b0c19d818114ba29dc2ee8711062e07c458782cd0a1e14b438585670be20474114822504622b5c56f8b0d0cae4a6208ec7110a1e0b343ae817d070a05c41bf8c1d11be1b4c3468ae5023a1c322b3c711059a143c296870b0eba05f40c08a5d0b9605c42ee838906ee4ba4586823108c230741b788df0f3a31a42b386d1254a1a6c32087568acf23c4388870b02ca159c38e86c71c0218a633f870c8acf05f41c485dd25d22c342f98afd11e2237c0c08a5d08c2143c166875d127e05ec5618165172605c4318862915fe159c38f85c10d161a340ab8153113621bc07787a924c1159e28785d90b9605f42ee83770e32159c67b8b050d360e8c3ab83f50a671104205452d8eba05f40c08a5d02f62b0c0b285cb02e217741c483771c0614b43a9811b0b3214cc2f892e9161a08c4334925c8a6705ec0be8ac30b321d740c08a5d02e214cc586823108c2307441988df0e321b4a299c17b02fa2b0c2cc875d030229740b885dd071219ec320873d11f223f447f92d7183a1b4c112871915be222c32c8455160514b63ae817d030229740b2817b02e2177434d852d0be21b4446988df11e63074114822504622b5c56f8b0d2532195c3208739023514b634d81651c061d740be818114ba17640bd81710bba174c1c492e91bf22c3433482310be617d43188633183a2bf45678aff15ae23fc46f87391b721d8c08d8b0515ca30ac1d184a50d06098435c87ba83e31c440f8870b02ca05f40bd8ac305d3331400380091a22053c6a341f18bb20e1436e817b02fa2b0c53b817f0d621abc57580e51a5505962e5817b02fa0ddc0bf86e302ca1d4c0f886b10d5e0394174852d14ee14cc0808b0715d6031c697453382f605fc0728b4116c20314697452d82f605fc07285d306fe1b8c3958b4f188e30fc60980c71a7a1c4c69f42e98dc6172c1bb87530d361d542e9837f0e5605ec0b8817f0a5a14d429982e906ce2a0c3ae8adb02061c5c5eb8b4d0a062bde4418873099d2b6e0bd817d156e2b9c57880c1057e140c267871590ee4c5407842e982f605f438a41f182ca174c1bf86e30e5605ec0be81f105d21c5608781090dda2b22174c6e30b960ddc3a9869b0eaa06040be8a8f05d21c5438b810314b6118422a8af50caa2bba38ac3670a1e0b342e9837f0dc61cac541875d0a6614b40c0817102fa17741c486e5111617c446e92e90d9e1c5441988bf0206296c1188af4917f06040bd8a6104622d42174c5d306fe1b8c3958a8306ce172c1bb87550c821d4c34d88bf05d12a3e0bd817d16a6040c57b4a8382f605f45c648bf830205f438b8103068a296c56e84610cae2bd238bc18102f62984230845516a219545a4436782f605f40bf8a8302062a3a174c36506c60d9c299852d02f605c40be85dd0712143c372888b0be2237445e92e90d9e1c4c3368b5102062bd20f8c6e30b960ddc0b287550c821d4c34d85d306fe1cac0c0817b02e217741c4817f03e24ba456d82e9169e29d46238aa3188a310c3ae831f059a143c11884610e2e09dc98a8c1d02aa0544177c86f025e03ba174c18102f605c417482ef14ee04045b28b6714d222fc5b14adb830205c40be817f15e62c445878a5d150e2c3417482ef117f1d74166850f0462118460e871791be22fc36787130cd907c637185cb06ee05943a9869b0eaa174c1bf872b02f605f42f881f105e20ba4177871715b62c3c0808b6495b729dc34d818102e205f43af82cd0a1e1b4446988db11be206c5f98c1d17021b945db81010b2e164c0a98a5d16062c1c14d82250cb61ae456d4bb78c8206040bd8a691a0608945b1865716592e06320818102f62e040808a691a0611545b1865516bd2e06320818102fa29746818455161a195458147178ba60dfc371872b02f605f45498b110e2e3662549c1010ade2d9a53bc17b02fa05fc5498101150d1b963af82cd0a1e09fc36841f18c8206040bd817102fa05fc5a78a75188e2bcc5518c450eba15bc166850f0da2236c46e8bf31a06310c32a8c370b2e115444541658ba60dfc371872b030205ec0b8817d0bba) (ReplayFast.packedGroup 6 0x51c08e836702a22a3c287817d156e15940b881330b820b340c0819514c107c60a3811d06ce0544547850f02f605f40988ab70aca05c409985c1059a06045308159032b22fc0abd31504ee1c72099c11d02a22a3c0bd817d026205942e5837f0ba60e241bb85870b122d345a4815916a204cc0f8844102ae1cac70187531bf22a0c31986b50bea2c542f38b19032a07da0abc7410bb2172c1bf85d309de1a140ab41f18b960dfc2e98377038904ce098817b023a16245a481590b0e2d342e5837f0ba60ddc09981c58eae1d5435a81578e5a1c32099c5f1026222fc0bd8b51023a0d9c0a88a8f0a1e0b340be8ab70aca060453081650c822b0c6818a83117a22d418f879d263e04cc3ac868b0d1a18c43198b4b16662d1c0ab8b1482b317741c486550cf505460a3817b026204740be8159038a05442c3858b169a1e5408d414782f604c41bf85d30eba051a0e2c17b026205f408e83670bb20e1428485030a1a2d2c5a68b450f2a046c0c986e102a622fc0bd8b5102b20604530838906ee17c43098b19059202643cc879d0ff222f40e2866f034a190432382151655064e0bd818114c205f455b85dd0ba600e401f866b168d054e2ee838902a505660bd818114c217741c4846108be2d445a281538c1a4ba20a8c11d02f605f40988ab70aca0604530836702e217741c4888b1062170447787fd254e09dc98a815116a24ba46f2860d16322d1411682c90ec5054608e817b02fa04c455b8565030229841b381650bb20e141bf85dd0ba6199c11881510e5a1b8454185f10eb218c43198b47162a054c5a5815716660b143cd8763007219ac5a2415782f6060453081f106fe17742e9838903fe10a42f58193074618620a9c17b02fa2adc1bf838901621a4443e8b33007207fc0c4819316320b240e3415182f605f455b837f0ba634c40a3c72d16a904c61bf85d30e5a04c40b2870b05d104de1bf85d318a504c6098818102fa04740818a5b0b1a05942ec838502f605c42ee8389026e2bd433d8a5d0caa2b0c56e8aef0112051c541822500c211546838d110eba1d0468786dd1a1a2a3c36486cb0e3504de098817d023a040c1b381650bb20e140bd817f026e05440a98a8f0d621e5457380e50182351c3a086dc82a719040c0817d0206296c56e806108c208c43b08935021a16341b38b9302e2143c0a3888b105e202c45e8bfb041219bc68085f501824c4a0a8c11d020604c42e5837702a104de098811d0206172c1bb813702a31d5c34d8151151e051c08e83670a1e0b340c0817d0206296c23082310ec204c42c6817106fe174c1c486e5106617d4566872d15060c4c18c8c2115c105460c0817d0206296c23082310ec216341b3817b02e20dfc2e9817f0d621e5457380e515e2030415f8d3d0a061cb469f9269150504de0c0817d0206296c23087610b1a0d9c0b8865b15de018c0a38137151e1ac43ca8ae715e20304281849a826f143c09b414782fa0dfc2e985630e5a2be209bc18102fa296c23082310ec205c42e08277012d04c60c0817d023a040c52d836702f60d941a4815502a20d141a0811b15ba2b9c52e86b115ea2a3c23084f8823b05ec0be811d169e04c4621813706920d1408d8a5d17b104de0be811d15e605ec5a785dd071204c4621867b1586229418f856f0c8205fc5518147188a143c1668363030229d40b28171026e046c2cc873d11fa23fc4458c1d08aa089461b865917b104de2ee83890cf6060453a817b169e05c452e865517b230dc112859708aa20ca09ac599164104ce63e86d2826305fc08e8aa3028e311428782cd06c605f4579818114ea05ec5a781710462118409b8133026204d4980413782fe2a8c0c08a7502f62d3c0aa815109f104ce0a98461046220cc1b78133026e1e74634886f029e03ba0a9c23102b2055c0a9836f0f3a31a4177414786c604740bf8aa302fa2bcc0c08a7502f62d3c0b285d9070a05c41bf85d3028e0b2415f8b7b182637943588c430236118439686dd0eca229434d8c2d0ade14345934363823a05ec5a7817d06fe174c3ae87ba828f047453b8a6906c605fc551817d15e6060453a817b169e05942ec838502e20dfc2e9838906de4b940a3879d0b7e4c7c3fc8c2d0e322dec39686e1114a17c4306856f0eb2071c621818908c218cc04c8bb9007207fa38cc11d14ee29a41b1871894ef05ec5a7817d06920d0408d86b1182529a60be811d15e605ec5a7837f0ba60c7c3ddc72d11491c660bf8aa302fa2bcc0c08a750bb205c41b785bf0eca30b22dfcc690f3a14343b14363830229d4116823116f63794621411d82ca06040bd817102fa29dc08e8101062a29a41b185b30b7e140c286850f16c22d645b287190f2a046c3dd8a93183a08b41188b1b0c222d8a549c5d902f60b243b28b1a8f7717641c288ff0e761a6c36e47958bb20e1435786dc8e3305ec0be8337067a2d04358811a86c705ec08e8101030229a418a8a7702ca0e140b8817d06fe0d8c58d822d05921eec08d879516c61d842308719066e2d043588b650bea2a4c9808099015e1e6459c87f90ffe215a549c2c9045a05ec0be837f071200e401e812f162a03cc0ff87b903121e1c42b4719859208b41b7852d0f3a1c623cac18102f629a40b885dd071219ec32a8a5d16be022459684550f2a0ce464d8dda8f7729dc164818102f6))))) (q (q (q (ReplayFast.packedGroup 6 0x179492b88e71eda3da47b08f6509161c4c3c64a938bca097496e82a91e7a2a4c551c74114ea3d82549ca8308122a3c18485551ec12a3e1be8323064a0c5a541c40d14ee20da18bc409080e0c5c02c4a758aa6127c52ec423247522d64cf8f4b030a297445a83970bca287412e92dd05460aa453a8a779eda188c7b24a7585f633cc7af824d0882000c33985ee94d311047af4a5d86ca267c47084c11e31296e203840b081a149c59f48b59e823d1c2208407116a102a50eccc7106e16fe29385be8fab04b43ea499f892a125c78848ef898223a624a88e188fa218c4309233249222fe1d08735077d22d6293840d138908ae0bc822a82a305dc0a841ad830e06b2452c39119a522863108cce911b061c4704881872a32823b6c3910ed90ba60bb82e8820f05dc083413382f204ca422c187108921f60c19252905b05e441645d78a3a175a3c2c1770f09215e2c588a08dcb05dc372480188a236ba3ffc1871b4d1ff61ed8be08ff730c420347bb830622523cec39124951e6e0c1877a871b1434446434186820e323ccc177110114b6231852c8f2b0e4c6d1454b8bd2152a1c7c015071d1df6227880085df0e4c5e541e38a1e0bba0f0c1e3070607823bac3ed1a85035616980d48ecb17ac4cf47638bd62f4a3acc67f25551cde33f88e886270d44189432f86aa36da027c32f009d1c7e28d8da88e3b0d746c5471b86ba33ba38cc51f0ec9174617085d08d6314543fd45df88ea177a2edc2e10bb519c61a88a1c8c3f15fc30f466d8d12098232cc5ed0759193e344825e8c87103420346298e620e4412f825d05c60a2c3ba8cd30a4e12c4246461388d202a2308c3a10b7f103420445b586420a222b1c26b04d23c42296c5cf0baa119425483aa89f310cc1028b6c89df0dd41c182b2885f1264663441989920ef21b3cb690fe10d963418363855e09721b0c50b0be61b4218fc23304250c66113866e846b08d41a981af04250c5e23480a90802015a189c7050b3e1d52177c2cd0da107c637881f085d3143c166842e857f1a142f3422b88b600fc104c419106107c619e873a838b497c0d54195a4c21e843b5419382022b920b2c26b0efa11f20acc8890d31055e34084e50919054e224840a82a3143c6a241478e621aa209bc0c11ab104ce164852c826322b4327411d8e621c4c529411b8c46357a083c2cd0a1e4c12013c17b02fa049c6a685d9070a06040bd817102fa0dfc2e9817f02ca0474083810f021229fc52c8131158a1d841188461004e05443208133023604dc19e872b0e7a2b2447d88f30ac62fcc417866f0a1e17c43708ac682670474083810f02120544013817d02f604c4562811102fa05ec1bf85d3028e158c0994147828e19040be818102f6296423082310ec224b45c9817106fe174c4428c3517e60264336924b0f2204cc1158631008d0546013817d023a041c087818102f6042452c8131158a1184118876102fe29fc0b285d9070a0dfc2e9872d1592158c18b815102361c2c19e8e031c1219a46fc81530a0614342878ac115722b1c36e86090d5a179a0a9c17b02fe05f453f85d902e220bc41988f3057e0b3439d8ab5158e1a6c15e41518ba60dfc39685cb06ee1d5c3148754828f05f40bd817f14fe140c2878ac10f2a2b1a013c11d020e043c0be817b0212172c1bf85d306ee161c2c58ac1023607140be811d020e0424087817b06fe174c013831702671cb45644027820e0474087810902f605f42c5811b0b122af432d8ab1067219040bf8a7f0b0e2b043ca8ac7059a060452c8131158a118411885d902e2177495285f10be617d455c8aad0782009a098c11d020e0424087817b02fa17741c4867b0262162c2c4811b0caa2af2098c11d020e043c0848133026205ec0be85dd071219ec9748ac315920c5c2b1875d0be206040bf81650bb20e140b8888b110623bc3fe884f0e3e051c55c83d9072e05445638de50dba00c466287410e1505460bd817d0bb2174c34584af157d051e0bd817d0bba0e249748ac3159217c40c08a59070a0dfc0a98611158e2ab4346822d10ae1ffc559413382f605fc0be8a7f0a1a143c55c8153158d04c6083817b023a043c084817d0bba0e2433d8ac315920c5c3ae8641030229640bf8a7f02ca05c42da845508be2af455c81590cb2054c08d8ab1158e0cf411282cd24b9041e08e8165030205ec0b8817d06fe17742e9838906ce04c455b8a61028e054454782cd020e16d4230845516a22d2433d81590cb21cb4320811b16562a0c1a38225063e4972083c11d06ce0544547850f059a051c0bd817d02622adc2b2818114c205940b885dd071204cc08d858b1116170447e81070cf6190439e836502ad041e08e836702a22a3c287817102f605f40988ab70aca051c099811b0b16222c45e88ef11fa041c0c08a6112ae05945c9837f0ba62d443bd81950326190409b873d0e6e1cac1b086c70e3e2a0a0cac6431a05064e0bd81810262298408e836702fa2adc0a88a8f0a1e051c2b281710266046c2c58b51111605941bf85d30326314c395419382f605f408d8a830e1619c43348e088267051c08e836702a22a3c287817b02fa04c455b856502e204cc2e0931504ee222c46e82cd030229842ee838903e22d240ca92e914ba17c45618b2b0da62a0c11280650d161d8c04a8b4b03262d120cac17b0262) (ReplayFast.packedGroup 6 0x189478a447f960e060c24783910bca11fc7d58fb124ae178c466884b09123e2c45284b1077e10ac20584071c5a14fc2a4841d00120a0479384d515de0a640a3447f891e179424483910306123c452849d0bc6212c2f2847f091614fc2a486290502107430284068c53135c77d4605896210ac1df860488ff0e440c1849d1e1e178c425925717322c1c256847f096210ac2d1844b077e36447c48527160511fe24e88a50bca102c203853f0a92107414084d51e2a2bbc3148f0288272b0c7a34271943a034479e82711ece18843128d0715ce3ea2138c81904e2003471642719e96206458683911bea4a8441b840d0812149c24f83910306495c5cc83970bca17bc2f882711a0e3ea44a780171f4e3c943148d611ee109c641b83910306178c41f839f08ae495c44e8ad7082609ac13a82711e2a11fc38982e30dea1a4c327875b0e621ccc28586d119f209fa586c00d1c55206640c8b07161a2c3e31086251f512c367d686231f452c1e2f28a750aa62c162058d910b52112a40cc837081a102420392df0a7e1524225846910320152581cf8f1ede11fc57fc2e30c9d253e27285e50812101c24f853f0a9210e414086d50d76253c35f4afd897e2202556c7e9031d28767a58f3d1ec206140688a1d133f3d9c3108f64907315c42bc8408900f06fc1a3c299035649c45c840d181a20e5c2f28af1068e123c30284410702102c2f788a5100e0f242cd88390f192296686849d19d120e614084d309111e363c6899f1f2d1e3624a8aac8c0b3e2c24e8f06868f034479e878d072e2bfc1a384b1114a3d7c1cb84410816101c00b83c90bde10341f2860507ce0e84330865d107208042cf9229056234e46514a6984d64b02452caf11a1e3e34220838108160f242f7880787ca1814140859f0cb90d1e57f8b0315fa0d1c7c584410816101c7d28553081a3ec43118836868f11dc1a388070882005c2058407081a0e8441c9229119231947928623096d201e67d88070812102c5288a68900f154c53b434795e2060c320839124ae178c44d8837119a20fc206839f0812101c22b853f0a92110467d828109f60d1c78f80091c450d1e3c08183053234e445281ab17220d1c0dd880695fb2bc46878faf1f1a11041c0840b1f4e15242a9828115fa3eca581cb0516063e140068e2496072c1c5818f8a960f19045838f19002e3d7a583c29908fa218c43087ad245223249248d55019e34e40d58b9107420e7c1a2850d0376115c403c20707ae213c4034b059f1a3e64581c4410816101c293840d08f7229c23d4aff95e20e5c7ab8ced1e9a11041c0840b080e17bc20683a1002e20f478b8c2715fe12c426183c91e9e0f942a4828095ff149c7a88f5519da11ec7a785490aa60a047ac8afd8e4e134c993871318f1034679e878d11ca034257ac59b09ed2bc621d841d080d2bbe7d7849d1e252bae293928c9017212c391d27b0d970efc364c42b19d6102a104c3d1073e4cbc93241358e460e7a068cf6915e22bac577820901a23e4c09a84b117d629da09ac8bf119e04d4792862f801238a2262c39f265e0ef209ac5e505321aa43978a7514ed034606884b10992131441f83a1026a09d431744c58c460e443f488c51b3a3c245f58f1481a3188c1c888bf0fd21fd446288cf1b3a034409a883924660efc215840b1e12154c78a44b79e42154c79541358c460e842068af51e42127c79540d18c820a6469c86a70d5206ac10083470d921b2c39781bb040e19944058809085631a447d82ef01e604d442487af01a108260c1839124ae178c41b889d109620fc45f84b7073e132426283cd15fa2b5c34c8d091a0a15ac1044afd84ea2be677d8af58012386a577c3911f4e3e6457786231f66127c20683a1108220f441f8af31e252bbe57c8ad695d72bbc1c88fa715d62bd441f83a10c5e2be613a8f1295eb1fa44628d9d1e252bc67ab8f551ea20e445778f4f15e2188c7ac849f081a0e84420883d107e3bfc579c7eb113a3672578cad704ea3bfa577c4bf11c12bae0c18a1c95cf154c24f8a51081502161c888bf0bc6188c7a48553093e102c206842b010922fe425883f117d2b065608f5495cb146c24448e59e0212747b444ad84d62392255c4ad0b9a12aa56fc26b15bb2b5c3178ac78742210441e87eb113a36540c8462f8c5e18ac0c88ac70d312b5e0c1839124ae226c41b889d0fd61a6431b8190959f1e5444d4acd8c5e18ac0c892cf158f22743f34ac589621d623c6c78d1ebe2a8e0068e1e94d33e3c3118f888f1b29a43c685e515463da479e8a47072e17bc53b8ac504d62b1c24e8f00958f0e445418ac7080d2b26258828b0d8a1afa563c42b0bca495c44d85e3113a1fac4258697031e0efc1dd86c5037212c41e586bb0caa1872562ca4707223dcc7ba8f711572495c44e8d751e052b0e24e8efc9583127477f4abf8e8229d2534cac1157e1d0452e8527133e4a04430924907421034534840695831e3455f899f0e8229742938f3d1eb6238494084b110d61d6440a828b0ac7158c90f4abf8f1a267c5238f3d14ee287252ec5e514ba102255ec72f0d852ae67ba86231ee12ade1788535181d2ad621182809563156c0134a938982238245ac2f10a6a4cea3c6c8b50f1a3d2a547c30915062a3a3c6c3910bca2a4c24792dd15461e32556c49d1e111e361718a77030a)) (q (ReplayFast.packedGroup 6 0x202e40587f496a306fc5a84b658e5e194a391d2c1101e1c8c4094b639a66203a5b0c3931b4d1ed643d87b496bf46b431091ae96b34d542034b5584022d4e3a0865e96a30a4c0d54b4f909a21ac3654b3789822cdc56145ff837e17fa5a6d179169718848bd4a9f892a09ac54f4b478006180c39b4b45968a1884312912e968b44ac3119132968306fc62a48ab8c42462a31ec8ab0755059624a816488ff11fc31e4b3f90c6303c3d68b3b8216034a59cc29717811c86205842b0e412cde92c8480966b0bc4311887c96670fbc1d54aad8f362ab2596cc5b18a92b1e24a8ac6964f17a48c24b218c42468a58dc65106ce4d0a58cc1bf1cd92c4629a8625198d2c368cb8b078c424662581c2ad0d7d2be63a08c3b00052bd626083be95e74184310905e95df125424b901683fb13040fe8c9095d7125424b8ffe95c710ac09a4ae1970610842158aeb08111dde3bb8c90936f26dc9224ad7892e2b361e88ac7873e4cbc561c4c107791c8e9198722958314442534ab980a201542c092fe810b2a8c0424ab5837e389a559ca83050210e42034a93847e091402a49fb8816101c2cd85730ab506f67aa84951e9d041621f8a8281a301446408056810b02140de80d1020923961e88e268fcb08340db43cd864219b2082cf3d0fca060c1318391079a34347d28f1115ce3ec431188371122495c921840d0f421f8447392df081202f40c88f370a4e04144fd43cd84c60f3245fc511095d1f963c687e491330ab40db47e59ed2098c3f28f411f0a2a7c7c447e59e7a098c00a8add1f262a4c79241bd91ca06f237cc7130df118fe0c8863f08ff22643f241bd837a3d7a1e6cadd1ec909fe1e8839117d106f623f808504c63cf45598f69010a098c1cb85ef0be22b746838d091a0a38a457380091e4a29dc0c18391106e22442f187e12492222445f818f073e1a5c34c84c90972131c0de83cd0da215ac13f4ab399da3d547a88ae70d723d6223fc78d08fd18162f28604953f2b5c5668ac691c349bc23e447f88fe3e5c7c58a930c5f38b40048f2688ff02147b082631e7a3d7c4708a9308fe2a7c57c447f8c5e11fa54fc39102be0e84420883d107e2bca54ed31b074123867b0847d10c249241d0815f11c23e22042c8e501092a6e0c58694951f21341de4a8d9f1612547c24a83883a2ad240bc81700a903460058e1b093a38b2042c0d100320212446c6c71119064e54181931566042459c4193821e064a541cae117ee040c5994999864a4bfa399c40b1b222662042c0d1010a1cca52ed21f018a02ea471c5c30b8a12ba308c5cf0baa12ba25bc7410e0d0e3e2f2848a862f21041cf40f78b4205a2042c08501ee0c5c79e434985a603e218bc0150692253c2f2838f0912123428e85c50b9a11dc5f585550e4e05a418b86111e4e12dc79286b98c462b5a308c0c7018a2a3218bcb37153a0c5c604438f869217142e685e5091214742f2848d129e0e445f585550c221c9c0b4838f0d7118467b88a7703590e3e4a78391071e18440d68b3b153e188c0618f2a8d73253c60486111f123dc445f8c968c23253c471838f9ee62ae456b4349872e17940fbc4891582123207bc3970bca193c00a825d04e203da042c0850a22145c1a484d71e7a253c54d85e503ee2fc424584770aa6155453a8aed180a2cd418bc0c11e4e3c9438984b683ef0214288834909aa135c79e85cd0bca122c4a78bdf166a154c2aa86ef14ea301c60281f7056e0dec18392ff17ea2b8c37481011e7107de1b8837503ee4bfc54183168693021426b84d5072e1794327825d01ef29741a58f3d0aa615545474085810a00541cb85e509ee170c2cd84af091502161cb8ac3096217bc2f88611010a253c1a480f7095e002c1c740f789d213845778f670d722fc459a800b018203dc54d4aef8bca05bc38d83590d7a182c0db46b99e4e3c943108ad68693253c270869b096217941458bdf01b61ac435c8aef0692173c1c5844b080d0d265238397072212bc59a8a9b1806301c0f185990692234c479873b0c4a178c0d688bf1edd02165238f41010a3d0a308c397158613842f28611129e002c1c784af0916154c5788a75050230146868d070e263442577c94f072e2f7c06d8aef107212ba577c6b9166a2a6c60385990d361ac435c8c03180e078c1a48d15255118467a186111e7d2b0e2f2801504e22bd452e494f929e3c441348f72958315c425748e3a43e238c4098637248d1f9e1fd861c81c7063c07187e6957f0d6c3aa4a758aea1c9a52ecb290916144425785c309ed287639786f68c233bf47a3826d0bca2afc7a487130d322314463883f102a1844127855505e23cb2399c0d100321cca4a7c26b04ea3c0a399c7331ec122963f092491112063c40cc39f0bf21a5a399cf5f01a22a4c00a8f188c5331dc34c46058e821af20afc40d0812149c9408b7f10c218dc0af416584d611f40b288610fc249240c88637074111fe7c484c11e49104e3a08a5c84e30ab412e40d181a209c42098ac10f1a11fc3028629093a3eac3108fa48c533c3c3108f0c8c0b060c24783910bca18147d59257119a122425884e509ce3ebc79382990d52051c3978a751f6118160c1848f0722179424e8f0f24ae233424484b109ca139c7898efb05321aa40a3872f14ea3c5223fcac1160e11fc302849d1f5618947d846059e1e) (q (ReplayFast.packedGroup 6 0x4c4328495116a0a4c8a148b588820bc455b82510962204c1e4883f07962d62432c2f1196a22d4588886b102a09441498f5504da3bfa3cec2f10a6a11dc43280111a8e1e745464d47916a2c447c5826d1e0d219617885351a8e02fc432886b2542205412882931b6e1be48aa4d4795de32d20dec1bd238606f46a380192331351e6a38495237d351e1788cb510d62054128829322812c461788535006e351a0decb11092e400c58881bd003206f41788535092a061c1c880111ab23e2a0dec39105e2189499f8535092a11dc8aa8013037a1e7601b879c9623474c5888391233e004c78f886b108234d42df83a09e6f061c6638f3716b9474e8018b11830e2c428b3cda71ed93dce94988b49eb33d647b9512f897e44bc79c46b790961ada8b1d2e3108e0eea8a9cae31e7144be2158c9ea25721244268b99224b1e04947424b897e092a7b9d23324520eec7b981a896c73ff43108ffa967f21ac42084951a852cde1e88b36821b130414b8f71167e04440868b6325a52cfe2608b3f090123860df90fa8497238423e886310d648a440a824b258137061498dc096d705d4892424b84c6092c5b5512582ee02e2470c4bf11c2225a83dc5110d7d31460d081a3039607ca52ec17302ee032240cc26d1032321a25ec49704da314452e8c87097a204c40687a7107e222405e80bb073e1a5c2b684570dc93f1e2368faa9f631d6c3ae86f69f5f169455f4e0f8f661e047074fad8c363eae121867a9f5312fc23e4f1d9e3a3f92621c39118851be631186f89b6f36dc83d4fa78c46465a18bc795062d3e968cf862523313436686877a9f4700d476f4f8d8b4a1d3a68dcd1b08f93dd60c290489ee706e498c4d259be6321a607c391181d2a9613181b91549099e1498187098611f4431886b0f5a48a44648815000a35540678d3903561aa496092d302e60cec074806704461d6c6a482671a49343626187b124f634327b8c4c3052e061c94488450f5e2e64069810f25a5051e31281469eb3199c3284f51a58e045a79cc4971e72101a7a7c4970886325479cc40b081a149c79c4f4d852a49b25cdcb9b24d93d260198ebe9e73229c69a4f378222490a795d1470c4a4502793d1670c4a458a790c6251d0530de61b921e8233053c08c4b0f961e3e8a3ccc50f0f311de60c387789abf0bc48de479d830e0e443ce9289108a1f0c5cc8d5e9e3f1ffc7b64f1d84d2125c45a4ab1892a331a183c3770ba60dfc1838ab09e2b18948334f0f8eae1c1a23fc47f0319020604086ce9e0716943aa4ec9a0920a5c8a24dfd852e37f2716c2f125a534366868d549c5700dc0a78e0d2511208e29e882305ed389e29a82f11ab300dc0a78d592511302e60586ba9c1f355469c8067000938363d780d2828f495c46681469c1715f41c34e098b9e171c235855b0809381e26188e125a5297624b8a5c9c0b188c8e14a5d84da29726ffc26d185d2dae5b581aa8fdf061c3f78dfe9c070d443ab4e018afe10a26ffc293035a4d940d54bb7830a2eda6fed037052642926fdc2f1221137e614992369bef09b48924df3901a37c64448ca69bb7060c0df8dda9bdf06fc5e04c458722311264cc293193137b61908282999734cc102862119961fc240cc80f10262034914883f111220640d5477985261de26f4c3cb26f5379e13681ac9bcb18849714b1b8c422c6a6edcb9b269d34ae0c18d2a9bb3060c5974dd5825a02f26dcc55908110876312821c845715b41154db78526454a6d7cf5f08922c1a6cac7f50355362e1c8841500662dd204dc09b00a52ace082854f0a8a2aca3b6c0370ed935d61c88b749abf046406382509ab31f1408c4a5d91ea0e8442087a9102a297245dc8bb1721041620581050811353e1a982129a8f053c96492809a8b130c4404d43874234fe2df92809a7b00dc5eb4d33852649b2698c85f086934ae1c88bb69a230bc48cf4d0d821a1202605c6bf06ae302a684c297028d341e24c92809a0b0b543704d01837e490267cc4c116392c6e3348b1a99ef1d042f2870f0e0e0c9c3968303249a17341b986e10c0933be3b0875f0bf933b624a888099d705d40bb80b6997f078c65f80f099d30f445614cd3a5ae078a667c5eb242933161c9923915851b361c986cc9947125424e8ff6994317ac8d84be1829e2f8264dc0371d91229624e88a4990300d48554c7d88564942593cb27234131e63a0870e98ef3f1c2f68fca98cb12640ca4c5384ea474a5b2cb650d85311e24a8c90832b00d40c182750329311620a9224988700d40024c3f83d630f23bbc18707261dda61dcac324b2324261bc7a11019184e1208612986309b49304b3795862cdc421852724924d542044c2d847e4ba2615cb75000a103443592550811308687f85ed230d307e24c8c90982709ac1348ffe97db12545f64c0f806a1dea604c191180f44fc0f58ed2980b12b4601d25f16a12fde409824e97eb4ac41dd4bf18b3e156a5f4c1e503351dce1c9877297c313240694bd98fea48825ebc62124852f4e24e8add84ea2b7235cc49d04ea1ae25e5c55908152f06134818e8fc71f8c0c74bb7806e490a5c6d0bb0c4642ca35bc40d0d6e0eea5c0c3d1109a21041dd873524552d0e3118b428e43154c20687208c7b212c31e4b7b983e1a625b6c39326992d9e0df818e8e4712fc39148ab9156462231ec48f0c79) (ReplayFast.packedGroup 6 0x61e0198f5a8217042c59b810b030e124c149919b092a20647fa41878722099c0c382c389223d7a0c3d199052606140c3926c84cf0a4c009800d04ce1e046a14267a442387c1028e7c838f110c87d4187a4522c34449410b89f2099c08584c10722061464e81bd0eee1de440f88450bc6125c16186f3030d042e26081890526042c5a787b30f02205406780d30356488490f8251058a0cec11180670ac607f42cb8163038e1fe43ec4563892a32846e044bd8e260562188c0830255099e085831104ce124e22084bd0882124a25ec49510ca218492486430741124e79c8ffe8623042c1888267a336099c14984bd1fe9099e1338ff48623004c1498311092a124c2b1926d0f3a1fd22b1c10b0ac6099c7804563852612f47804493862212541c881851ece124c2618e0f1709124e14984bd1ff90c4627c829302160e440c291bf1ed249b410287f50fe648a493187b124f62e64449921f0c4a18841888ccf0926130c2c691ba8927158c249847c8b1b4afc8e342678722099a2b1c0d309020cec2c6882284cf125c13344f9834a1ed42b184c1072213e43208d3f169e0a4c0c287b30f02205400280cf01a6297491081ab243e0b241a2806704460994103880519ea20a269fc4f908923ce469ec0071c69158e2608293169e1ecc3c08815019e034c52e92210356487c12882c9068a088c1888d5d0efe1e1c0e344f9872234f427c84c1052606145a787b30f020014069922100ce3d9a27cc4c1052613e45a788150ac534f62608293000e2d3c40a921f19ef09a471a408580720212657c4651c111dce0c28772993b0e4c3bd4845872a2112416c22d105930ce61988c299331a041384c95918a3672634c0331ed11ed63da8c2ba272300e0068e668f6b1ed4552d0fb151b003472f47b58f6a326245acf391c691ed600688b51cfd12460038e7487cb0f941584187830e0e4494487af000a21ac149810b108a327423e80d3092612442c6853d0f6a03ca25ac00d1cf904361348ff48217042c59b810c87cf00dc7b1410d87ce04340058e7887cf042c59b810d0216325489e42eb83462a940cf422980263d2a0afc1871bf1042e085801902be08a4172c0371ebd08a65778187072230aa0afc0110217057c0858229002622c41c88f71228908a689c810b82be0e44085919d001a3a020e0c1bf2671057e0c38391151a057c0098f4b006e1ffc4359143092a34fc5ba415f951a04341c883e70026057c65781c1006e2a8a0e0c293030e1de40de881f25121dbc17582e505861ebc9148a5d2442088c0e0814f1a6638ac06491bf1b4212d4136822883833d9c5eb8f6482bf0a4c0af81c1006e3db45a18f6483830a4c0c38779037a207c94482f105d60b9416181c10f5e36c46da8f6d06de053c71591c718d2032425a826d01e50f9e95f839107ce2a34601803719ee110420584070026149c20689c51ed133de1c880131eda3d9c178934098071de40de881f26ca37ea0afcf6302be46d2546d1391a7a043407f8249030e0e4414991972336300c24a919f1e6e2a346228cf71db6149c578928115f221ac6d38dae9a7b44e460192bf233d300e14983911686465a1f3c10d18060f9c6a380131a7a32bc7a58037030e0e448a08bd7227d32be00985e5195d34f600985e5021a22d469e8caf88821d0400186650472084c1b98353195d34f61c881871a7a2d440df9229103e224c01b899e9a7b46e47b18d3d237d351e89c8c99916a466a601d2bf07cd22c601b8f4a87cf04341c883e71162451c1c8810d1e3a22c645891b5037e207c01b80131ed922c614982f102be0944407801324522d447b143e7821a467c178913905260944601919482cb076c1f3861a822311c494c410d82ca0e44088810d19323a020b2c8b102ca17ac00581cf257e39fc24a8f731d05059608884c1193239fc73d81651cbd343621584029933002c4584c9587222c425acc4710a260fda458c111098222c464a8495188e1ddc431886b16b2399a64ac39122862c46260818705262d3c3d9881516220012458c8b102212d663d6881505262c42458c8b109821254623877710c621ac01b87ad102a2c441498b3b800e3d2a588cb3b04a122c626083912286001c0c382931c563da2088c8b1003204420afc1871c4d04461c881870222130c14b8e2b116200447af411182be4672085c4c3030e34347b8881325a6042c08887ad10c61202458cb591622057c2f88495030e0e4464c84c3052e381c23e88b11c56218c20687ad192a042c7a54c99a28a0a4c25e9000916b125445a4b59962212540af8391233a130c703847d10c644e43d6810b9aaa042c7b84b1182be466c1c891c5030e130c14b8e2b00263da2564c5eb0bcd06f60c38c9882bf057c0de474583b60682277c49504d61a5c23e8ac9243d057e0af801902be02fc1248b110cfe175426c83e50daa1afc35d873709de1d145ac4b1182be061c009800d1622350e55b84951cfd2c461c88b1096b30acc33d82d10c392c466d38cf31566310c7564a8da33244e48cb82930c423cda0afd2bf0bd62bbc546919b21f6004413581870722465c7af803702be2dd255bc86b1082350a546d19b092a44e487d88b5895a204c3cec83f24f6350a0dec79d037a467c45a8495238d22d60098187072221948b3886a90cb1104940852708151e760de879d0032)))) (q (q (ReplayFast.packedGroup 6 0x2407e43f9830a07441fc896b9eea254e0048e6687f306140e883f912a52596344834f1a8d050e0c281d11da63d2c6788a47213233040a18bbc92a726c40e881851e9625dc5238cf10d12450c4ed90991982053c3e082a90cda254c1a880c512ca135437086bc8f8306140e88977227a291c6788689228a1f044b549db948e33c434482fd04c20d542aa812a936306140e88977227a291c678868913620bf413082a9228645143e08da4936307440c28f4b19e2291c84c8cc1172925664ac89b100da04d24decdf901f1268e004818503a2399a4c7c1d1148e33c43448b93030a123c24e87b5226d26066d08c6092ef06140c181d121ce17ac6788a470d12179a486c713227d198e7a583f9800e399a122c1db1ccd07466788183048a0fe40e781d11cbd0f3615683cd19310fe67048a470cc6389c5c985eb033e269c0d0824d004608fc44c81b70c320fe430b4663854a2b9433643f98a3e0af2122ccf11c12002c5238f37039209141198899002a08fc1ba8e27181a006448683f90bda260495b81b712ee198c3778753130b167c5944977948e2e4c14389769303291c5c98e7d1d9226f46b38976921b243474042459e6e0724122819e92ef2ca44aa85110b4613da486ce7f121a1b1c73c490d947e28144c085f71cf1241e51789db0d3e28d2122ca471e6e07241be83751c4e30342f6854123ba25dc11c8245002a06dc005828b055a004400c8e7b130a17140b7890d1652263c73f8e81120e289c3638a4b134618dc5064a27a32a132482e490d9e6e07244bb82390022291c00a83750bda47744c285c502de00640db82ad0516002c12284b11cfe3a04483c90d0856241a486ce79121a39d24cacf6b2172053c832498f8bda291c3448f730aaa2ae24c2c68903ee12bc8b3859b12a925de8ee8a471e6e0df40e485410bda0dd43448b9312ee06dc0058247055a004400c8e7b131e11bc57389850b8a152439981f6930b1d4c32f844b137a39f24bbd1dd148e3cdc1be8541041a082c11b89770baa17148e985ed08522ae400c844b171d25de8ee8a471e6e0df40e485410bda389c60684af242a002c4ca8977147e290c3458e7e92ef261431989a312ee1a2c2fa8ca0930b292c4c285f51cf126564ca8a230c66289a90ad1ad231246e47fd849d144a25f42fa8a22a3bb291c79b837d039215042f686890b8617341c581f722ce08e48e9c98f22a9459e00a81b7055a4dda8aac00b1cf51506394872d0a8215ec4aa4f73871610a42e385d500323dc627b81f69e6f3cdc5238d3f0c9e2e4c713834b049a0c8c7aac1b303353cde5c98e27148e09f412682a50cda0d343448f1f836e065c2f34f1d8bda179a483c9071c3d303634487c119321c7c6068b6e95cb0d340db47c18dbe1f045724f078866194a1fcc00b00320fe24b5c6c712d53b263ab88b70b4a2ca2713ca47053e34fc13d8e098306381e0058e5e9bf3145c28e848894671b1c51749cd946628bc34689cc9bc70d441304dcb8d061af44168db78a2a36a26dac669234536be0d085e504b909c634182709b4b1b1c4934da197ba068a678ce77030a33ae005913a8b07160c199872c848309040564c238bd6308a61bc5110af60a025c2c5950eb608c432292d095170a2432c84aa90db0bec4364a898ac220c443d853c950f19143378de30e7929fe15992dd0575297623c853a94ab0d2c15d41498bda067a025c04b0291230635d82ba8f7f11d45c2401d803a05c23d5cb871b291e8e11d9330803b00746c6828b1a2e29743d587a116d612646d2401d803a35ec3d18d1704da36923d1c28b003a35ec68b817702ea30dc05b40c98656052a00ecd17051600741318ceb0f461eb40bb8173001203246964171801234b2050c32b182900760ba81730c9e0b8c00e8d4b023e044c3df87a1014226642bb8a88823f00dc066c00719e1028668b801d0d12033419780a0819b345c344817702ea05cc53f80db014312242478b6a803b193c0bb817502f205cc4608db1019a02840908a7f003a2962050c17702ea05c40bc81731652255437780db0a22295453f8a8717be169c2bd80a10501033668b864f001234b40bb81730516047c59489550962123c06687ab0f422daa544c57d12a92a1e0bb8175150e2a243738a8a9b3b0e543bd4cbd919248a491984bf052a32f493249e58ae2167c1404119806e04624efc689091a22fc4aa4973891a138c27082ba92ab1a242454865907221924a5c27b054634fa495c2af0d85246e3b484e9055e0d9400480e59b7a0392480c9df0d3a1a844f2482d8d060ab4361431592aa25cc495894b1236240419e875b062a20b26aec6910d1627426a3c35504c134fe344825c99eb1a0c3438750999f15f497f41498b0205225cdc37d25fd2e1612280a8924b24944ed80c112c92b0628f86d89413014c2348079070d23d62f588f50d5e059473348f58b4a1cbc2589145141211f443188c911ea1d5c3548351002e372c764913491eb16942f5847711e928262d285eb08ee1d3c47ad3490a26145430a865514b509fe0c1827e90cb144439948238ae2120c56048198ae214442cd82808f6b1ed41d74805874244da3fcc2691fc91fce47a8fe48f6b0ec45f3848a8f3b0bc48a3464385b6186a2c6c3af075a1444504456388420eb227cd18b040a44da249c18500662e6a133c20522f5) (q (ReplayFast.packedGroup 6 0x7460c281830182439c52385ed03a209ec0eb8e6686b3130c18a41d1830a060c06090e70bda451426281430f82098c8a1849903a244e425f8dc910c621849198889077a329c1e5913d048a186a0e8c143098a03040c287c122861264131914503a212c4155847d07be21846f8913c83a3050c26280c1030a291c3e09143093245145c981d106b20f741ed83df227a0d74363868704ae28948a387df13ee279452586ed14750d6600681850306030487387b71b7a005c0098f750e360d623e0c1850306030487385ed228a050c23b8a4718c2068c11d87c105a61a1c45d87b70cb20aac2bc81d109521c7400b851d06b23dd245dc3e107be0792155c18503060304873814308ee1edc15586588f8306140609145148e44e412e861f828612fc0c281830182439c2f681a3098a11dc5238687228637244319233077a0f2c3db86590af2187c254851113990d760608185228a13140a1913d228612641698263194e231493d847d1b92130c89c8315802e3dd2169c25d148d03060c180c11c0d0aae288823d8af212a2060c2d3098a050c52382ab0d4e0c541ae80c1093208e60058e7e8183002c00a87c1148e0aac35380f5124628944ec814308ee08f45c98a4704fa0aac353824d039225f451289d90d061af400888990e36008c11c89610eca288c06085f520b91f0651282ab148e1f043418de30d791f0615589d9028611dc11ece810d4208f21aeca4705561a9c18a814308ee2e4c6d781cf039a1f042f2868304b2005400c81a301ea13d41ae8bdc8f97126473f47c1948e0aac12e46a7839609ec6d743158556291c18a8daf062a0aac52381cf0db60fe6341825c862b0aac5238b9304fa0c540e781c90db6372c12686831bc50c561558b93062a1b6c36e85eb0eca175428f81b700461864107932c862b291c13e82ab17261a0c44c8011003209841a6824d004608343b286e11b9617542e283130896102a169c2ab028611dc5238b9309560fe418a851b0dba1b8434181cf0eca1f041698c6087f3072c13d8c60862b0aac52386a7062a1464288851d0ec6006494d800b002a0d760a18e8103a20d741ac906320b20fe482e43598286130c49243158d4e1f2c1b8814308ee12ac2f684a90b86173c2bc92e70afa2a2c00c800b0556050c23b8a471b7a0ff40e78617036e1f0400a801107f60d341ad83590d0604ac279831503a226523e5c14308ee12ac63081cf039a1f2c2e685cf0af24b2c32c47cb828611dc2558c61039a0aac52384a90a224a6c52382ab1d0207441a882588d4f050c23b84ab0bda0aac5238b930d4e260412c46a7828611dc25585ed0556291c5c9827d049a07240cf82d3804606da155c143148e0a2c15582ad0d4e4194169906320ba1f2c25f801920b11a9e52382ad02861a9c26184c100324672353c00b05a6291c156828b1cfe3a043e58e7885a7382435381cf0bd60b4c30b48678bd2186a3e5c4c50286126445d46a7948e0ab4155828b098a050c0c186c50f96441c81e84c30d4e233c93d847d093244123e5ca47055a0a7c36d86dd039e17ac28f861905a7068452382a5053e2e4c13e82d28f83073c0db834d04c113160c28fe5001638d21fcc4bf14650b4e92d824c847b288400c84f483a324044834143830a07447f28a4719e206140c181d121ce050c13d864f228634fc16a894b228a25dc89e86c7047a292c89f8713228e0c046ae8a2505a6249c4e880af128615f44cc423d828633c4523818503060744873827b1a7e0b54169894b228a25dc89e91430d8e249c4e88583128602bc7f2414393460fe40c2818303a2439c5238cf10d123dd40a18d3f0cda098c13e91431ada3f944de823d226e12743e5895516de27644918867098a03043e047cb83a206148a18fe5226e12744bb913d148e33c434488e30f960f2c28c839f03ee20f4262889d194e45123e5c1d1030a25dc89e818321ce399c0e9800700623d2c0b78237001a44e41e88958847b06140e88a470306439c6788d3f04fa19b434485ed0f962ca424492e7094208f45c982810616153418447cb830a060c0e890e70bda291c7f2914304c625dc89e8cf10d122e4c258898f0f6a128c2508a0d07960e8c73387cb07d644e414083bd09c2210c6f89144828707441fc81850306439c5238cf10d122e4c15d89b102862ca44aa897309aa123c262913709462814140827d1ada08f64ed818507d6399a0a1c18503a20fe415d8fe50306439c6788b930286120c6199137098a12748a14143830a07441fc89b11fca3dd40c190e7148e33c43448b93091215c44b785ed0942281413e8d6d141a399c1f581d30502067c2a6859d0b4208f40f980230112050a506c18503a2060c87389db93b6399a502c1850306074487385ed07f233c45238b931302193a4edc5ed03a63214018496f948e33c434484890ae206140e883f913623f947ba818321ce07dc471851912de09f41298d6d1cce074c003803102de028c0648123028525be0e88f7519e2291c327886719e206140e891430aaa291c678864f12ee06140c181d121ce276c1be832312de066c9488f4a93b7291c678864f07f22fac18444c5830a07444bb913d19e212c4272913907a213124d8ca4719e21a244de496f830a060c0e890e7148e323c19382f9228e42640a7913f0e2625ba1fcccf1148e1a241fc8df9137a) (ReplayFast.packedGroup 6 0xf6c3e181151ad2334467984931b3d045617180270002149c56a838506fe0e241bb84070892353468c8cd119e604bc0a7811482cb009c2e5817b02fa174c0b24b6d898228125b0c37f06ee0c140bd817d02460dfc1bb83051afa009c000852715aa0e141bf838906ee36046d98d4d07220bc40cc877919e600446b64b2f8612009a58bc7eb06b12c4e184864e95fb15544ed4ae587961eda56ac97d1a5d2b3e33f86be959b18848b140e384d6038a558d22905552a3e2608b4e95171f8462a4a81806a074253cc48f16dd292e01b8794948f00dc6d1477b892e1dea521cd51147f347c0978cd8947717742e98143085128d601b87aa946721244668b90945f49843d084aa944f07443fa4a258a4e28161ca8a04944707445ec4a2185c619b2506d2330555050e0c0817d1ae6050c0294a0593a212024fbcad1150202cc56a4117822e1f0c1ed497786fe0ddc2a9897693cb074464b49db82f605f40924977804e25dc18149cd87262732183d2bf060d27661ef92c493a3001443543078b960c1a4e6c005151d26c626084c91bd5268e0e781b6932b2e444668314931f0eec002884c92fb0024655497782f605f41bf8377162e29e24b9c01319e51eae1c8849d0ef5030606087aa92df03045c3496b818236724b0c0c115f925660608cec9287030470749278182310a0a3c0c1028d24960608c0e92470304567490781822cba480c0c11a8923d60608ab091b7030471548bb81822f5a450c0c11889226e0608d8a8edb03043b6489581823402449c0c11b4d1b3606086cc9123030491f488181822db241ec0c116c11e1e0608cc48ef703045ba476f818232720adc0c102b510be060842e8237030408d476b81824dba3a2c0c124851c660608cc68db70304671461f818222822f1c0c1112913160608880843b030410e405f8182017a25bc0c10edd12ae060876a87b70304925435d81824a221acc0c111350c560609256861b030444842df818248c2169c0c10bc50aae0608892800b0304002425781822c4a07dc0c101f5095621983be833303046ac41858cfe12da0b2c1230ab5050e2068d27171632ac0a181650aa603041bb837f00020e441c28389001a36646b68db31b0e188c5674165800e06120a1c143000e059434380090816172c1c2837f0bba174c1bb800d08961cb425b82bb256e066412e4143804e17642e5817b06fe17741bb814283a303043bd41c3818235d20c2c0c1072217642e5838502f60dfc2ee838906ee33cc6c78d19092e2dd40008037061a35320c1c52705c6009a0b2c5d90b9605ec1bf85dd06ee009c186830282870c3418440c58182210441e883f102a22742f1824f0dd61a62060c1850306291c06090e7018a050c13d82d105460b546308164828703140c281830182439c52381c30bca1a0c12a814303a21d1412b41438182061452381c30d06451406282550bca060c8738c61034608ec0a188bb0e32187c89c4143818a291c12a8185030603048738683228a050c23b87b70cb215e42548c570c3e30aa0e1c1c30556179a0e8c185018244f40e89144855703040c291450306439c2f685eb227a074636d83da838703140c280c1148e0abc7ba81c303a244dc1559139001a095a155c4c50286125c0c281830182439c5668e67227a087e2f5874483a3070c0608a47018a0abc15481850306439c5c985ed130229fa0e1c0c1148e031415782a9030a060c873827d1ada070c6158143098a03040c2818321ce450c24c8f7518760f2c3db92a313b5070e0e880c1030a031452382a90306439c13e8d6d043e050c262914309320abc7ba869b08ee44dc2558a2504ae074c4be82cb03861e1c00688db227230ec56683cf0da1095e06081851ccd07460a184c50182061452391430932098c06282af1eea1b1434b88c524f6307c61540c5830a0304262814303a21b1406291392286126412b82ab118a49ec60f896a84af03140e88185030603048738a4704ae0b7c63083f906b9095e52383f902861314060818522861264062913903a2451436e8cfd097e146c51040c5830a03042628143018a12648a140c583a206140c180c121ce050c23b8a47018a23d4255826104b21a0c13d8cfd06b1031612b82d303a21b1406084c5028611dc52388f509562764510825d04c60aac46287a70176031418a48f5830a060c06090e7028611dc62b88f50f6e08f432c48f598ae1c641ef8da918c1095e16981d1030a060c06090e7028611dc523868304ae0d64255851b243a31821acc0c1030a45140a1835914410b4e0e886c5030a060c06090e70286291c258847d10c2222415582d30bca1a0c67e82df03410aae0c280c104c61a5c8a141d1830a060c06090e7098a050c23b8a4703a21a0c8a1849912021afc35e84b108fa2184924890706a20aac89b84ab11ea0e7c512825d227a17e413d827d1cce25f40e98d6c855703040c282ab07c2399a483ca471b9a0742480c0c1030a44e40a184c5018206148a18499148e0744341818321ce1afc258847d10c621849199249077a0f2c155913717da44f473385eb03b6186a3e0c351061107460c280c103a205968a2835d1cce0614060818321ce0f6c89e85eb02c90f6e2628143030a030489b849708ee450c25586c714490d762628143030a030489b8497228a11dc89c84bf1cce12ac00484f51441))) (q (ReplayFast.packedGroup 6 0x2ebc98a92d7109e0b342f9836101e213241eb42c589f605dc4c08587058a17043b0836b177604243c442c58fa64c541ff80f3058a2e7a4c0c4fb0b8a05dc5dc8bab177e2f2416287610f1203cc07f81010f724c5458a8c35100205b45e1805b00fa29b44bec231012d15c62ce857109420a041438d4092ef04bc5174121923613a40bd8121165125ce910929701a51e0e3128782901f203c4318c88826319a409882aa91eb33dc74582751c6d219633f8c7890330fa41d643038bd20eb42128302902343ec883928521f90e6e1e8839a8003000424447b5835220441df43b995e2151414041df8f6a43ec87f85e519c243e40ef840d080e10ac88283b921fa12540fe87fda07a1fee0048e5e87731ed487d90ff2202179467090f903be1034203842b0a4e0e4488285530aaa442484986230e26045418683151096222447386f905c637ec87b825f04c61a642478399077212223dad0ff2202179467090f903be103420383910026110479e91030c421ed487e8555212600dc3a247b583be43fc88085e519c243e420684070882440c310852711ea4412000c0010f691636000858c8e67000461b4639800221922eec0010e65176600088188ba700044c043e580020f922e5c00118a113c60008ab2820b0004082438d80022b9a1c4c001150507ce00081f2870b00046b3437f80022f9a1bcc00114a10dde0008bdc861700043fe430780021fea011c00100450c0e00083788567000418542b180020ac214ec00105390a1e0008286851f000456c428180020a02126c0010499077e0ef82b32211077e2938aa5060643f487f91010c46179467090f907220a3c169884b107e0e8424781de8607441487f91010c46179467088f521f10ace29385e521fe338487c91050aa6271487e428f8856440488286230e260c3418a88a311ce18e437a86670e5e191432e910283bf49442444181800205fc203840b074620641e4417d800205fc0be929e82ff106c203417d9032102a0bdc2af1b9905961c88027874249241864001804e2bf46c78a7115aa13040004043872605ea000c001144a010a000c0010085044e0e8881325a5010e4ed802783be36ac5378d8715aa3534021817d03022144089837f06ee0e4c264816503a20c24013852702fe0a3c0898db2851f044c2e9837f0e56074414781151a450a3e2e5837703be044c3a985d912fa29bc27b817d025e045c58586e9161105fe673811519bd0596021817d030221440b24113822635320bdc005169d044e0ef8dab03be17644be85cb14de13dc0898beb15aa010c0be818110a20c0c1c2817b06fe0e241bb8a7113620c1c12b87f50856022410080111a7235b2089c04302fa0604428830303be17644be85cb14de13dc56a817b12e6053c278811302fe28fc496417f83be17644be85cb14de13dc021817d03022144181897309e20acc089cad5029e010c0be818110a205ec0bf8393107a1324089886b139a236c548828f17d60e3409780b108fa17721c6c17b0302299c0bf8a9106fe0e241c681fb164913c6021817d0302214418181df14de377c1c984f092e72b54021817d0302214418181df0bb225f42e58a6f09ee33ec6878393099200145f58b4f19fd13c66728d0f1a5204bc089430382ca3532159ca6f1aa2290c0898cfa83bf077c18182b30aa625542048043074e4ada159cd4d1b1e010c0c0817d10a205940ef830309e20e5415944f180861a0c670897d0bb2172c1c282ad0dc22b3c00c84f08567010c3418ce1256e010c0be818110a2010c2f68d9319a235ac6ad82b311291f165068af48bbb010c1c2818102fa0dfc1c4837710a2336a183c1d112d60e4c6e7430383be4a741bf8377165e010c2f681df0b960e141bf85d306ee156c1448b1283bf2e2c0ef42b383d636620efc37706fe0c0c01380010a4e010c18385e90bb20e1437085e512fa0acc35f84b103be35f44228d8e83bf0ddc1bf8303004e077c2e58043060e17a42ec83850dc217944be82b30d7a25dc3aa41df80020c1c02185e90bb20e1437085e512fa0ddc15986bf096217b41c481df0bba4ba456a85cb0ba618142ad84e50f8a37746b18dbb1ae230146e947c595aa06040bf8393139a095c1e5842b00621984652820102be32c2183cd65060d010e0218a3b1b01060e00882ba82cb00d466841438c420b4a08ac62305a5044e56a835d0f8a044a021cd8115aa0dfc1c481430072059408a814f03f6010a08ac1151b7235320b2c1151b72353408a849f02ca33fc0038cb882cb25cc56a81650982361a0b2c4090a4e050c01a8a048087010c0b24113829e044c0c18a2e808706040bd817d00862aec01e8a62808706040bd817d0086010452c414382863342483c391000904566c08ad502f605f408a8afd1b1e04942938001120e101c2208b6d1b0d241e6d98d9f0c4a241a08acd691a9a36041c8811515aa0dfc1bb830919e6009c293819894bf130c5024165830205ec0be8b23155e00fc52f4115822a3602091c14f0e6225d208ac17d0302014c1718b6102f605f409181151ad60e440b28d4c8f8710ac177416585c6059433682ad004e193c13180010a4e2b541c2837f07120ddc68c8cd1025e1f0c0098cf3145f053c6df83da8f8725f42ec85cb09ee2dbc2478a2e822b2ba4171817b02fa0594091866d05160b8c01380010722) (q (ReplayFast.packedGroup 6 0xdec187837d06e202ac007801100ea004c02b8a7f163e30e45ce8101067602bc09b40fd8b0a2e7c2d3859b163e064c078c33b02c500be1bd852101e100ae1998331065a2b441938b9f06f60c3c1be85cd0afe1c942bd857517462eac084836f0f9a1f3c953831d186a00ac0788ad1174e2a540178057015900be01687bd16e100ae5688ba300562e7c5d58109174e05d402c8a6b007e116c0178a951d663aec6648509106214bc96f8eb8805f03f40178099045a2dc2015c0af01fa0b740158b7114d600fc22d822d01310dbe09e813b007e02bc53580f1805603f205ac0e906620cb404680c7174a0c9c5cf833b06662b440808175061e1f5c3ee92a711fa04f409d87bf01e22e840a882810afe15ec5d18ba7007e02d453541518a32148405740f1861e03a41988327065a2e7c1998ad102021f5c953813d00720bb404680c7174a1d7c0ba837d0a16170422f845d14d62eb405484490cf503a6198832d011a031c5d28327173e0cec1998ad1020215742dc85690aca2e9c5d5859d0bb20a045d4851d152a030c16681610fb20c74078408d86620c9c1968b9f06760ccc568810106e2171c2ea808d0ada15945d18bab056211bc2368463174229ac5d68ba50be6018c0b187db17e6340c320864517661bfc3aa408d889a0cc4193832d173e0ccc56881010ebe05d41bd8711069202345fd882f0a1614042878ba117522a5423580250f162e8a046c44d0b9e2e7c19d81010ebe05d40b1808d254e20c4285850117422ea414e8473174a018c535408d973e0cec080816302c211341a4848f0ebe2624187813d027600cc07a81d1152a23140a8850f01d225f404688dd14d611d42398bad174217cc34c86d286932e7c080875f02ea0c3c5d385071062170495382ed027603d405740c786620c9c1968b9f06760ccc56881010ebe05d4187837d06de2ea406383490f924a9c5fd887902c6016c0318a6b0156114c5d3850703da20c454a845100562e82229c331064e0cb45cf833315a204042ec873317561694227cbb30de214f2063c32d06620dbc5d4833315a215a40638511174d0d26196833106de2ea41938b9f06760ccc56881010ebe05d41bd830f02760d245d380af0a0e009407a80bf016a126c5354349865a0cc41b78ba9064e2e7c19d833315a204043af837b061e15ec2ec85110e662eac2d28bb30692143c54a8025017e138c253434986620c9c1968b9f0de20cec1998ad102020c3c1be834910661cf21b7c331064e0cb45cf833b06662b44080875f02ea0dec187837d0a0228543eb8bfb05da4a9c268813d100220bc01c8ba108aa114c2278a6b175a2e8c056836f0afe19aa268c37d06f60cb4198833315a20c9c5cf8101067628543ec88730a020dc42b48565174e2eac06385c50a3a146454a8ba101860ed4268869b0d3a2ecc37f8752818f0cc4196833315a215945d5855d018e0a0250ac5010ebe05d40b1816100b6018c05f80c314d62a54055802900562dc45d085f908a20ed41eb8a73110a15a49518ba6869305d447b88fd254e1f74445813d02c6115401c805b152d031e1988327065a2e7c19d833315a204042cd859f17522ecc34e8a150e7e23f43ee8161017e031c0618b9d06922a5250ac331065a0df4419c6410c8a19ec5d647bf8b0a16a42ce85a317662eac5d486f10d3a1cea253c1610fae4a9c5fd875f02ea04f425387bf105e142c2878ba1152a0e8c07e8ba3005600fc53547bf88a2113c5d083a317451e2e05f8331064e0cb45cf833b02c21f5c95382ed17f6175422685cf06662b440ba830f0ada04f401f8a6b08ea11cc2348bad17422e943b08801105e2ea4285850d175e2a5417084e9095108d60808109163e2eac2d0816c816b0c3c3eb92a7027a00e41768bfb06620cb405a848f015e0dec1be823501fa00ac5d085050bb617043b08bad000e1efa2edc331065a0df4226845708ba2e8c5d6836f8afe4ad46ab8428846b175429185210a2e02b45d78ba1175200a43af8b7110020b2c5d28829142a088c5cb40f5973e0cec080817306f60c3c1be816102c602fc02d80f901ea176c01285d509f614845d78ba917421d7c0638b9d046a29ac01480a916e200e416585f9027a1f343c587d325ae0dbc40086d104462e9434d869d172e29345d942358ebe016c5cf833b020205cc187806108be2e5c41892a7027a023441982cb046a2dc2584c45710624a9c09e8039007e2a5e0548a6a815f02bc54a80b1174d02be05a80af152d0ad612f82b4844b01841128096893705cc22a806309352bf623c858715ed126e2cb849a869f0d3c0b74af58af211ac14042e18a460b8436e4ae98d461cea4bec1770a1e222a357c6af19f91186230897c95cf43ec8cb81eb1db52b668ca91970cd24662078c0c301e12b5634084e109192aee1028f6c95670c841a6824c955f1284140430788420c1a548c393141a4992544cb3925a52a0e232828094e30a5c7f74a6f837e38ca536c2f11d05299e14982951f89298e50683ba94b320f47b54a5198be4474894849d1fbd290e2a28408947f45c48c882f1215528ee651918509323fca512caeb2319276e4ed826918a5276e804826b204926c64d89092938b190439e49b19d8e07ac85949818b12113c544436b80260fea162c4fb02ee0b1405780b117562e9c5d08bad0b0e146c3b085c11106) (ReplayFast.packedGroup 6 0x2e7c1bd837d00762ebc28580971766035432a8ba508a202b497485f1018e2ea40708bab0b120d242e08b1f0fa60ffc057802581ae0092070c57501b31bfc39340c788a20ed42c78c8c815b0cc419680211742025c5d9802b01aa00ec5d780b506fa15ec39982811752147454a82cd25d215ec1998331065a2b440ba8327173e0c3c32b8655172e2e94393833910021bf460e85e70446181c5b8409786620cb401d8baf00560c9c5cf837d067a02b414092e90cf617c432080970e6614745d48a950b221a749548d1503c5025e1be8331065a031c5d1867b0c824ba42f8802b015a0a0404b8327173e0cf40108ba100762ebc285837b06e203845d485250b221a7495488f925ae1b4416082cb173a2dc43938607256e036415b40e186620cb45d38327173e0ccc568837b061e0dc428b8a95015e03cc34f8b9d01c22c7c08081ec81c32f7c070818281e70cf40f188d311aa23cc953873f07fe2e942008baa818f00ac0568281012e0cc4196803b175e00845d0833315a20c3c1be840d018e16642c88b1f17521ccc28b8ba7152a02bc1cc80ef173a1a7c80683a90bd24ba2077c32f01fe07b2063c331065a00845d08457005602b41408327173e0cf401d8baf0a1602d41998ad102ea0c3c2e0882f0fa623cc06a864125521a7434f8ba9173a1ccc28b8349015e2c7c09d80ff065d01f622b817502121bc44c0858b16122e942e0805b0fa60bb4078813d163e00fc03e8a6a815b0cc4193832d173e0cf40108ba100762ebc285802b016a0ccc568817506fa15fc2ba8ba30cf62eac22b86410de2162c659409786620cb40108ba100762ebc285802b06662b440ba8327173e1a6c04b82810afe15ec2ba80c6812f00ec04b80ad01ab0df433d40ad8be2173434d8331064e0cb45cf833d0e5e2ebc32087270dc64b6c39c851711f2334c54a403b86fa4ba41be808f0bce0cc4196802b00762ecc3078b71016a00845d0833315a205d41938b9f015a1a6c36a86ad05022ea42bf857b0aea13fc063cba3174e2eac22b8856815b0cc4193832d173e0cf41998ad102ea0dec1878cfd0dba0b845d484fb0a362a540578591174e0b2409981dd01e629ac01c831d0bbe176c441403b86fa023c1b880ad007502d6196833106fa0dc43b0875b0ebe2eb45d98baf0076023c04b80ad8daa1d4c37e85e6812f0df4974408f8c064ba201dc37b06e20a0439287530dc21aac30185e680570cb41988327173e0ccc56881370b8a16142e18021174205d4187837d005629ac01d8b1f0676023c47f8097015a1704228845d174a2eb4147859d17662eac33d86f1138902b61968331064e2e7c1998ad1026e17142e18ba10eb62ecc147859f0b4a2e940938ba9076a0f246a940978b8a16141988327065a2e7c1bd850b09fe2ebc5d486dd0b36169434d8bab17661bc439d408f861e0df43e982ed027a03c401c805b015100ee09b8175011d00ae1968331064e2e7c1998ad1026e00845d08175061e117c0158a950a1a00ec58f808f8b4216b42d585a717562ecc5d28ba90de21d6c19e8801104a0bda01dc5c50b0a170c19d803b00c62e9414785a317662ea43ad80c326e900ee0b187db17f630d4417836d012d00ae1998331065a2b441938b9f00422e8422f858502ea0df401d8b1f01ea00ac3ed80b5186a2ebc2308097175a08b46f08b70807717142c285a10b5a169c06a8bab17662ea45ce86f10eb60cf427f88cb15d100ae22f85c50b0a170c0ba806301ea2e945fd828f0b462ecc5d4875b09fe20ba010c30f065a0cc41938b9f06662b440ba802b004229ac0568281026e03bc09e803b011e16141be80c7176616b41478b1f174a0cec0b184550fb630d42308225175a23c45cb40c7861e0cb41988327173e0ccc56881750056008453580ad050204dc077813d007600fc5d1808f0b0a1d6c07e85a10b3a0dfc58f8ba51752352406384550fb62fec5d7882f186a140c2308a95175a18342e840fd861e0cb41988327173e0ccc56881750056008453580ad050204dc077813d0076023c2c28bab0de214f41988327065a2e7c19e837d10fe21d413b88fd08c21cf438b8bac811f0a042c28989011e03f458f85a10b5a169c5d58bb317520cf4378853d10fe21d441288fd05ea2ba44f240fd8502161419d8063174a0a74147859d17522ecc5d5875b0de214f443f887910ea0bb441788fd02c212ec39d40ef973e2b4414081370b0a1f244798bfb10f203bc07e8b1f0676018c0b08ba5053a0a3c2ce8ba917662eac378873b098614ea07ec5850b4216b42278baa81df1f2443c8bfb11e61f4c5cf8ad1026e16140ba80fd175203c458f85a10b5a16ac5d58bb3174a1d6c19e86f10e76115429d84b30b8102b61968331004229ac015833315a20c9c5cf830f06fa0dc42e284fb0a3e144c2908151175e2ea454a82cd015a016c22c80f3007200fc3dc8ba3186a11845d692e907da10a2056c02f02761f3418e80ef04f202fc0b78b1e805f03fc11a402d963e2e5c0438ba480430ccc198832d15a20c9c5cf830f06fa0dc40178a950042171427d851f02a22ebc166875f0f12116407f8101007208d458f80ad00f605ac0168b97017e2dc419c822305d104de0808109163e16845d5402186fa008405680070fed01d643c853a8043008401582810b0a0cb4198802f152a0ccc5688327173e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159401085d50b9e0dec19e86f10b1600b45d786dd0d361cec47b887b00eb14ec01dc477095100b62c58331064e0cb45cf86f1067a0ccc56885650ec20084226817506f6023458f802d11fa222c4be8501152a00945d4402d8e761cf434e869f0c8a191c5d48b9d174a2e5c0438bde805700842ea85cf06660cc41968ad1064e2e7c0158baf00761b8c37f8bb3067a01d45d1856d005a01ee5d48483095101d6226846f08d6118c5358ba1174a08c42f98595150d00ee01085cf0e4d00b62808761004211342e7833306620cb45688175064e2e7c19e80f280571d8401085cf0e4e0dec01085d50dba1a6c370844d0b9e0ccc198832d15a205d41938b9f0dc61bfc38092bf17663384304833d094a2e8423b8483175213fc2c8873b11f223f4439888b099615b41da8ba308c62e92010c32d06620ccc5688327173e0dec1be80210aba16c42dd85690aca2e9c5d5802b17660cf40168baf0a360a0436e86e10b3a1a6c2f88ba500762eb432292a911f62fcc337822f14ea2dc430592be8077023c95f8a74805b0cc4193832d173e00ac5d9833d06662b440108565175615a45d385d9175215b45d185bd0b621574187837d06e203a434e8b1f0b420a0428c851d152a00b45d692b514ea17c4371937903c500b61668ba117521a745cf833d0be60d8408388d30462089c4798a6b172e4aa403d931680570cc4196833315a200842b2802981c22eaa010c33306620cb45688327173e0dec187837100422e8401580b500762eb40168075176601f414087250af615d43aa86e1175619045d785f301aa00a45d2407d86620cb403a8bb300422e8401d8bad08ba0ccc5688327061e0dc42e6807d0a2a148c5d48a9501b20b1203ec331065a01f45d384fb00ea2ecc0168021174200ec5d6845d005602d41998ad102ea0dc45d785f300fe222c2e0882f11ba22f43e98879012e2ea405687550ea6190434d866f06d21b42056c33306620cb45688327173e1b8c37f8bab0212297204bc33306620cb45688327173e0c3c1b88517152a02bc1ff80970dfe2eaa03fc331065a00845d0803b175a2ebc2f9807d00ea2ecc016802b06662b441938b9f061e0dc403f8ba90a2e2a5405780970dfe031a04bc7530dde408c34d86b503c6096c46a9007254e0bc409d407f86620cb42e6858701b22eaa03ec331065a01d45d98021174200ec5d6845d00560dc4399851b015a14745d48baf0dfe2a542f987550ea6190434d8a7d0dca089c2c78b970cb62e9203ac331065a00ec5d6802b00422e8403e828100ea146c5d785f3012d01d6015807d05020cc41968021174200ec5d6845d016a0ccc5688327173e0c3c1b88075175e17cc03f407589f605d428a852317522a5405785911106170418e87d3027603fc0808b1f02d602fc076402d80ea0cc41968021174200ec5d6845d005602d41998ad102ea0c9c5cf830f06e203bc5d780fd17660cf403e828109f61454291851b0e4e2ea405786e30b22222c2e088fd0fa61cf409d86450c8e0404016802e80fb00ac05a8331065a00845d0833315a20c9c5cf830f06fa15fc2bd857517462e9c5d5850500f903f61b887550eae1c9436a828081df01d42f88331065a00845d0803b175a117401580b506662b440ba8327173e0c3c1b8850b00fe2ecc07087550eae2eac39286fd0d3604241408ce1081210a401c813d0f9a4a9c96b883103c6161c54a8517175101fe198832d00422e84285802b016a0ccc5688327173e0c3c1be807f050215fc2ba8ba300fa2eaa03fc331065a025c5d38327173e0cf40108ba10a1600ec5d6845d005602d41998ad102ea0c3c1b885cd01e62ea428b8a95015e03f42ca8599174a2c7c0778b9d0d3e041c0f18231044e23545358b97254e01fc017813a81fb0b340ba8567110503ce2c8869d111623f439d86e30e4d025e198832d00422e8401d8bad08ba00ac2bd873305022ea428e85910d3a1b9454a40758be20cc41968021174200ec5d6845d005602d403a8575050203cc54a80e1012e2ecc5d387330a362ea45d785910d3a1b9204bc32d0662008401580b5007601d42ba828101e62a5427d80970c822e845d6845d06662b440ba8327173e0c3c1b880e117660cf407e85150e4e2ea43718591196503f65d9833d0c8217c45d08bad08ba05d45d782cd254a197c1188a6b00fe00bc0f640f389f61904198832d17422eb422e833315a205d41938b9f0a46145c5d78ba901c22ecc19e85910d3a4bea03ac0970be20cc41968bab00ea03563208331065a00845d0803b175a117401580b506662b441938b9f061e0df4140857f0af62e8c5d383990a0a01f45d9865b172e0c6445e882707b101d61988327065a2e7c1998ad1175604240108ba100762eb422e802b016a05d418783710b9a13ec0568ba7018e145c5d484790b0e1c9c41786e300e9031e5d38b9f15a22eac0848ba1175a117454a82c5175214540f68bae815b0cc41968021174200ec5d6845d00560ccc5688327061e0dc439980ac812f19042f88331065a00845d0803b175a117401580b506662b441938b9f061e0dc45d28097175600a42bd8733050202b65d4851d058a2a5204bc0e10cb900a65d3850508ba05d408485891116170445e87d31852340c1ff813d16e229ac05780390052090201dc02b016a0cc4196802117420ccc5688175064e) (ReplayFast.packedGroup 6 0x8be4d381fa845b12fc5c483bf193e1a3c5f142279722034c3d988d0844b0f44531422388662b32105c94b03e506be12681f303aa067a0c9c193035e0d6c0c1820d049a0c8c55981b10335077625f86a4832707741ad8cf50306064c3aa8f030ea2171458187650dc1064e0d7831306b6064c10580191609086600c81f1801639d20f6c847077d06be1ad81af19ea097c13e8261055a26dc3a841af86b6060c106824d191e0d6c0c1820d049a09f412f835b03060834126827d0cb6179434187530b86171c2cf81ed035e09620f6c183041a093413e85cb18c210a420141e3806625da0eec35b030608cc126833103e631240118cf504b60ab445b870d0ea1064e17d824d042a060e14f86a682c700d41c9811682c3189416940f18d0213940fb4095812a4db407841518e9e167c2d28486827f147c36e413d8b46163209dc3df0bd2139434083c913b215c424641398696068c0d082d106ed04de28d907a8267274423e412784da37cc960412186e20df4109410789324a04430927b0fc2325207ec623062a239c37c40f9891e2b9207ac6810916122429f84d5050103ce2aa84210836107c250828101da03be2d58b8e81db04ac0928325183103ae2aa80a901d60e8c1e2848681d7106c20f83af09420a0426f843f079103a63a08003188219d495a40e1824a0d3c09440d98cc200bc32e40d789624bac1cf40d5881a36e2063c84b107e0eec39a839c815317942aa80a9091902d634b80ad91120c32054c5e50aaa18e424540998aa6122a04bc4210811024e244853f0539023e594863912a9023617784c91092233468440878242330448d407f846e31fa03ec59115d101ee17f870f06ae098203ac37106fa086202cc237015100ee5338a711f6d00be1ad87528057128c1d884a3071d00961f692c480430cc41968021004a29ac237802988d2101a012c02b00420cb4198833315a20c9c5cf837b061e0dc401d80250b6e00a45d0846b08ca11c45d18ba5175a00fc09f85950b1e162411887cf17662ea45d58c350dfe1abc43786ef175e016c5ce82c1005e0cdc09c402986e20c3c1bd8333065a0cc41938b9f004200ac01d802515a22e9c2b4844d00b200bc09d87cd0f9e4b5c42c8029175a01d45d28463174600fc1cc841680eb00842e3832d06620dec1b885950b1e16242cb8bb317522eac58f86ff0d5e2f7c3a98baf173a1a6c160836080530c3c1998331065a00ac193802100760dc45cf837b004a119c5d285950b1200a45d9405986e20c3c1bd8333065a0cc41938b9f004200ac01d80250b8e1134568817500b601645d285950b1e16245d98ba917561bfc35786ef0eaa2ebc5ce864105820cdc03a8bad08da324a03ac2310be64a9202cc46308ce2e8c5d6803f159604fa016c3b5086d0096568802515a22e9c2b4844d02ea01645d68761110a170461a87d308c200b409d405981162e9c568847108da2e841d58ba300b20e6401f8eb68077022c1b8830f06f62e7c5688025174e15a42ea844d02ea02bc07c8075175a11c4233846d17420eac5d28ba300b20e6403d803f19ae00ec2e04075815e0dec2ea80f9017e0dc41878b9f004a2e9c2b4844d02ea1d8403a803f174611ac2318ba1174a01ec417888517f621c453980f5163e035c5d483b507aa125c266407b8b1e165c5d480d7163d01d61188761174e15a42268175007602642e08797254e04f4080802f163e035c5d4858f087a2e92012cba70ad217542d985050a0e142427e8ba1175e2a545d4846b08ca11cc23886af17462e945358bad17660cf4322807506de04040128b1e80eb1f243e788f317e64aa4681869b0be21b7a015c0210baa0cc4196837b00562eb4238846d174201d4285850d175e2a5436e85d70ba101d61998331065a2b44010802b175a11b45d1856d08ea29ac01f8467174a11c45d085d5089a173c1938b9f061e0dc401d885b00ea21541cb83d50efa0ed403d8baa80eb1844010403b8fa609dc09e8093005b016c017402b804211341998331065a2b440ba876100562eac2b2802d08d6118c5d08ba50b1200ec5d484ff076a220c42783d5072e184201dc331065a00ac5d58021005a118c5d2858908d62e842378a6b064e2e7c1998ad1021215943b085d50b8e11342e7817506e200ec5d7850b0be6222c41788bd10f2340c320864517661d54371807480770cc4193832d173e0ccc568802b175600ec1ff8021005a118c5d2858908de29ac2b287610baa11342e7817506f60c3c36e86af09521a6c3568bb309d20cf432289bd170a4bec0758a9480770cc4196802b175600840168463174a16242358ba106662b442b287610baa11340ba8327173e0dec3e492a711e620c42858baf0dba1abc34d81f1176500b61988327065a2e7c1998ad100562eac0848565004211341878ba3005a16245d2846914d600fc118813d0f9e30d404c402d86620cb45d18327173e0ccc568802b175604242b28761004211340ba830f005a2ebc0468b1f007629ac01f807d027a4aec5d4403b865a0cc41938b9f06662b44010844d0baa1d840158bab021215942e7817508e62e84285882f10f200ec29c407d8ec205d401f813d16024a9c02d88311056143c54a402d86620cb40168bb3005600842ea837b0dba1abc35585d50b9e1234254402d86620c9c1968b9f06662b440158bab0212)) (q (ReplayFast.packedGroup 6 0x281480e8feb203e0d1c8104213806600dc7594121806e297a03fc441081615142a78017071a101c3df8281081a149c00c8bcb002601fc09083c909621364109823304ee3f0c3d48fbe84ef0e4413b8feb1e120a6446d427788f6297c01b878c84673f3c3d48fd2842740843d49028824306241cb83e518821c0c2f785e680ff0e5c220840b0a8a101c00b838d0a9e1efc214800d00322f2c009821307ca048403f83fb0cc1048662087490466198418f81211571084e2208bcb080e005c1c6840b0a9e1efc1cb854508520f24109800d06d608cc14084d9096210342938019002609dc2f592b70f2e1ee47fb4233a56a30b41be8ab88427110400c8bcb0026198432e8749024208cc10942779f6a295c7f18fdf1faa294413b47bf8baa11b4235800309e60f223dec03714091ee63d491c514be418a3d4c495114e4d2a3cbc797006e22c47ad879b9ec2042c78c4797a15240b4857810b21311e2e831917d0216450a252cead0a7a3cf20c0c441264e0e340c0883909491e26220859f081505f61ef85e902fa0eba3bed2f503f608fc330417d888205f23adc1c903960932348c69117fa2ffc3458c008d231a443ad8c6c8d231a3c3488c748eb71a34637423d875e08f41d647519586330c64840938bca1d4439f809309151d462f28bee8e7f20e428c82808e7b08fc32f473b806e0e3a098c73102611ce628d8b6e8e530a642648a3319751c969b3818e8e430e4418683590fc21c5e3c0818f03561c46131828b1a7d1c062a4853f155e2dba37fc39f096229e237ec2db05111bc620c829914f62f82377c1bf05321f8a2a0c541065a21b2050c9550c9e028409446e581524a72099c4bf093204ca370c4bf169d1b7e1028d33255e21a2369c75d0ebe1a4a368c497156d1ade2f28365055e1a9a35ac4c31639145e28b84a68d5f11bc253404d809a22e2356c48f16f1019e1c9806712e6034c55087af00d60d72033c39300ce21341df806d00d2288a033c7810f2a019c91046ab8bca48ea353c7410eb21a966db86bc8d3f10cc1774697829e09da33ac4470501033e40780ce8cdf0084394466b8842324a32dc4450501195e32b865b178a1a445e8465b8d1e1a345e3465797622ebc3458ba68cab315462d8d6e826318840984427884e0eaa2ebc0350bad19461ca9192838b0a540e245df837e177c5e04629872a22ea30fcb17178118465968d068c1f22b43284609893213122efc79b0fd1176e936820505162d920e2c1c51999175e0f588908ba7186c7e386148ba33eb430a44f989f23d722e7c53f050117060068e768b7b1eac7fb45bb806e3d822dcc6730c2d15de7638ed705e23ba211bc57717c908ce1198237157116de38984608b67097c09c83f88a0713f428145b18726263a2cec037145d03960728d3e89a31654268447d872611f2162c3930589041e1ca8106815f02bc4fb402d8b1e00b22ccc2ad1b95165e1c98b108b2b02fc6fe436f8b1e0dba2c5c6831255050e1c981428773153c1dc4589830630322b8c5ed0ba50d0e650910481331a1404c407d868601f22b6c51915e905c60b88d8c8ad30e4c49145678d7e169435e405993262534031806d120a01644c34565849a07cc0ea814881cb00240078b6f198203922aec4c102b501ee343807b1e1d04ce1ca81328a7b07ac7b2453b9e163c4c77f8f111df6201c77e453988ce1992292c741182114360f591b68a13136414044bb85260a5465f415d897647340ae910c8a0f12ec8e645038abe2bf2280c449179508561be821489a340ac14a9036897704346fb8fdc89670e544b59346895316947014023869a008a253c5730b360a0224dc0351d7d11f62198625141a0efa23cc4e507911186314824e88bf0abc0bd84e90626117634486c288b71d043e044598aa6100a229c43f08720a0428d80f4889f1a0424644378a6a3d4465a4435876e355c1f88c23043e076c026803105b30b64951441787220f4436686b705a50ffe12681f303a6066a012c51b00490db62e3836c87ab17b43f743a987be17a430a851b13b107b60f68aaa873b10cc9a782050fe22da4328438f87261d121bbc721093d0dbe1da845108690db62228c4086d338f45378e3086c306fc73c435b840a3c621a4c1bf1d51067696c819c867b28ec51291a686770a741d643398f52231a19bc41b05010cce1e88bda86632b0436c84a1075d0cbe0df87e2864b0e54186431d840a187a18cc3950f890bde1c982d282ff10e40bf42f59e4239f2176c2631a7d0ba635f86bd06a23c0a170c4df05bb128c14040ad815a329a08bc035022d0b460298dc500a90b160a184331ba108d62f280d787a2035c65d41778d021afc5b7871f04b903360668ca8823f11b42c640cd803a00346c2401d99520334215801d02e2363408f8b8f1a95033668b80cd003a0e4c0b88d8d006e352c1c685551b62365c31182d310961e9c1df8b6b01f712c42478486803b0e4c1628d2d003a12c40bb401d995200741c9817902e603ec21584b70f2601bc06640fb82e236340ba8173171e2fac6a58db105a235ec51080fa82ef05dc0b9823485a305d40b982f101f50b262aa809684f3153456a417182ee0b14696817102e609e46c280cb0f662d3a162c00919510ade0dc8c6082e332a413c8d85098205c213cc00d195109de2618d1b1aa908d625b87ad0195) (q (ReplayFast.packedGroup 6 0x31ca2fac5f51482281c2fb89828beb17d44bd85f312fd17d62fc85f514051c6e48a868b122d1c0e4b6868b12e1160e0a7895f120601944a8434f81c203b42c1834f0e361c2a2bfc2db19f913ae4d089a50bea25e21a3c703072a03642bf83470d0a137c2728553095348ec2548fda868f1c0c2bf853300260d1c0bf84eb072a03643de87bf001a0e542848ea70d8e3a92284c3951d3d13b633486c72409136e90586c723fd0d1e381857f0a661ef41ca80d902fe1efc33c8a41068e0a042d185a50b4e13b45e58a19149e25b43228f95210e053c86e4347872a1c0c06c853302fe15fc3de87bf0cf2290427587c10962144c28884db0f6e281c1a38395241647fc8439127100e00648ad4347872a0d1c0068e9e868f19a42fb9205210a0d1c00c915889d713ac28447c1a40e483433492008f7f0f7c2f485d08f7b05fc28a82810b37166c2ee457f872a0e442bf8685230a107c52147b9834e1fb22bfc7030a8a15fc38383950e1a173c521841f0a6515fe2bf8a428f530ec41bf83ae8f1b0fac140478991121a4a3bec12f12591dee19b84a308b22a0c1d6476d821e040c4c59333125d1d4e8348f6f029e42f2381c39507260e348c9402180421cb236cc9ef13fa1a2c4fc45cf81b2173a360c391072605f48c1465d8a660cde20f83368bdf0e4439885ef024641da328c4e52309048e1c890cb23c647940918f7e8c1b01dc4d745ef8be21b1c36c8a4e8083010401e803f1321010649b8041125d173e27284a88b3f0e4c328457393d6242c01f89348ab70e444aa809900ee28fc4ab455180560a02059ca29016602c44ea80c91291151e398812f129114ee1ca91848a670e541c8918481c70e441c9861b0ec606e4071911a89b30e441c99182888313146618a9087032df4986436b893a056418641e3828610cc9ac417d802e1104006802f116a036203fce1f0066384a017c0d908ee01fc220802f03c62e0c29989fb02f9078e01780d908ee01fc220905706d6078c578838118822fc420541e3a156004c7ae80d900fe464429a83951db2078c7f9436b888200bc85580131eba00dc82b80d900fe464429a847708160dac52f918e805f110420585510a8e101c0178481801a39ca0bec441090205f42038277083e00be220817f02fa0c2c14083c909b200ba240c0d908ee01fc22083c9195e102c2038573085111ee0cf89a70ef90c86130832104b911b60f58edc87cb46ac38991a686d711042038573003201fc00989fb0ab60f242cf86650cba19cc3068d4f0d810c7e8d18623235509de2cf836c805f01fc220802f08da060206cc0d90b8100be03f84410cc219743c4802e842715242e7412182420366220840700fe110406c83c908d6102c2a483e50ada03d40c0c2131881036603f844109ca137c269840b094e11b406c41218882102c090807f088215cc0c08551230a05fc0be830b050231041e484d9042700bc3a9866106ea4ad20c0c1210ae601fc2ad859f06da05f48c241218882101a03fc00d071a01fc750807f0882101c2068bcb0026003410981211c52396c01b83688243060403f8441081615142a78017071a101c3df82810a4e2f2c0098277063e47847bd8121218d0c7e2208407081615142a78017071a1efc14082770426060403f85271796004c0068b831dc20c7c52f8033006a3cd2109c07f00263c342208bcb00fe3f440c0807f0882102c2a2854f002e0e3420387bf0502149c01b8a5f04ee409a0c0c01700fe3f0400b807f00263c942208bcb002e01fc8198441071a005c1ca807f081615142a784070f7e0a042068181006e0da41098b83264a17b4762908d18ca41021b4c4970385084e00b907480ff110420585450a9e005c1c684070f7e0a042068bcb0026003403f8277042612c41e483cb06160da41b584c31e72415a1b5ce591c4a1db474843699cba38bc3b68e9684271104203840b0a8a153c00b838d0f7e0a0413b807f0a4e2f2c009800d04263a9c18f8f290f7a40da18fc395081a2f2c72e8e2f006e078c70c84210ef63a5a13bc0e90e82136436a92da842701fc220838d001a005c10982771e72392a13bc213002e0e340068e4b04261a6c03f8441081615142a78017071a101c3df82810a4e060400c8bcb072a1204431886110d623243f0827702fa2e0c99285ed188217943978671063e40ec8288c3f1d790c7e354828b052a098481f9071187e3b0213bc017003240c469d8a472095084e03f8441071a101c2068bcb0026084c79c800d072209dc14c8e2511b6396213bc01922ba493c51a909c842701fc220838d1796004c0068019042605f47358e911d2a395471084990d2d084e34d8441002e0e34203840b0a9e1efc293800d0032310439787030ce2084c240886311921aa41458297053209847344213803211042058017071a101c2a787bf18821c0c2f385270e5e084c2f6827684670a641198d3884ef006487e8b27234e201c89d4213a30a120443188c90d520a6489b407f8882102c2a78407001a01fc10983c9061638e2109c441081615142a78017071a101c3df82810a4e060400680191796004c25883c509b2084c0be8fe71f76402c7828fcb201a12040a782991a6d084e5e5852718821c0c10985e6846749c43544213842606243db8c7720161ef4782421386d217bc29d8b83042608cc5028fbe8467) (ReplayFast.packedGroup 6 0xcdc1fa9192874b0e4c71d43419df204bc86c40b3872602cc5279019202e1b1c80841058802016421f810506820fd419b43418802041400b805906821b8c21f8395072204841fe85cd074a114e340845318150e96594800d07220064243851b074a3a4a1fec401020a10fc2318059050215e424343a58dc60e443a782b91d2e1cc42758a370d42279a059c0b312510d3e09084f8820b006421f865d020a00346e141058b9a0d043718443087e0e541c8812108c610ac185802518f600341a785ed18ae1c9c1fe8105002e4a742848e25072a3a847368e4b19963a12082c3fd0dc60e543a78e9f0bea06e43718395074a04148af915d023a45621d2c3951f2e3e4c08e8f98820b0e542f08205269e1fc45b486531bca0412012c0250f7d0d0621f8395072204842008059074a0c2c19b801907ea0d043db800d258a0d3e1ca8c7b1d3e0ff41ca81e1069e3a821fec3951d450d3e1ca8e630cd22c644bf434180b210041d2843f066e0fd400c8443072a0e4409084630856146c1d387bf002e31ec1a090892412483c7cd916124060ff4665929d23a10d061ca839102420e94231843f066e146c3df8c7b002e00341d3805908020c2c1fa8019083e1084221842b069e4adc95f8169028a0ae423583410f8213ac26d84ed1f22473c84190db0dbe455a275ca4f14621a8c4f04341872a28e44b48a2d13ba0d044a044a799060b5c6f6446b872a1d5c1b9837503ca145a1fec3952412483c9019213115248421fac4a1090d0e961c880590a662fac8c8437f927a252434e8944868f1914522413d88d60fd2058c71312e101661c8805923120e541c880b1024201641a39191231646142728f8d231e1cc48c6871319aa294a081c731046502c626c805981c60e4c210841b016201641ef810303d205245734103883602c41bf8513066e169c09e83310746255402c83df068e01dc1c990ad22e634444c589f312ae3094081893486631084076413d883602c402c83df0b3d01661ca8393027a464c058837f083e0a7428983370b4e1694210813d07fa0e8c1d280e3068e0e4c4aa84e109c60cc4393836d171e001c33c84a703f22b9c27580591f0d129e03b8393134e067c97a87d105c21c0c36c8753078b344485642e1872641f486a85831f1504f61e280b18842129c05885790a220a042d385a5074e04f42ec80e3068e0e4c170854b01e61384271872706620b2c4d3819f25ea30b43e880890bea3e1c83c8583219d152e2cf82e18162003417045178bea4682170c51105c20e5473b44a7816214441ca84a705c21702253c421016215e428882810bb20e541c984a72325139e193872a894f169c2d28579074e038c1a380f309c21c9c16589a7033e06840fd857f047e1872165c39303f22b9c4ce894d135226ac3b686e721b102c62a587b7081a038c1a38421083e129c1e092c50816155410985170a2a0514273839315ce0e4c4c98979132e26344d2891d125e114416585f901621e12253d2c5083e10843db840d0b1a129c2ee458d81c60e541c985150b1a47a431f91208b1b1454071839501b2003433c85f51d3d152e3db8395072616342a583c72241152e2d183370a2a184c210840d01c6152c1e3863f872a0e4c2f08eed23ce07ac2fa8667185a11fc4c685f91349152e28a80e30a95184e1ca8393078e47a22c6c5a308021632273c3930bc207a461685f523e647bc80891f122461c4c31f40e381c613cc27385a30c260b743d4841f08020a742c6c48b0bca16323d4c0e309e6139c2d1861305ba1ea4289829d042600aa16ec51105b91ea61d580e28c27139c071846508c60eac27984830c71139e1a380e309e6184c2ea85c50a26144420587a914ea2e0c2f487b709aa0f041c9840703023eac0fc8ae71352264c4d084e70d5d1ea607186130a221ea4205464594a6191450d473387264662357d1fd23ea1c4c8fd4651a3f247f433491f28c27038c203841b094e102a303c6e7233d01061c980411d3a3bc43348eee8247191409145ef872607e457389931342139c74e459b8c6226821e0c4d309be0cdc2ad84df09a60cdc21c83c105c20eaa2adc17f0426100a279c3950b82167a273c3470c8a19244d58faf130d090e11d88d8820b481c398920881c70e441ca918501c61364273839120ad038e26c8395072219441c8918f068e0e448c880bf020a13cc07184f70b86166a071c0bf020a13cc27a8243068e0e441c985cd0baa144c28a92e90c0e156c2f3868923b2472c14b80e28ab702fc1c8839322a20a642f3839307224754344872723b20ae438989e289e7090c1a38391072a03647c68fab1afe360c2e385d508ea00642798013042e4b7c3e44105820a14ca091c649138d041636084d909be134c1a38f8d017e004c35784390502084c08286130ab64cac091455b8f7a4b7a091c213068e3e3405f839115da048c2ad87310bde25d448c89c7230e13e403081cf094a07e44d5455b817e2bb41c891df21923df4389814f0ab61ccc4b846af8026134c05f8b8f15da4cac3e2840b0d5e101a3e2c7c50f9a1cc45248649143d1f361c890c90b063df23e2c3910f891f2657684f90f8b26e448489c712a21cc40318f7c8f7b160407047038e06258a3bec3931a611c6e38d89108c7f09d431f45f7829e1df2213c2810bee109c2f483fc884f128c21345f78946)))) (q (q (ReplayFast.packedGroup 6 0x3dc02c8641007a008401583ab07621794244848b053a144c1098b8307d617ba010c15101ee00f408780a702d604141c984a30e4e05e4010815d005207fa0bcc0f702a200f40b5804902f200a625181e50476042401482d08477128425185dd165107962aa80a916520cec6bb4179821e054405380f709461c9c0b58105072605e40f2409387560ec4232809283ff07e40f2cae702d105e61948289070607fa010c03d1396273c31886350042274a0b6c43d0ce905ae0a880f7007a230c251810f014e1c9c32c8519020a016432083932336465c8cf8713148a19243238ad91436294c1f4828e82d300f44d4859b132105462cf810f8032004c07b8059007a0e540308122820b03dc02c8641007a043c07b80590c8204141ef8afa824744ec1028f60820b00f402c864101ee04142388afb076e048c084840882470e541c98e98821f0eb42f48c7b080d04161d885e915f503de09184d90d820e4400c84f880b301643608391231502c628c851316dd016601e8059016203dc100859f00560eac1d885e5091612242a48513053a0a04238866081ef0e541c99193007a128403640b180b21cca015c53f0055029e01e849e811301b42508b3280db101c204843b0425016602c803d00c3018425083dd075501860bf855b042610fc2a84059872a0e4409091a4809b3754094404b8112003c4b2816a807b00f4091803d07220e541c9810f02d2043c07b8059020a029c5c78cc1165215245b7856d0d120e541c9806d1426257c500859302e60d1403084ff121e11bc0268213132637e428d822112422864061875f059a133443b8c1d061e0c6c025893880db043c07b8059020a029c5c78cc1165215245b7856d0d120e2c5f5803d07220e4c0f2806d08de259c4ad82130a3625b40a8896907f600348ed91d923aa1c9c058415188a213fc1c883930c9217cc1b7815107a5043e07b8059020a029c5c78cc1165215245b7856d0d12043c5f5803d072a0e4c4dc89bb12a226cc2c984ff02da018c484846f042637e428d891f1382030c1668715099905b61c8839507263ddc7c1812108f23df43a78f810e62271a07bc10f020a01640538beb171e00f41c8816d01ee28fc03b817883cb01b4032890282f30e441ca839312ae26bc4f6806d02d33ddc00c834e81ef05b4087810500b2029c5f58b8f007a0e4407b8077147e25741c8839313fe26bc4f6864b002e19948eb40f782da016408280a7171e25745f5803d07220e5407b816902ce4acc2e1833506e20d5451f89d713fe27cc4f886a30a6e1cac4fe416d807a048e1c883930026001c747410f87220e540918121021d0546427885c824700f426c410f8032004c10b40a7872214ec01ec10500b200f405383a3079104262508212814f00f408280590212029c2a48486814f01640828421007a04241e483e100264a7c1ca83910242006420d810f0b0a19e41ca91a1014e085c0a8817902da16842d6812282f30e547b0416d872a36d40aaca1712d2018c4894151872a4692091ca3d145228dc50f8a491232157c27e84550ec2048c0bc877c821f0164082803d0212043c2d0840a821f0164082803d02121cbc2d7854f07920f8420d83950722048494f86790e5e0e548d18a7507ca0e541a38ea282130c2c1e440afa026406c3899016807b0164082859f171e107c2108145007a2fac1ca8393015e2ca424380770e4e12841d183370b0a042405981f918c208ec0fd837b023a27b44f8893513fa27a408781750eba15bc27f84510dba220c34d8873099504761e29172821f0e4c49a89fd139227e434690d51dea04bc80b410987262674497898b1352042437690d881674b640aa40af820a01642cf8beb171e106c10984a116de01dc2a4841f0842051401e839301ea29d408780af0f6e315c3ba83ef0cfa06040a880b3023a4b640aa89a913162684374865082ab0ca40fd411d98c2320c11d824103f60dc41bd81e5002206c400a816d074a0b8426d871b0e06018c34840af872607e402480af1fe9043e1c985230a421edc0fc80490cae141c4c4403d8842041402c859f17d6106c20f8b8f007a084c205403d828a0e4c57385ed03d20b5c0a48c830942315c3ba8b6f0f6e19f41f7824105060e4c196810f023a00f44a3893b128a2504319868b23ed04761c989170e36244c31991f6821f01dc1c985770db23bd2082c3fd08420fd422385ab0b5211142e285c3020a100402c8395072603b40a284ed023a3bb47c2900f219a04bc496893f021e24d40aa923509d50556097892d127e043c49a8949072a0e4c8f6873109ce055208ec059080204141fa85c3088a0ff421085ab01da13b40a284470b5217141c98b2917d6113c2438727091e047426d83410012395c1c9837f1de23bac77a8ef904da0bc42db411d8726404c80d9019023a405a1bfc4db025e05544a4837f127913b60a28395072647ac779901521a62fac09787270d5e251a275c12f127a252438381550cfe0dfe1bf86a3057a24ca0aac12f072a24b44a4893f128e055429b44db87263e3c7c48eaf1e623e2c0978713128d0d061c983411dee406486b85f720fd0d061c9834109b613ac86c90d1023a4352275c393029e3b0c2a3908089b73ef40a78fcc86830e4c4ba892d0e620d0480d446b91c6121a1fac3f507fb041426c43f5820a0e541c980590802) (q (ReplayFast.packedGroup 6 0x1ee5f584df0aa6055c2a0807a8a2f464c0be91a48a2712a42bd870d0b9e1c1a287c2990725142614a80c08a0f07a4206805e895712ac62a44fb85160702279c20515550af636e82bd05b60972276c2970289136e3418ce109b513ae14b82cc89cf09ac0a243fd87fa42e226dc2ad079a19b40f3c00b06120dcc1ba834d03ce226226cc26b06a50ff685883fd216d13360058e50899709d422044bb84ea0d4a0d4d22924661d040d581a9051608043ac8c7d0cc912de44782aa89571fac186449385260dfa242c2e31439120e145816888eb07445fb446f8daa08f2174c68305d20982234d249060911560bd82af05d111460e887f4889b07ac1a9436b84c60d92010c02106d502b601080ac844b00841124131804204c2223c0210bbd11060108aac863b008418e443d8042187a21dc0210bad10e60108ab08807008444643fd8042265208bc021022d0fee0108b3487ab00841ea41618042058207ec02101f9044e010811287eb00843c143eb8042279208ac02102290f96010859c818b008406243e180422a02060c02101810f76010896e833300840cc415f8042057a0dec02103790f6e010933e87a7008424943c58042250a0a3c021028d0ea60108778874b00843f743958042376a1c9c02111b50e460108bb6870b008445d437f8042379a1b7c02111290d76010889286b300845a14353804222420cac02103290d3e01087fe8237008408d434780421daa1a2c0210db50d06010881e867700843dd43358042178a10ec02104390cb60108df480bf008402f43298042368a193c021096d0c6e01084aa862b00841ed430f80420d72186c02106b10c2e0108314860b008418642df80420b7a169c02105a50aae01082aa800b008400242e18042227a166c02116b90b2e0109266853b0d9415786a50b150a3e4568f588497123c38c42418a1e12ea048c77101220ea490e423b897e28120e8c02103a1027e04f83c88463008443e422386420c241b98288842b098c57f41ff853205a20f2c1bf02d106d60068e50835b19dc30a4179893209b46924175897e11020b9c02102361c4c2068d0b0d3103e62f6912b0bda092c07c926482d710cc10287b482d3008451540278042105401341558d023c720a8c1cf0c2e2d643b14145804206b2011c9a300461d9209cd23324520ef454281aa816b008405a41218042289c936411d9a7e04e43274109840a088a082c3ef0f1904063a087370a3600f207bc4091b22380207ac29900cd038e7d3919e81b7008447640818ebe09ac1328080815f09a47e440a785e23cba04fc3cb00424d8204ac681091618e42274075a2f2357c85940638c1636da025c0210e8901063938a750946255201ec6bb1a0a1b0a016c1e902910086279803d005a004c24f8041072a0e440168121004215ec02580750e55012e02087df007a00b496f8061012a193c69f832706960c22010c03d005a4b7c030804b012a0084025802d072a0e44090803d25be01044e18063087210fc1e389bb136a15ac3ae8b29198214fc109895108a61cfc27d851b0a3a05cc2c9874f1366270448f8105138d02560108391147e1832031c041007a018c241840480c700f4010804b138600b403083950722048401e8021136a0e4404a89bf00c6261c31b9188812b00f401089b5072218c48c4406382220f22025c02d072a0e44090932a808300f4203803d008200b496f849f00c20e4421c821309a62dbc51f803d093e01041ca8391005a048421c821325be004c2698b6f004201dc99589ae808300f4204402d805a00f4203402d805a00f404984d8807f1a0407a8549091500b6053803d07261364251872701b61554084802d070a119c23482d1028a07e457380f7132224bc482803f1de100b626c80db0212155401e8041005a027c168402d807a136406d81090082324c02d844d090612142aa8549014e128c3938145005a11c4239811d08e6012c55f8062805b00f41c9865903f22b9c4c68991125e264c4cd89a909fe00b42b581750b1e1d7442f406387d2004400780630c9e19b438f82cf06a62302031c34d042a0c22020c0db0aaa029c26c84a30e4e042401e80e30cb211c423982d1028a047466083eb07d2113424184a1004201b402082e30cda02bc4da89bb126226fc4dc89511212018c2c78101046200fc04a40af836a085a020c021007a02bc4fe89c3148a010448b40af872602bc26d8ad902a901066248040823b00f41c9811d00ee27ac4fe857313ea18c477840e381b6136408485550a92128c053803d0726038c5788029023a0542071c72700420e4c0a281f915ce261c4c989a9265202bc4a684db00c6241423a80f7232d036e01e8405007a136425180e316520a7406d80a90759036e053803d09b21284251810f02da038c06d8b290b4605a414e865905ba11a43938cc113322144165416986a21d52071c0e309b2128c250816d007a043c05387270726054432c8465051e4b7c03b89fd13e6181c4ff415180420e4c024815d139226b41a680750609038e26c803d014e0e4c17180db25be047206dc4a3072619b459480db0d62038c2d182dd053a119c23485f50c3a00c474d410f880610ec32d41058d3a030c22b8af681ef00f40b480f70c6618dc50540f7807a284431a8a4480b30bc41274021821e00841c99196804305ac0a8810f020a) (ReplayFast.packedGroup 6 0x11b491e408b803a086c0458007006a070a045c08b006a1e543708d430173463c95f87950ad22d3c45584b108922d1a045c0350f2a2104265808b048e4632045c12f006a0c3c3d283150f2206ac24b81b9073e498405c83cb031601160738045011600c2265cff3167e3ffa21dc4c110162d42216c84b24f614aa123c49903290076123801d085a16147ad8f63088e3c02216c247003a16142168ed71dbe111c75a442d87ba1fa421681bf00ba276c0c7442da2ee46c428e91ac803b091c00e85851d5a3d8c2b784ee87b3153c087401d848e161400e8edf037e3ad42658ee480e310cc18e401d8a12091c038821b003a16141ee87e907b206fc02e852323450f668d691b1187e3fe21a9c1bf00b900762c28327003a4afc1ec86b7035206fc8d6905d087613041a9839287b314342c6423b8012417200ec79510d621344b588cf0fd20074371853d097e3ea411d930f24ca14ac24785050abe149c298842d08660f2c1d58cb70722107c3af86ab1116220c3978627109e1aa40f5805d0f720f6229ed1b3037e01748dd452b9f52330c9324509848e161403885091db1148e0608711088114268c381bf01820d4c220424780e2091c28485851eba3d6c2f492bf03a23dac409858e8a13086c12380710a12148c709821b048e01c428485230bd24afc1ee88131ce23a045348e7e8a4717a495f8585076e355c24785230a563b74218c685086114ae670868522ea468c28e91a68863106c2bc84308a471e544358fa922fe1ddc2914509a2e23b648c6851d231113be7b080991e023da424781948863154c5f5845105b9091e123858500e2086c3438ce1086111462d2923a88631a1c8c28553165225542588257085611641c588be848f1a1c038824719c239ca123c07104361614123868704a333847ae42478d0e091c6708ed9231210ec13183f906ca0a2c82b84c10725091e343824719c23b6400e879510d621344b588cf0dc619046709189231e463421d84bf261e08ec9328fa9085a10c429585050d1e32da123c7950dc215aa038c25100e2091c10d8e1f0b0a1e5442684ef1c260d8473c80c108a232ec1458ac51cf913be7098e811ce20d8428442518436091c03882510b0a14f2128c58503870d840d54071848e086c03885850b3e39da038c0710b0a091c10d896b0f2a204c462886b0b36086c3ca886b12d6231440982510cfe39fc24a84ef0386385420a8e8680e31614123821b00e214f62d38e7680e3091c10d81f90b0a25ac3f48071200a14f470840718b564afc2c2879510d606ac0dc8e7f092a235c62384b100e21d042c58e4680e316140d282171c6a01c40ca8e168b5716143ca886b0b56390471f84951f5116ae24b8fa91d01143e264850e8b3b0a645f04247848e086c2c285ab0b3e45d48d391a30b3a2b7a2d5c5850b4e3b748d391a3082a16740e1459f97d60264258848f0b3d169e2a98955091e2ca4258859f84ae167c0e145a1a2ea46a453491a68b3f10ac20684588b3b123c24e80991fed15ce0df81a8848f091c10d85850f2a21ac4b588c5102615cc2cdc59b0cfe3d6c2778f688b3716144b588131ed63d6c2c7ca691ed115ce123821b0b0a1e54435896b118a204c128867f0b3612542778ed7113645e2128c79510d6094424a8fa90a9646ec20a8ee684a30c543c8896b102646e48e28ee522fa07ac20a823b052a4c0c128456ba3821dcc2914247848e16140d581bf0ae63fe21a9c2630ad5091e10d858512d61fd43ca82470b1e1674252835304c620d4436828b05520a8c12692211ece19cc5aa459d967e166e8dc8ee515d6226a2c7c21b0b0a1e5459f86e12389091e0fc821b0b0a06ac0dc879510d6069432082170b1e4afc03884a51ed20d4c623826306ca3c62038c687064e1e4c3ca884d0866154410283bf051601c4258826106422b3c04582ff0c061b5c123824c8b1f16144b5858f02863d922c7c795109a1dcc219930f0a4700248324451806e114223fc1bf08fd092e1d585270495086e291821b001a004c0be8e1f0b3639f2291c21b0b1e0a1c0068e730a46086c2c78013001a005c23b81a501fe164c01b8797010a4ada2cdc55b1cf1163e10d80130b0a05f4291858f12d61fa43fa859b1ce639fc2ce8e7906c231542868f008b3b3384689867f1c3e39f47408f4d1ce1166e291821b002616142c78593800a350a2c7c00d043514360df855b12d63b8c28693528b1b46bc1c291ac8b0b00d401b8eac8ae7125c76f8547914246b226cc62106190eb62108b83081201e4168421b8922086a172c40d1925086e10d852305ca15cc8b99195088e3fd210dc523043619fc67084d88437086c291854723360eb48b9919d232e09ac14a8a9f028a460c3358b06875b0b942c29183050f10845c184090bd20a1c1d64585800a2cfa2a3c5231a26136624882e52336001459f91828437148c57385470436466c26c9172843717c4689919b23063b6c24a892710d6210446388d725020e8410d86d30a6214ac208841509fe375c6464583852a31622b9c2e5232a15be0df81ab92d611043fa8263035615ae145883488ff07ac334862108fd156e01b83948aa300dc090454b806e070a2a3c0351db514ee2a9808e8a6f00dc1c24533893a0652291c38d0a4317048c9451d84d610ea289c09917d61a142a9815709be144a228c451269d))) (q (ReplayFast.packedGroup 6 0x2a7207bc42b04ae12fc23183b3085203dc2e1844b030a47148c78a9f2375011e01780031e5e00cc1ee87e9008e42ac0028b4f216612fc02e90b9037e19fc67090b081bb00bc0968369030e03721b4c5590a2a2f2a06ecbcb0856156412b84c106d2002406e8e708a2b037429e43698a7a4152096c369000642a47978687006626c4670836f2161011e28a8495216d00be001802f0a3e011c76d800d1c25011e6dc840d17961564291843f001a005c070812d1c3e00cc18a8791008e07ac73d452395ce39d40049059052623ac8cd451f9d8e3cbc019852c805f00bc5e585590a4614f48b98395801a39c2017c0730a3e157c1cb802f00063b1c797803321521a1c67083948abf000c8564395a16a0e548584531a0ae34cc8c5407380e614c41b4453d8d0e0c0429e85a90e1d14f6985830118d604aa298cdb91796118c2ac853101c21604214453188c6170c2144369800642ac0018ec700063cbc0198005167e42da039c00306d214c45e58db90ab210ac0d28f5d1db2460c019817d062a13e49568073029a03b2298c017218914b6856817d216a0e1485943698a3e36e42068369002e39d21b4c00d1ebe3b6c7fa803306d1147e001851e8a47037400b917281bb1564985830101ba04aa28fc017215914568598f2f11363b1a1d6c033000901e624b9152800711dc001851508ee01e41d6451d802643ea1d6c003075a145600e85970ff91436097826d093202f2284d2bf0eb2181428a83b90812108c2ee43ad875a000a18ec4bb21fe3cf418e9100875b007425d801d075a0a4c2a88f3c875b00741d645059e8205f47a244bba1f605f4881446d806a00dc75543ada1f6086e00b903c82030bdc073d27b109612fc365400380060074065c0071cbd01e600980e68007007479e83ad043601e400e846d221e4444001910b08422e0c204842b2226149c9428071251a446488a84b10cfe04041dc87370a3e0eaa001c01d222200dc1e88e61001240fc260814f15ae33a456386f11086212488c88870f5e034c06587990bf6180433381a717ea10ac2198003222911b61d6821b00f2007423690fd003a0ecc87c90ff08422e0c204842b256e4404293881100e22a9c88186b7207911b61d6821b003a43f400e803721fe0f443c387fc875b007479e8079050e007487c821b00f20eb401b85f1003a1e543709107257e11b41a1421b803a3cf401b801d21f605f48818385220101e61d6801d21ee01e400e8f3c80f301e410d8585003a43fc28291031fae1e54435801d0976441c95f86b7220a307c81e4505840a10cc4b588b31bca4402277c6b7257d12ee3ca86e0875b007487e421b81ce007454640e7803a43ea03cc079003a43e468990f680f3161400e800521fa0e5c5288b3f1e8e3b4444d912c803b0e3400e80790385007603c838d0b76086c073801d03a21fa41d68f091f2206fc62a8f96875b143c2dd832723420eb42b991a8803b00741c6821b00f2039c25d80ff230a416c2108b830a5a00242048a4301560b4225dc38d0b7646844838b8081cf007403c84bb050e039a25dc287071a3d8401b830f0f4a3fdc8d3833d04ea1eac25d80bd081a1f521d6cf610ee64692123c38d1ced01e610d801d00f2165c12380ff075a086c03c8597048e001c73984dd9cfe2a7c73d42af84d21c8a123c477003a086c1d980ff048e10845c1852d050e102452182d10856149c2a79285251a112c25882af01570e1c5cd80aa855f1084204854f148604142b183ab0bca00240809064848f086c1578e731c6a091c70f42af855e002482b42af80123ee478c8247892e20f455b408b95e22be203cc01d01fe022c2108b8308120b4403c801d011610842048527170610ac10d8aa7048e0074045828704362e0c21584210812149c94282af22ee45f40df8610855f007426e80371ed60abc78c44dd800a15bc4358d072361091e00e808b084210242938b830856086c553821b076600740458b83084210242a784770a5a112c143842b0a4e4a147f89001048e4ada265c00f20ad022e0458d3d088e001c73f8bd31cf5111e0038e72848f3fc435b8fb88117086c00e82470116130422384cb257e13747ae918d06ba21ac60f44dd892e021401b854b0e6a095a265c4c114b22d3a223c21b003a091c80092bf1fe611b47ff408b8436022c2239057003a0abc8b84447a57e007410d844720c611b659f883d0109111e00e8009055e3d6c01b8592855f19fc1b2817b055e0bec14482db0ace1af435f870509ba0e24204408b8116091c8c78a590da1022e04584ca848f1b8404586e1107a02e47ae408b907a3c0200ec08b003a001c709408b803a022c1234353852a0faa123c38d0387001c73b408b811600740e18035043625ac3f48247000e0d4c71a41ab83560d4e1a981bf088e01748bc4353a2ee46b4134844c848f00d43ca86e10bd24afc8bf8597001e41920e1c01d0386022a074cc93089203a20e1c03512d61fa43438ce1000e0d8402e856f235906ae7fc83531ff5022e04581ab071a3b720d5c08b03173b6475a84971dca2b7477040b9892e44ba045c21b011602e4073c38d230902e601a859f01cd022e045801d043600d40c580b9230e45c42238ff2817300d43ca86e10171062e01a8795167e3ffc24b88a12371022e1c6808b230a039e01a83150f223fdc8d18035082a) (q (ReplayFast.packedGroup 6 0x5c82e456f813e05f40df87210c4a15ba1a5cf8d130a1d3a197c0bf0d3605f434485930b2a155c14c91af06960cba2cac17d1e560c341ae90990aaa4b7c4aa840d091e05922c9c69b017e1a248da91470dde0d2e131825d0c9e0d2c15d837b0612163e2aa808e887300642c6817d09f2464489b918b230e4d0c31284388b1b01ec04f458b8532154204fc17d013d160e102862501b5057e2ab917e813f027c0af917a8aeb0034744415f813e3d6c04f90f7013e00641c691810aea45c4312857902be003472945798c4a0e421f1c3e3042515d68c091490c4a15040af909a8a870034746409f80320e341d9809f09763cf488490e70a86086a2b9c29507e9044e01b82f10225027e04f84b48adf005c830456b806e0bc41d4451f806e0c3c5cc84ad242d029e31280a707b50f1e5cc830a813f027c551415f8aaa4b7c2068837091e121c1e38b8e813f00641c6851f02be027c2aa8157002e00342b5904907ea0a54727456ba5be10342aa81570a8618948a282ab106e1cc414b88c9091e1aa42b3c4b1090d027e3128017001a027c186834f1c85027e312856709ca1a040ab84890a7e123c229809e8acf159c01b859507ea42622b3c6251bb1057e00b800d1c92147c0af855502ae00648c78557226d057e00c8017001a392427c90ab226e00dc0af451f871a147a2afc13f0c2d13ae31284ea8aaf0a641fa454385260fd22a0c62506830d74186422384460972175c29505d50ade21c8d32837b0d0415b81bc8a7b462408a919088d311a41cf435386a64bf415bc263056d14e61a081b90342098c0de40f1a64e03c2298c1a10f46068a296c1e90235148e42083c88a3f003474144678532418a221c2050439047e08f8091004a4a7c23384428a3b427c1c290a087932dbc6f483c88a2b005c83345138d4208b434a4509802e412227ad16d1c5a45ba0a8c00b02a1129e2f684a689bb12843bd445382fa114a21dc5c3087511563418454853b1a0c14e40258baa009223fc27511490f7e33f86a686631a0c2d9407b82fa01ea020c54100810b062aa8330803b11dc00e402b883e00aa075c0eb25bd03b6076836884830624001413b8582090208fc13b0122137c1ef85e9023e3f82221c0910f7e35fc1c186dc8877150c4aa857d01c110760e8816086f3170c0a0854301c100be343802e83fb123c0fe40cf909248cc3d780ce86df001c73c431d98260512188c00d23050c060038e46855f002470f422d91120c12113c43924d9071e2ab83010a822b6a0e0c51b0d7506ae3a0853916a5062e2648299044d041e3a0867f10ca037638485750e5903660518ab8810710cc102828e805f337412f4003871a000a00ec0d90a25000e00e800321f900760418559179636e41bc801d0006070a00ec38d00063d84001801d01ba42bc0178db9083a108c5e585590b82464c73b800920b60a4c03384c9235219fc95f841301ed00be01790ae81bb000c06e80830ab22f2c6dc837906d23d8476e8033234607ac08391930ede0dbc4098b27257e1682083c559179636e41bc85c081bb000c0418bcb1b7215641bc840d1ec23b7401985bd234d020e00e8003071a42ba017c36922e9000e01780031b72108404180dd01da003c87c80071cc2042c72240dd810600bc0018db90842037487c40f7889616a491d40dd80060da404180dd01061fea06ed0f7021640f2041c02f000636e42108bcb0856020c06e8501001e03dc82b9189030e462a07bc00f01da001c07b40dd9b721084206836901ba041c7ae905722e204b6260829300cd041e0d281070216417c54f878a820f069482a8cf90f1503766dc8421001239cc1b484dd1ce1020e01780031b7210845e580830886460c0078bcb088603b406e4083805e000c04183691b72108408391831eba45c40be8531115610e2083c08300060da406e800d01ef39c40858e468107005c0048e74808f0a2c28440038006424c001802f008e10842048527216642dc0838fc880e742b40be90b4805f03dc039802f01062f2c280842b220644040078621063240f207bc02f1d9a00bc03980831e7a00cc5e5842b04ae13043fe4073805e1474039802f01062f2c6dc842b08c643ec0be843f063a009419b4073805e01cc04181c71795020e0019093005f00bc07b800f025a2f2c215850101063b847718ebf030f188418c4083825a020c07b8db903f210345e5842b005e03b42808013001e061c33f8ce1031607ac0d581c108760a4c62c8ff88383418402f905c835745dc23f917a831745e48d6843b20bd061e23b81a5057213d40c381eb031606ac2608293176906ae7dc858320c9062e82a8b4b0631061e8bc91bb055e3fea096c02f002603dc57380ed0a0246648cb8621061a1fac0ae819081ef00bc00180071ca103b62ac8bcb06020c42041c0471b7200bc5e58559010603b206ed059021645ca023c003216e42ac7e48bd3216500be017804701ba03dc5e5842b06d23b5c0968edf08763afc0048e12825b17a495f8ee7052a08b477240f7808e062a06ec0031d8e011e01780dd008e2f2c21580f7025a00cc25281871ec607041498e1f00123c620c3c5e9257e3dac14a822d1ed104b65e5842b0492095c25f84c103a21fa4096867f19c206aa096d06500123a0207bc0471b7210345e5855901ba00bc07b80331eba3c0424b8269094a) (ReplayFast.packedGroup 6 0x5ec242829c82af0b4c93d84c10d920c62073c30b113a0b4c00191091fae49ec0739101220e441424c8c1f0e2640f41b58698818f055c874910f02c24444169910b07a2031a0b0c2d3061a058479f81530cd6155476783e1212905864258161212a00dc19441618aaa2e3c96f842b01e6159c1df415782ae424c72f800706823cf20afc14f0315055e2c790fc8243439c87f9103024243ea0a3c49708d104860658120822715544aa8b290a22128c07981128127108401480931705048679e80712201044e0b6840481e30c6c4e692490dfd030e34484e908be1232060c0c126ca0faa053c49705e210da04fc49724c101ee8808241237901ce40a9124803b004c00e40659c1a0c3a030c299028d013e0e9819e803b005c00e80610766027c039401d80c2027c7978019013e0184816801d009e0194030817d02c242ec1a5807b2131027e027855504362ca203dc0c32171018600b817d00ca018425a4065803a013c15e84e502ae2dbc29f845301e101865518061006e007420e906680c3006400680610aa20a647404061803a013c15e8595226d013e00b806102fa3d9c0308f5b00c201ec02780651e3207147b680a71e9501ee03d8061009e3cba03dc07b013d03ae01a804a813f01847ad407b80c201ec0be8f6680f70184032807b05e2189404f8f2905963c5a04fc2f101fe13ac0538f5680f7018400e8f6c80cb018403240778e622a22032c1a5013d01860be807b00ca03ac1e0801700322fac03b80612142439485f903521be188c1ea406180ee019416c8019002e03ac08980612182426c2ab902e80c301dc032801700c2006416c80eb09a210840be81e102421472089c07700ca005c16c83c100c200642108beb01d6430c8538ecb09a20f4a03bc06507822fac00c801702fa01dc8e1917b006e0bc48a083a920c101de03283c117d603ac03b817d0032085c16c80170572044c0b3913502be41520b3c2f1036a2f341498166836b451482482f1029e0a5c3988b3d0e3a306a089c065002e0f0400c8beb01d646048a3906702fa0a4c21c4065836a019400b8112836b0064032801d002e05f482490610af2419a0b3d04920ca41848338295040a0bc45ea4113809e40b2032c0bf009e06d405f804f02261394340816702fa007400c821700ee053c1138157091214fc2a4848f08a611e499382b1042611cc032807511420b442bb406596562d240328a60844f085c03b84f9147e2caa0b3c95d02ce0d543614113817e013c08990b9003a0064089917f006e05f40e887f5228a15ac6999218822705f400e8019017e013c08990992176155c85a4113803202fc027801d02fa00dc0e887f5022644d41338d3882270a5c0898439228d013e03d855525be02a45c7843f01c2013c16b81a306560a0a10dd2df0aaa134c26f80e10b0217720f0c0331d8d07162728bea826300cc769411f8066012a03dc3b300f604c4075817d0782018400b82d9057a00342068421083e006415c8beb023e078439381c5044e086c78d8e2e844f14147968f4308da0e1210dcab502d24ce45bb862d161d07167ab8f3b04363d4a098c07b046604c4075817d002e0b6415e8003168a07148229131056e44620e2c003038a40fc8238573208507160018b450532089c84b91330ad64452098c23300f603ac0be801705b2047c2ad800d057a05f40758241038a0cbc837906d20e641ac1028130865f0a5419783f520c10cbe1208508838b05f40e2832f0aae15d2197c2410a8507160be832f0aae15ac1a481c521c50cbe14c817d04820cbc2c5851e846701ec11982bd82fe0f043808b28846701ec11982bd05b2006487942bd846601ec07583c1002e00645f590e921ea4244089903a846701ec11980eb02fa006415e82d9878201845f5841f02fe114c23c83a3007d0af685291650a6e45a2119c07b0d3603ac0be83c100c210342108beb0032005c119811f043508ce850916b229e044c827421b84662e6410d914b1daa45340f5805e8437086c829902b209a0fec828423386763c9c185421b8d36358427a90a280f701ec551409f80323d2a03dc2bd043601ec2aa8157220d01ee04f82bd00f6086c8838157000614fc883909321f21394229835d0a45086e1d9809f02fa058415e807b0466086c001869b069612ec061c625018508ce15e807b000644220b0c689198225940778555245a05ba061c299017e069434482050e6249b411987f109624a845948b6f0a4e1bec171825f05b2085c54c80c3166101ee04f82bd003243ac03d90f502fa43bc0b0883f079242442aa92df0d5a25521e4c2bd013e01ec00c90f502fa1504877432fa1c243943108226857b027c19782bd003a0f8c00b83c90a2a15b60068e468a2b05f428a90b9238214dc8dd4515853205f421c8557096910e685d855123850f2604f832f057a10e41e442bd87c605f4344855525be02a44aa8b2909a6137c2b682bd0ba50f8e00e84e502ae2dbc29f845308f24c9c1f14439803a05f400c8f2b1a5642621e4c019226d0cbe04f858d08720cbc28a858f02fa156c2728157001a14fc22983c910820d74728455ba38246cc2ad90b88a2b0cbc21c80190b1a027c28a855502ae451228ad145213213940ab835d0a7e210422983c88a13422c847855b20710cbe04f858d003210e4197858d003210e428485150ade))))) (q (q (q (ReplayFast.packedGroup 6 0x391a021c219008613044748238843308640be81f084330864113c00b1c3d08661138219001610ea113c2190092002c70f800b002a391c00580ed0982133401b82268087010c13bc00b1ce5079e0ab9056836b00dc85540438016010a0c0c31f0095010e73b800b043206d40c08e1f00922f3c00a8043002a055c7234043808610e20c0ce1f03ce060414385e902ae09dc080846a84ef062c21f418183ce012418682d3109620f47288369030210ac9878e808303102c203827708360602236cffb0c46400a0f3c04903ce010c00a8439a0ce188c82f40438982010c0198ae10445079e07680151ca200dc0218e46836b08640da8e1f0092079c21c4227844e39f20f3c2ad0d060ecc67083f904c2079c1b341b5836a3a02235c0331dcd0f668dd8621238106d60da8219133e00540ab8e1c836b08641ec836705a6212c0da8e7c87b3012400a83d9097e3934162905e87b303b41ec83b702ad0f6641e86e0858300cc3d54135826a10ac52d41858e821a140c2848a81af210442680d6820b0f640824049801601220a5c555171e4b7c22282c1083e03840b78371029501260248e5e88c34624311919087730ee4204840b088a0e2209fc13f0c31117e01b90a88237105408d44558946154c5f5845109b9062e002818a88a7113495f818b22fd113e2c28f2e8093002c02440438982010a226d1810c4645e20c5c84d031501260248e70888702a42f3443f802a419221dc1df087339f42198319086f0054723442583be012a111cee90c463b820fcd1c90c4646ea0efce830c4639ea0c2c1850af61aaa026c5e9044501260ef8219009239fc135838d1d0639ec3898623171e0b2c2158e8105ee05144258513077d01260248e7f1cf639cc54f8e768093077c026838d059201240fc8425129e12943378bb11ed23d943898f6c884b077c02684251cf609ac164841d1c2510961648c131dca10748dc404d809a077a0dbc1b9036d01362128e771c6a39fc73d804d1d05109e0c881eb1c2510966dc84211cfe387c73d8e1304d61076019844c83bf077c73843fb907a2102055c0ab102e0e1a0efce1f1ca208640ef8881102639fc626838d14d9077e7288219002a00dc18787af1102204c7238e7711ea077c260824f044e21141718a6d1cfa149c4328e8087db18840ab43eb9e6600d4758404d84d212640f68713118a11845bf87a705c6149c0264339867202f21f1c0331db90f560198c9a8793001c7414367915e0d9a04ec09d15710f0e35488c905550f0659091a4877b39ec3108e7c876f42d431090b28753002c73b43a38c1e0aaa1b3ce05236d0d562af861886973c5416942858baa1b541f685d0825704ac14281248693333c4aa43418682424a197c40d02c90ca600190e68607007487d424b8786092a16ec11f1d990b6617883e117ed088e34080010942088c227854d084e0b5e21288188447138411183028597155404a40ef8aaa2e3c96f8d91089603bc2d182c108d509c624a802680c3132403041df852e2f8208cc0330edd030e01b822680ef132403b40838106440a050c3d1051d020e138838d014243e45a29109018609c408c80cb1e7a10cc11290ff08fa0aac2588e5f1652002c0ef808321cd046681e910921ee032c79e8433011a441c23e82d309621f1c22785270aaa424c1788118857b3f5c1bf9104851f0aac91983bd25da11a2061d10904e20a3c0619107001e3cf421980150886439a147d10921ee2d1405090f904e2003c79e8433044a43fc70390e7040a0ae4883821b0556077c14742b99e9a0d9c10942b792aa283c59442b187420efc2068d0c84e343f43fd8e5f207a130405090f90016439c0018b4504cf25648824233a23e318c4b042278866095a111c3e905b9086e274844e82cf0bc40b340a19c0e028487b90e72206000c5a28fd722124404882871304da0cd40a2889d05260a5434c81ed207a441c247876921f907b624c8dfe82c30fe40b082e88243088c13040a19c0e028412483b3018e17a409092b703d9048609083b30492031c2f480a121ce424c88390fd000612fc8848d2110c6309c919816d24ca3b341e585628243028407681ed0241085e2f483f1076e11bc2e941ed8766092406381ed168a3f5c87e903d0982182488241ed88aa0d940bd86d70b69048688180a1220e03b4873910921fa12fc0908433040a07b2050c0a10d123382109c43309e50716884909307c20452050c3b30492031c050853b168906d6219930e814306d4050810121f906d60da9107055a1a0c0e283f904c200440f3c5990e0a1d0c2058d910895071615686830642079c13041b581da002c0e29107036a39920e2c0ed0d060ab413882e906421bf20dac0a1220643f425f847d0243032c79e40a18142048429d91088243440437184db220643fc88386690e620b7c5b4864d0866004479e40a18aaa044c049801512aa2ca4050843b01e60be40a584050b460382063d0e70242031a0c5c86b0a5505b601a830e8243000c073d1090c464402063c121018e039a0b0c2630d8a1a52073c6410975031e09080c701ce44440b0910b0aba40fc0048e6082c33f640b08f3f000e39820b0c2d307ba3b3c04b8527085e445a073c0e7018e3f5418588e705a649ec0b0810121e5058687890ed183e40ec27790f50e260582073c0e7018d059e29a811682c3) (q (ReplayFast.packedGroup 6 0x242668db91796156423184290b86160400380e0899b118428e831e896711e4241879b02160f8a060cedb1ebe416401980c0874b01fc00482d3074a3afc1ee80071e31030614980c0894f15a40d443d5801210e2067c3d100f102ce61180b3043d01fe738807f019e17b473940cf80fe033c73984551c26129c95f80131d020f5470f44a79cee39d407c92bf1d01033e03f8e731c26033c21280350192394216ec1151cf5033e709807f1ce6033c16e80330026387a16ec07f1ce6384c06781bd0a9d033e73b8e351cea0b740198e1f001e033c72342dd9cee39ec16e84b288ab1a1422a8098869b3b6c76e80f91dcd04a68cd91c501f2469a064c02b0aaa0d3405980c9094e04a2229cee900663db2116cc691dc907b6311822d03d908d600284530095089e8e4900102ce42e2067c2930982033c11382da80ff01fc2f5854d046a007473d8e7702fa0ef426642359c2639c473a8e351cfe39ec73c851f093a049c44d82351d02387c07483bc846b08d4291454d9d0638d47098e7f1cf612740c243d381c607ea03fce710a9a01fc73a801d1cee38d4709817d257e39f47408f4f052a0f4c70f454f802e391a2a6c07f1cea007473b8e831c6a384c24b81851cf5086e2a9821a8a873fd40be8ffc8a83004c78044f39fee042c7dc42f5a0ba042c8d042c19fee042c00b8fb880ff01fc15f8e1300fe39c471a854105ea359474084f30aaa4b7c0a9840d1c3e0b0473f44f39ca2249453684f28a8338d402580331c3e003c723829306fe39fa03fce7700fe38d495f853b81723a0203fce7700fe3fc48c08ed7092e14960c2917880ff14ec24b85410a4a01fa2a0ce130a76125c0138e7a8a77042c295807e85b33b748d5917505b242ba29bc7a524c114d675a8fc905b2400a295c00f1f71149652d844905e901fe71a8e77092e2adc03f87948a470e5c19e84688a3f0f4473c451d8216145682f8fb920ce3afc24b81848a2739dc2668e7a8a130f747b2437d86fa0c8c5f445058aaa054a11ac2d3107e0aac91982351cf113d672880371c3d13ce409889689d71a0456444e5857a012a26fc4710c2d040e0d284f9231e415c8c88103231513768d686232369134e269905889b7471c31191b889a705f483043ad9cfe134c09a88411dbe0eb47b144c389860d9c311817d237246b409a919689a72fb473c44d1a0c6005c8cd44cd9c2609c473f44c3a38e419c24a800f096912ee09482bc896b3ba47b6889b237912a691d85a50951113e227917281bb1d2406e448ba2ee122c8bf44a3a0ba04d4831448b8bd64afa11cc5eb1ec646b476f82391941121678c8037205901ce085906520c601cc59f44839e923c6223cced900663d7209ac49507a204d2237c67f0a4906ae5a981ab18590fb68c79185197a461a1efd18b230a46241f690568403466c7af9197230608e476d41fb9db6466c8cb919304e2460a0d4cedb07ba3d7a0d3c7410cfe00cc1ee83270fea204c0d481b9034e488414583df1822066c1c1837b03f5069e0dc8201034e2d4c0d5921f185a31c222dd1871eba4624038918a81bb0374387444f9ebe467476d83d5852a0f52221c263043d0fae30b81110c350d4e193922906a50f5601980c0879b19fc2e1854f0e8648ea1d4c3d507d50e9e145816087270dbc7b1436d8d0646a212fc25d14aa097a1b5d055065245ca1a6c1a318c214c4121812886530aac194830a8697090c1a0c48304b10ca661392330ea10b763118e8285b71fd44098dc0858f17b419a8583113a06e40b9c1a1033e098c0f4817282970b240a5404d803a01320a8c5eb02a10af60f0844e856f007415b4029884200a20f0c03703c1010e0c48042849700440244081858e02020ccc92701ad031e0638f3c8207130c08141858c46009a096c4211706092c20440c7954a0614001819921fa012487380c7025a1ff2133c42b0a4e0b4c31e87188473125444d42338e960db2113d27b0ea1031e0cc8227018e43f487b80e705a60c2c93d889d220a43e48849101188e1c4c81e836b259d089e0cc80c721fa441c07384bf04ce039c11940c780920ecc063828701ce0b72036c6810bce089c01f85d5083601b2113c4a1074e01b20ccc01d21f6012419480e703321a042f380a9068106660738198836f0a542648066833306640c290f7220e0a5415e419981ce061488382f70b1e1ec472f90930b3a002481e41858092439a061c34f01ad018e95f85530309012670382270087012402180c300c6012402186890886066400a8239205a00dc21c804a833308e41d48049008606dc25884c916de2ca485c91c9091e149c1ae81991102231c171864f04c6471434c86eb05a506de02480430472133401b81b68187030c1d4804300920b6c0e385551652005483084b104aa212c1a542db8186005483080c30092010c00a853b205a150483341b78d120e4c1458d3f0cda0c84131830908820d340db40c38092010c0618c99055a0e3417482db079a0a22061c0c30877002c74040c3875213240218049071a030c21d91bc8187163c26480c30c460b14186843f86ba42d2061c4c92176030c8e1443b88fa46da031c2ad0cda2f3c1e68c990d12110c2f3830908b6083c41686bd00c622621d4c04900861a242218043071a00748568037003a467c1b4cfa7009508e61c680438752010c10cc0150016) (ReplayFast.packedGroup 6 0x2f4185804b184e08b468384990a4e12ec068826300a103662f6929d02be05b40fc84db08721264986927b01b105b60be85ed253a069400d816782a61124293847b037210bc0b484672389057e00f815f000e3d841f1818082bf007c73b415982ca16fc38c4117801a045a0a0d2d504860dc41bd8a7f04b104f60d181a103720d2a092cc61037203441a041178bda4a0c0bf84210ac64bc40098e0a81cb09ec0eb40df8bd609ec0ec81a0814f0ca405340d19906090c63040bd8bda14c41958c1518320ec205bc0b71dc9007e2c7801e816f3ba402a8ee08053467c02a9196803f007c01480a38bda115200fc01f005217b408e82630d12000424790b721760154859401f805217b422a80a31ffe028c34480290bda000408e8263091e007c05b40a38052028c34480290bda0004247811d04c601547fd86890bda0004247811d04c6015400f80451dc10156389862300a902de0228ee4814717b408e82630d12000424780a3003e3ba2051c045200501560ac8304808b14dc0b64029803e00740148045215a42ac02a80b72161011600f8029003a01140038128810f001c7af4045803e00a4043918d1ffe3b940518035008a0f448d84087810e007c014868900aa034405e8689093a06642a340d19dbe02de00383d1057a03c2043c01f0d123b642418ff302da0f843d280870962095c21580b70a7902f60cc8ff8816f154c22c838b13bd011610f81db1846098c0f4812f02da028c18a87a507961e4402280b6814700d40b689cd0f4a12c40434029871a00a2043c12f16de2ca42478527017a085408b40678bd64ada02bc00f057900c600780868053007c2128e51006a384a00fc01f0592007c01480090062015a014c01f0052155459489df01be05040924029803e00a402bc555041500a60d2801f003a006c0b3855500ad007e014801e80a339fc7418e7b097a0c1200fc01d071a0144003800900aa007c0298067215a467c7af803706d1019e1c68067087229dc5c6850f03f1019e2b4848501460a6426483fd00ce0f9c3948f6881473dac1c890b880a7460c8c790ab20ae46347ae815f230d014600e838d034a0144051800f027a014c73a851f09ea03c2029c00f0bd6047413e8227035e0dd415380d101ca2b4c27184d70afe0e241c3805308e61f9a09ed18308c242ac39d8f5c814700747398e75034a01441c6868900aa028c21c84db09ba1ca40fc40d985ba3a0a051c51f051d007e4a5801f0cda193c154827d01b1007e4a58055071a007c05181f317f20c2200fc94b00aa0e3400f80a303e60c2413e819a81471a241548351182101563448ac880531a242f68029000101461c6801d129613ac02880550c9e05ec13e809d00350156184827d06f901461b882a9034e089c0bb84d50712282420340318012001c1bc89df0d1200744a589bd02ce07cc61180510c9e09f40bc824d032e028c02a813d0061014617c8237049a028c02841678d120aa40b340d983e60364126413d816204f20d7c5eb023a09ec0d742279b8e0d22105c95511c60ada0e0c823038212ba0dec01d1ee1015e007868912aa277c471838b0afa0adc1058056813b07cc04e824c815b3ecc0568fa0834f0aa4270817682f309340f9804e82cf0bf413040f9893a1a62060c1db045e308a04fc07f001a027c2f685eb0bca01fc00380c101520af407c81290186154c04c8beb096222fc12b838b1a19030e23084dd171a030c53b41299fea3b6c8c1919b232e3d7c24e889a81f3129c16940c1800e17b42f5833d01f2030421481290f2a0c9c420816702f23b640de8edc82f317b419e85eb02f206f47ae845b034e0fb20dec39f07a208e20bcd185215e22848d1416782ce137418f8b37098504a6100919281f3002425940c18ad207ea04fc09f001a01fa053c52b1e01027e060809f074a029c22a8b8d044600d46b2835303f1029e05383a500fe027c05980c102f206f40948035215e03e416d41bda57e0d32094c0c1074a01fc04f80b3014e05e41a982db061e1e9495f9001235214340944179971a0c7c1b38223006a03e41138795061e08cc43587a509b6058c2478cb51862400a0b1c3b1075e0fbc19b40a7874a01fc04f80b3014e115407140a7a32a3fd48c980e3257e467414a81792335027e060807f074a029c04f82bf08c6033429c879503a2213442087f510264a3c0de8d65231e47248d990b920023b9c6d682f107a248ac65d8163062e104428141bd843e13ac13181bc813f01fc231853903a21fd4409928f05b2027c95f918e813f118c18787a5013e4afc8d491b3019e400204fc21f257e098c8d4918f2172400404f8ee685b3118c3ca886b02ce0b64131821f09860c7a16cc30f0f4a11d429a82d90aee125c94092610de642ea053c0c100fe3b6c85680350a7241640539193001e359422740a7a15a3b6c7fa9183014e001c8cf92bf089d0e96060807f074a118c2b4448399023b62231c00705790e9603f800703520b4a16dd2bf217106f685c80592391059e7f98ed9230a42ac0b39190818301fc1d2800908c6032426680c1090606f416d884b24f61d4428ec3e31ec1120e004848307aa0d4c95f9064899b133428e82db109649ec3a8831f0a020f0228ec00907aa140457944cd961a1404071446380fe00241d28429071a0b2c00380e3087229dc0db81f88853))) (q (ReplayFast.packedGroup 6 0x14c0288687159200bc1e680ed00f20114033809b161a04a204dc3df02b2128c59b8b5e808b0cf423180050136011426c91ad019e462204dd1b7231642d44508ee280f3007c027805300a21a1c564802f2342468c8c291a523260f44084810280e33ff47fd8ff91fea01c40038f0080a70144076801f005e013c19e8e7700a6004c03c84f10b9a1754739809b081a02aa04dc159076e152c4cf4079877a026a029c051005e013c00f833d1cee03b403c8e7d079a019c02940799cea0ef405b40678d0e2b24076836502f6041c0078c8f04f609340f98ab9014a112c20587050539014e73b8045077a0cf4272800f016d013e02885ed257d01168cb90ad1db600d4314402f80a203b400f864102fa019c022802f067a013c0038057014e014c7f9900104123fe2029c07900a5029e8ce90ad1ebe002434b84d280f301e41e880b92365014e004805280af145c8d08ff7234e42bc8c28f6107f60cca027ce771c6a05dc739402f80a2019c0be8687034a1d0427780e9005e323c09e80a704ba0a8c092801a808b190402880ed0bda0c1c94e804f008a150c7e48eb5200200d40c54045809e01442f6929d060e019c0be80ed034a04bc06e826300ae01148ce919b232a03448564045a53a0114231818a80af3b6c7728edf1dce3b1c24c81330702015c24d412f82fa39d494e8e13025e062c740412f806a3942022d1c5008a42e2068c12f09320ce4653404589320112027c0510bda4a7418380ed0d0e007c0d2804f1cee03741318cdd0e8e058c2478ff7215e011476e404f803e014403385ed253a0c1c07682ff05f60344131827b049a39dc027800703d20ea40258ff7215e001418d88c70f1e46848d491a723463b7495e862b24f905062f581d5033e08fc1aa413f8bd607542dc8673027d04f617f82a92585049612683ff03a6066c62481aa814f09ec05340dd8d0e03940d181a101ba4b541218371056a096a06ec1f303ea0bfc06e410785fe0a9c9614103800e3d82053c10704a611ba04dce7f1c2639ec1388e7280a3026c08180a700a20d9c00f833d02e21c642628007024a0c440068f5f232e46646c482050b0e149c16f8b6908d2059422b84ff081a15844418405109e10ac6f283d6824b026c05381030012007c19e805106ce001c185889d05a649ec18687811922258482f906320ce418478c90650e260e9c9364103827a04940288367003e029c19e809b02b2007c0288367014e0c343c0833d013646248c691912316460c7ae805524da098c145801707f2040a09ec12500a20d9c00f80a7067a026c0ac809b003e029c19e805106ce131425882df16d20c343c0918b02f23d7421986830bb5049600f805106ce029c169833d0136003c0098125025305648c14125a4f6324472340a7860e029a08fc3dd1e0103660068fa4816f05640f340a78136014400f8367014e0cf405b8007098a012c23c8009001a14542608128816f007c04d805106ce029c05b833d01b24644774802723790366169801f067a047c06c918d030a3b9208fcee1232e0f740098f6481b3007c19e805501b2098c00f833d027a179412e81fb0516004c1fa8f5d030a3ab206ccee3030a462a05bc33d0a2625842629189231a46448c784c100aa1a0c82b826306c5029e05380b71ffe400c2a18ff51ff60b1c2a040b7814e014408f80b701b2467c8e1801308a60e1208fc0a700a2466c8dc91bf002608b41c240b78136029c0288367093202dc06cc3671dc2465c009811f1ec902de02a82630249029e2f6805106ce026c05380d90652050405b800920cd05060049062816f01441b380a701b20b4c04d8499000e050413180b700aa1422053c5ed00a20d9c04d8fff20063fec7fe82c7014d036604d87cb013605041318e7f01b23a0a0a0c3b30bda069463080d119060cc40dc814104b2003c145816d1b29036602a8e7a8137057c00f8051234a469c8d591a3022a20fc04d833d230a01541318521234e3fdc1998e77043e468204dc01f234e17b494184210ac60b1c9788f610afa026c73b40518c82036402890030a863fec311815702cf059c71a405181b20144183801f067a05f40ba9183233e3e9c0ac417581b2007c0288307067a06040048174830306040ac84db032f23bc21c418188c2079a0bac0d900a20c1c00f833d02ea05e40ac80b903f105e62308961231d05d606c8683159205d402883071ce503660288307003e0cf432091ab0a2e469c8c291a3063e11a41e880551cee110c8d0405182be014406c8fff20063ad47fd86410a86188c13881151fe6212c93d85ed0ea2059e0048fb881c70b4c26281a9097e059a06cc15f00a2001c0be801f02f20cf410080d9096a056431184db01c604d43418ac9235905e6028800702be05f42f6929d02da038c169416d82ce10b40d441679dce0f747b54051803e014419e816d02ce400c75a81851ff505de73a81758a3e01e20b3c16d02be01440be801f02ce003c10083ad0a2617ac94e80e282cf007c19e817d02ce17ac1e9851f1876128a0b3c17d253a14540b381f909b6038c17286b482cf05f40ab8167040105b6028815f1fe603660be9183231a118421785690a4e054c23c405182be19042f6929d00a2400c2a18ffb2002188c0ba405182fa17b494e815f01b2003c02880e383f2136c1118a77006604cc0714051801e) (q (ReplayFast.packedGroup 6 0x151468640c38cb20eac063848f032a3f9205ec3ef0cb23f9461f80c681770ee42108b8300120fbc1d5842b03fa4122048d1410c4244fa045c2410115009604887bf0cf60e0c01286dc816f0b9c132824e816b0a648ce40b383164512053caa918c1027e00f90fb0482467a03fc5530d0a007424680990a2213dc2e1845080e3300c7338009000e3d2c03f80712272450489f81431102426203fd13b227245042199049030e44fa03cc1bf0955009e045802700f201fc18687eb013e460c5778158813f0a1c7fa91951682466a03fc09f08ee055c053807e813f10845c18267081101e603c8edb05a60f74161407980f211dc2b48157013e029e19e8158813f132c23c40798d0633840ab830d0fd6014c11d8e78804f022c013809f00f246148d391a317a63fda03cd29d15e2090400f86e5007e123c03c80a702ca0e442068c930109029e85b8fc921661ae485d4079888e01e204fc683072e4a7403680a7164d009e045809f0166009c16989251dca3b845e98eb4804f02d48d38edd234628ec01340b584821b9485d90b71d8e42cc389841503d60d1a059d1850dca120c025409f84821a0c00f809f01fe3384090828b00da07948d0409f8d06338494e809f01524684053c30d0fd6014a04fc01f048242c44d884fb0241026e00380c68117007c044c0cb018d01ce2108fe080cf20fc425855516522554258848f0561015e0df80d70fd61c5a029c1bf0e4a0792028c4210111011e13a80548053098c0144045896204e2014c48f00a900862aa80f3090d007e00f8021003a00a47f8809f008a0b047f940298052008400e83b3003e027c0228047231a469c08584d0808f00a400f809f0042011400e833d02fa011c00b805102162bcc0ac40518782124c82d404784da007402988ab230a02d41bf86090d8a1a8414584b1159e463a022c01d022d00a600f83950043008400f8ff11fea027c1838ff30052019c2794029860e3fcc7ff8ffb071a400c311811505be212c9508e3500520114215822507763fe41cc852d184501165c7840b1f92149c17886f88053045471a883f0c460154131821f1ff2089439a839a8043007c010809f00520c1c0228047067a01448dc918d234e46fc310815880a3015c0288b0d02b2464a028c0510782299404d405784da22ac8c2918312c210bc1708305231e149c17188890cfe2dea023c38d0051011600f8021013e00a4183838d008e46348d3810b0089011e00f8021013e00a41c6864104da029c02b8517167e20549608c87008e467202bc01f013e0c1c1c6833d0c82022c03985eb0012001c17a8127026a46a402b8559082501ce183838d067a0ee495f80b3001201ca059c01f2352049c17591a103ea087c0ed83f30c860a0a045c01f013e02cc33f8ac90116147c57140b38a7639da053c01f0042027c0148307071a46148c18a6500ff415c0048e72808b418c0048e7e8053007c010809f060e011419e80530052136c0ac91a68053008400f809f060e0114029833d04da00a4028831f0302002473d81ed1d05014e8c8918d231207b48c2404580420624022805309b6466c1868781102a105c8d8834309d64a3c8e240538042011400f809f060e09b424e802900a2014c03f84eb000e07e453b80a5836e0f5203fc49d09ba049c0fc86810596001c06140538042011424e826d0052014402984eb03f20a546438813101a20fc44483a11cf618ac07c4053893a09b428f8bdb018a3a0a022c01f013e0c1c8c6846106fe0b8414a8a3f0596463a010c01f22fa45cc029917b00fe2d34010830722e21274022815922e90116197849e8043007c8bc917d2302050c389883f008a008418391708043008419980b680ff014c00f917d00fe02941c691750932029c8b88b4d02b1029e8ba85ed169a033a052c01f1dae01fc8be9181014a45d406884990a4a45c2052c01f2302029476b4053803e45cc8be8045014e45d424c8053060e45c405c80bb026a122a029c01f22e6029c8ba804522fa03740299171026a02cc8bb40539dae45d48b985ed017a08d402980352151037600f917d22e6029c8ba8499008a03448b8844d02b103468ba85ed089a033e004836a814f011400f917d014e0c1c8b8849d071a02ee8bc917d2302113402a8417016f098c10f9176814f007c0538685014645c41bb8ac922ed029e00f8ed722fa4604052c0a522e2127429240a5803e3b5c2f680c921521134075405184da0142038c01d000e03ba029c0090a022f2c2ac844501c1014624e830506fe02d423487a107a204ec05d404f800e39ea022c01f1ce100be0048434803f007c0178045009e014c19e805116c64004480816680cf002471a405180a2019c029801f067a03b40278045005e01c41ec83b711563d3c4cf869701372bcc00483bc80e31c642938b5b00e101e685583911eb901c60258159036a3d72033c053003e0cf40278045005e019c5b1900112c23fd2033c053003e0cf4028804f008a00bc343806700e22c341ec80b9115501c638c8527000e038c204840b1b22108c07b4067877a05648c781012305014e02885ed256d013e017804500a203b400f83c1235242bc1559233009e0cf48c2839102ca3d84206800f0026101c82d87c32325013e169801f00a203b4857830707c23b72022c02f00a21a1c5648053001a01c400f804f067a) (ReplayFast.packedGroup 6 0x2b6056914281870e348a391371fca44fc8a185ed01864a0a05ec1991fe901fe723801d017a4162031c06300fd02f60e59061039240f405e905701c603ec0038484817b02f40038485013d072e00e90590392092c824808b20ce049c5b483011e320d6c15c83f508fa0614832828b09621cbc34086c28393007c005904882bf004470f415d82ba015207dc0d924662e3c96f8555085610341df80fb02bd06f61358c2e836f0a540cc41b581ea1fac00141af85461b5c1744081852a02020d5c31306a23c0c24641118b8e17540de40e988e219ea064c0c90bd6073c1aa811101d24a620d4c5d50db903262f580c918ba04443b1418781ae30f2064c1cb030d02a605480c8818317ac060413f870604fa0d3c5e9050904ee0528aba80b73d54125404380b6010a057c0af0275043e2588abd021d052e178814a800b03d428e800483472a2c06a419f8f3e03520cec669037e17fc2fe850b0d9d066e1498198824b3e8c0e840f784d203da01dc2f106b2049401d419984d204ea0cbc295027506561a780f4806b426401a8ed2826304c404f4193803e43da0c8c1c90339062e260813282e313240b8418798ba185a0b1c01d22e503de07b824e8133301c06b87f90321014e00e9139001e450c7a5809900a6451c89a816301ea205402c9099059204c43b740538b1e426400e913901ea003c41e80568043008496f40038006014a0acc00302b106160018f06825b000c0964101800604020c1c0030745060600184ec82f7000c1e1417980060a3a0abc00302ad05de00181e482eb000c0ff4173800610f20b8c003080505b6001832482d3000c18c416580060e720b1c00305ed057e001816482b7000c13f414f800625620a5c00307b5051e0018fb0828b000c1c8414380061b3209ec003106d04ee00181448273000c118413580061c62099c003098904be001832c8253000c185412780060b7a092c00305c1046e001863a822f000c37b411580061bd2087c0030ca5042e001864c8213000c16641078136000c18687eb181209d47f24105803a44e2053c48f0f6e0f2c131868f014d040e001814681ff000c19440f98006139a07bc003078d03d6001830c81e700cc04f40ad893a02b2014c689023a00a400040f1800615a2077c003063903b6001816881b7000c06d40eb80062d5a071c0031bb1009e001802681a309f434180e30b32034413040e98baa1b743b140e78bda05ca071c183055a1a0c1fc802304c1038600184b7263903767c38f791e463e7c472841881b3000c15540478932011a06bc7e101ab000c18240cf80060b4a061c48f015b09b402a40858006105a02bc0570d1209447b28085019e3da470f800b1e96007c75684a50235021670f805716e6002c7a5801f0d12179c0428f5c80f333f439c86dc80af000c02b8f4b003e031c7b18f0100f23da202bc057071a01242c485ed023a09f405680c30b320ab4174874d0eb502b600580030092015c2f6811d0d12000424782631ed20e340568055060a3e744448ca71c5d015e02b8f4b1ed2035400580d711ca000c234849d1c35035e02b8f4b0016388206ac0571e9600740058e2280af1a2400e8f5f003e031c7ae80571ec503460c983510eb62262067c38d1ed9032616480c8818b000c1c7404b800622c402540998d0a154c10d809917d600ac21884a1021e12a2061c183055a326444c866d0326008c2cc40b38006056a050c0030141029600f8241018d027e001804a812b027c89c409188d63daa037c1890495019600a905e806f132407a40038122007c001836700de03140598091003a030c0ef8a77006e2e342c782cb089a02940fc403794ee136c00f80e7006e088c299846c806f00dc00e80c309b60e5c57880090872143c44081f910261a04256846d089a00fc04a8bd301e220e425785271b360192037c00703bd01960a7848f026e152c037828b076a0192065c68900ad031618f84db016602440ef80c50012065a062c0d902fa030e7d3809e816702cc04881df08c2007c1b3817d01ce0c7c061846d001210e406286231f4e130432a91b8818b05f48cf84c10caa471a061c01f01ce06e40df84dd0bd2355c1f888670a3608f2059c367012202cc3118e7b08c2188c00f80511ff644048dc8ee104ea02f45c68035032a110424781bf1aae46b205ec009000e052a059c091003e442474191912006136c13a8051044646f420e800714ed0246048800b03be030c12380bd02fa030c73a80910166012406285ed060e4afc70f8e7f1c263a0401981331c69031623b80bd02fa030c73a8091067a03146488436818b02cc05e8477067a05f40618e7510c221ac9248e731c3e20f41d080d51ca1030e0058090817b024400583bc81670044048c0911cce05f489c80b3226e02f489d913f0c46451c06190991b721034004904909821fca061c0bd227605f489c8007016644dc45880092092241c547405980b209b47f2406f80de12e412b406f829e0c9c1f282570f26131c115806e816702cc89d80bda27e188c05dc38d228d02ce00691390166451c311913e8167001c7a580bb02621dbc00288cf109a02f420f841b018633842f4867f0165030e8a1913d01861cbc3a081dd2289030e620842b08024c3c91d867f228902f67a580bb02621dbc3f48ed3227e450c6dc9099017a030c1e581050b62)))) (q (q (ReplayFast.packedGroup 6 0x164125805f0d020554037876302a2019428c848880df1a0435886d503ed0196005876300ca0fda02cc0c3053e01641254065839e17ac26f876280bf092c0e785eb019206442e482cf06aa017c0d4867a80bf0d54074861a80b300b400e85eb0016073c1aa807901921d8c0a4847100bd00f601e802d00ca016405b866d1a7e008e125827b0045019600e80c3016501661c6801d007a02cc00e919f232e00f40168689002a0a7c02c85eb0016466c03c80290ec6044402fc0b107ed0166125803d803a466404a91391cea00f414583f5010d00f601e801d227202548ce804302c6466409792a1232e1cc433682e3022e1c4c8cd403d807a058c00e9139012a1b8c8cc919723360cd438980d9113a48a473a8161051649b4043403d803a44e400f90fb012a46648cb803b0ed20cec247919b113a06f2016c059003a00b401e8ad9232e46648ca919b00be44e400f834521f63fd43f08b4080bf00748cd919701864674363834501c2221c0dc85fb0796017c1254059803a00b48b99195007603543f08059002a44e202fc1490a0e196202cc01d003e43ec6f78ff4807b00f4016801d22e64654344805900be44e400f81b5018d017e016801d232a00f48b9801d018646748c19199232e0e348cf919b1fea0d1438986c7093a1e2202cc02d000e01da01ec03b001e00f2021c01f003a467406090fa807b00b400e9199005a007407a8781232a3d7c02c9139003e23849a7402d80de020c00f802d008600f489f80c301dd010e34d914101a2005401d917a807b01fc03780830bda00b434080010942049c5b480430cd2017c21982c5021612c4397803c80bf01bc041807f0bda00b400f805f22863d2c0319135005202ea02fc0c3002a00ec0088f5a805b01fc0378083003e010c016805f1ed600448a2405f808601bc041807f005a007c02f913f00223d9202fc04300de020c03f802d003e017c8a080111ecd017e06a88870cd2019402f85fb0d8e00447b4405f8cd217b41e58659081a017c0f481491a3a06e498e8e7e80cb007c331402d803e019489f9141005a4512032c0d5111201948e291bb0146472474081cd01cd0196067884b010246dc34f8064810303544448887005a46fc36380a323861c4c95e80a70d2500b60938b6901aa221c21981e3058a19a408583cb0d3a19642fe840d037200b402f407f80de020c00f808104ee44da037c04300de01fa04cc0071c2630fc71a407f80fe450c0df91bf237219a40b28f6900c645f434481b480ff028404c807f1e9644fc33480cb071a451c38980d503c6228c44485f91536046a065c1a31fc901fe0df807f014a3db409d807b08662c6a03fc58300fd02868a081bf03463ff204cc00f000e00ec06a87e11cce06fc0bb818f05160bb4738404386de02048c391af1ec6010c61091ad019e078c16283cb096200842b181252161010e7b18433236246b4021913d014a08147fc91b5043a09d48d9805501320b12040c085235e020489e80a11ec639e4004803b20ba45dc3b990b100ce033a050c08506dd020604291af010200447b1800b0a3e078a040c0a10102032c077c05922f1032e00f913e81030e5c04180cb049646b489f808122f1032e8d6808322aa032c89f40a1814246b203dc01f00f5038e01d905481bb319c89a40d386e60dec1848d7881431a2405040d1a282030c8e040c5801e015a061c2ad1932034412540c1803a06dc7fa40bd837e04340cf40b380b245ca040c063019a06fc0bb80db01ea035414884f90fd6221c1e8815b01662d9c0c6860109fa088404040b780b2058a057c28904bd023600f913480fb00ec89a40718076003c046801f010601c401d807d001239f203ec0cd007602fc23b80ab040a10cc06780f5024e03ac06d8183109620545b4829505220a340dd876104aa0eec0c283cf0b22133c43b8853183a23f405b807c81570abc01d408d80b2254c01d407180c601a40388e1e80ff068c780407180d201c473980f1028a00cc72882c91c2501c602c807080d3002401d4063801e00ea02cc015007700ec125806909d6016401d824904960234008800b00c639ca02cc059007601a4340800b0a3e05e2034c07f00760164125808d01560a5c26480690302098c2e581a1036606c407a817b02121ecc39782e301a605341af40ab887600ea034c03b00b2002c008807f003a3a0412585eb0bda132414b809f01b248cc3d682ef01a601a47b4817101b9023604680ab007600cc005815e815700ec0058e12813312c42478766811b031402c4077803a39d2031c0a9084200ac32c80ab08e611941688d7680b300740f8803b80fe00ec149805900c6007405e4063803e0c0a02cc03b00fe0a4c00f80590aaa03bc03b405981160a4c00f8059238e03e4884405981160a4c031805880ef031c0a9808280b3007c02c910880c7052c0574059803e052c849403b818600ec04c90e6807701648a0803b00c6451a01dc0592282030c082803b226e3b4c89f8415028644f4275813f0182399a01dc249228617b4054913f1aca00ec84c4059849201dc8a180a3015244fc19a914721322e6402c4077820a01fc89b80bb0dc6038c8a2808d00ee10ac3ce8b8f2131038e34084eb014244f2061ce67000e041406180e3226e014403840e3818e0e347f280f70f3a03ec84c40c3871a030c7f2913f228e) (q (ReplayFast.packedGroup 6 0x46ac0938b691cee001c00680091ec2008c82d8ff7006a45d43418027234a0fd4091847d08660a2c08740358312092c0cd802c802f00040c4824b005a005c8d48e770002001c00680091ec2008c01b905a802f00bc00b9001092e3a0400680090046062c83240178252309c01a849701724c3401180170ad900d60c4824b005a03d471a800700123c041e28fb880673b840198f648063047c75a402f805e1204011402f9ce600240ab9056805b00040169137227600bc8a180cf24f6025c2938d071fc900be603802e805b00b44a99048805b000489d8fe5092e300c0c580239cea008c01691950062021c0d29173003e43ec0df80950b0605dc8cc800920b2009c05a4031803e02f487d4023804600b600591388047001c00f80c70016008c2f8809523063fd400091930252309c6c480cd092e040c69a813d026614a42979197081e13fc6464023800e2dcc7af80f31db5008601180208057053c8a140298002070a011c491000204040e14021800e3a0200ecff70003000400e858f007d000600e858f000200f4018802d030e051485b401d800200b4067801d22fa061c7f8401d807a0f7401d4001806a00b40f5803b000200840148023013d00060188001003a009c010803d006200b401480a5031205147288009005500fe018803d028a3f22010c035005a07ac01d80210012163c7384021807a0084018858f01c600dc165917e807701a4709803b007a0654728403b805a00ec0188e3504d206dc0cc819f1d020a2c1b0868109d21da4026813703ed00f6014805701563d6a010c02d003a00848c1803523362f4c7fa4021804200f40b18689003a02540188035005a466c7fa827500aa01dc0da848f1aae465201ec021003a025401a802d0312092401d803d0ed2123c0ae919a807b010c0184035803a465c0148f65237200c407a803522f2163c52590b2806b00a401880a5005a09241358139032e01d416591ba806300c40168021227e44dc1c6914722861ae47f240318062008467080530d1201f2018c021006200b40c48001226e450c7338051020d00c6018802101aa44f4010802d08fe450a018c021006200747f44031804202147f6402d8052031c010801f1fca0e3400f8021227e451c01690990b1e02a489a80ad226d00b600f80290042012a014c029005a007c02780351d9a0e3401881c4806b00a4018802d008a00a400e802d003e2b9c8cd81871fe900c62828000805f00bc8a1402d800e00847334029800e003c01d8e71001e00041c681530aaa1524224802900421a24069825f005609f404e82110cca313c625866c80571a240698021024200d415d40298052001c0318e708053000434081530a7e01b4578803f03821cbc2478c93081a149c00e80270042450c05d8805004220ec950890d0229008e22f8f5a8043002c00a8021007639c2010c58f0496008c00a8021054a0a7c32785710186082c3388029049a0c8c02d402980460084000820d0e7a016a011c021054a000400a829f01861a2413e824d002205041068057071a179c2f6808f022215246278c410cbe100454981e1013d00860008689002234fc190804904f600841078f1e80430044024875b0fca0932000c02d000200843368d3f004600a40458031005601048e483c9007a0364456802100f613643c0805702760b1493686a303090106010808b003e1a24000805880570084045801f0d1200041908d3f005a0104015803d0042022c01891c501b20184456906304260312015c03d0042022c018801f00560364456805f2376018410980c520bd017e00080210d1201661908d3f005a01060d78288806346dc8e191bf005700040108d3f04c619b4171868900aa4c1c07e4029a2820e348a38001004219b434481ab1cce00248248b3b007a033c4258021000210cc23e84b105de11748a24021804200f403880dc804300f4038802122e2064c8bc824123023fc435c917c804300b401e8071032645e41208030800300b401e80710002020c0108029005609048bc9171006346048be8e711fe21c4c06a8d5704ea2224970402b804200f402c8064805300f4000808300e200848bc917d17a63fc2010c031004200a401e8059051600ac0754031807a00040418031000e39ec73f8bd31c6900c6014828b00ae00f407580cf01ea0814033843e8057111c27c4029804200f402c91371cce001c02b80cf01ea019c1ae9098804300f40008083005200ac01880d9054201e4145809300420112015c03d0002020c02c8689006a00a402080930056011606a80f10fc20af40038e7f013239ea020c03d0002020c02c8689006a00a4120828b05760b5406980d9004300b42f4803d008a008201ac37106e60a9c15480ae805f035c61e8fe4805700ac01681a70bd20a8c13c811300421554140816f0d6604ac1f481ac805301648a1803d0002020c7f281870126301a000c059000200b42f5805f003e01bc8a1913f0052451c0e38035013d000601685eb00be007c02c806f023a09f412982630d12000424780df22861dd4020856505ae00bc1ab807f228e0154737407f85661c2a037c05f005a02040ed806f0bd6039403c807e8103016400f8e6680df00b402f801f00b201bc122807f805a17ac00e861b0c2e0fac058847118460fda032c0712269017e02c803d00e2023202cc02d003a) (ReplayFast.packedGroup 4 0x1fac00d8eb500ba3fea00dc189049600b400181bf033e09d407a87eb1dca01748dc40058002000c014800480070004010800320b6002473b40038002005c0108189049600b4013801d01ea1e043f580bf006a45d400d91a1182e0db4001401b80e62dcc00d40278002070c010c017050e00dc0118189049600b412080cd0076008401c8173007a460401f906702ea13048e4816b004e470a01fc189049600b412080cd006e008c01d8021007200f40048e82807b05cc0c4824b005a049c06c80db01da027c0cf8145254248cc19f820300d609cc1378169261e0a6c40e881b104220a41798146807300dc0118189049600b40df83610012055c82e40218312092c0168021037e0e4a010c03b02da068c0cf87e1110e09cc137818d07260624125802d006e036c11080ed067e00e40668cef183a1dfc46f8803101207bc103819d0d3605d4010862e807700dc011815702cd00de0968017802e00dc01e849702b1005e0b3803f00760624125802d006e005c0208e35000e00347fd8f010046009c26082c51ff901060c4824b005a02fc00084f31fe100fe7f9803b807600f601780368077005c01b84970316008c0c4824b005a033409e8035020604d409984570ac213fc2c3800d195a39c44428683036a322a01bc01700020624125802d0482))) (q (ReplayFast.packedGroup 3 0x8c0088004801b000c044400780062a340038019003e08a2003c019003e04b40984005801e03fc8244003802e001c00680230312092c0168241000a000c07880cf0066114c01880470459001e003801b000638d47388269009e03d43f58426801b006c009800d000e007471a400d8026006c00180cf0062003400ec189049600b41b081731ce1006e00d801d002700340bf817d00260094067802107ba387a00ec189049600b4011801b0bd20014001929d025203c40ab8c27003a0404007809080430004001801b042e384a00ed06520c637247dc401b8036000c76f80cf07ba0e4a00dc189049600b40df800301ea) (q (ReplayFast.packedGroup 2 0x1c00f8c02800f000c5464001800239dc000800321fa007c6754005800200140078edd019e001c0118001000a000c87e801f227604640088f60801f0004002800321fa0c1c8c2400780021704002c02f000600142f68088800b00140068007003e3d2c1838130800f001c01180ff04310016006801f000e) (ReplayFast.packedGroup 1 0xd003e000c00380230002001400484950316391c00a8e66801339fc001c0030136007c00380230002001400580092092130401540078032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38949 : (runProg 6 (evenMask 217) (s38949,get4 s38949 0) p38949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h101 h115 h117 h118 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38949 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3528,(R (R (R Z7236 u21 21) u74 74) u85 85),(R u1 Z13 1)⟩,⟨Z1148,Z4559,Z7821,Z1148⟩,⟨(R u101 Z1899 101),Z5630,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6682 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z343 67),Z3756,Z7369,(R u67 Z343 67)⟩,⟨(R Z1355 u122 122),Z4906,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5852,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2933 113),(R (R (R Z6827 u4 4) u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z621,Z3981,(R (R (R Z7507 u21 21) u85 85) u118 118),Z621⟩,⟨Z1511,Z5164,Z1511,Z1511⟩,⟨(R u48 Z2248 48),Z6144,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4301,(R (R Z7642 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5380,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3591,(R Z7276 u74 74),(R u67 Z174 67)⟩,⟨(R u32 Z1203 32),Z4649,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z1957 101),Z5686,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u49 Z2682 49),(R Z6738 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z3808,Z7419,Z386⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨Z2164,(R (R Z5964 u4 4) u74 74),Z2164,Z2164⟩,⟨Z3009,(R (R Z6864 u4 4) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z660,Z4091,Z7532,Z660⟩,⟨(R u96 Z1546 96),Z5211,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z6208 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3182,Z7061,Z3182,Z3182⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4355,(R (R Z7667 u21 21) u85 85),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5433,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6479 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,Z7162,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z263,Z3641,(R Z7315 u118 118),Z263⟩,⟨(R u96 Z1244 96),Z4711,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z2015 101),Z5741,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2787,(R (R Z6762 u4 4) u74 74),Z2787,Z2787⟩⟩,⟨⟨Z518,Z3842,Z7442,Z518⟩,⟨(R u32 Z1420 32),Z5067,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,(R Z6016 u4 4),Z2204,Z2204⟩,⟨(R Z3050 u115 115),Z6921,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z706,Z4175,(R (R Z7574 u21 21) u85 85),Z706⟩,⟨(R u32 Z1578 32),Z5253,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,(R Z6284 u122 122),Z2327,Z2327⟩,⟨Z3248,Z7086,Z3248,Z3248⟩⟩,⟨⟨Z996,Z4411,(R (R Z7683 u21 21) u85 85),Z996⟩,⟨Z1796,Z5480,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6528,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3443,(R (R Z7183 u74 74) u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z308,Z3697,(R (R Z7339 u21 21) u85 85),Z308⟩,⟨(R (R Z1306 u73 73) u81 81),Z4773,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5786,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6795 u4 4),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z557,Z3866,(R Z7482 u118 118),Z557⟩,⟨(R u96 Z1458 96),Z5116,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z6084 u118 118),Z2227,Z2227⟩,⟨(R Z3104 u122 122),(R (R (R Z6977 u21 21) u85 85) u118 118),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z747,Z4225,Z7617,Z747⟩,⟨(R u32 Z1627 32),Z5298,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z6360,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7111 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1038,Z4503,(R Z7761 u118 118),Z1038⟩,⟨Z1848,Z5557,Z1848,Z1848⟩,⟨(R u49 Z2500 49),Z6596,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3488,(R (R Z7212 u74 74) u122 122),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3540,(R (R Z7243 u74 74) u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1173,Z4605,(R Z7826 u118 118),Z1173⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5641,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2668,Z6698,Z2668,Z2668⟩⟩,⟨⟨(R Z350 u69 69),Z3761,Z7382,(R Z350 u69 69)⟩,⟨(R (R Z1359 u74 74) u122 122),Z4919,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5860,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),(R Z6835 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z628,Z3995,(R (R Z7511 u21 21) u85 85),Z628⟩,⟨(R Z1516 u85 85),Z5181,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2255 48),(R Z6151 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),(R Z7046 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z883,Z4319,(R (R (R Z7647 u21 21) u85 85) u118 118),Z883⟩,⟨(R u96 Z1655 96),Z5404,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R Z7140 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z184,Z3614,(R (R Z7290 u74 74) u122 122),Z184⟩,⟨(R u32 Z1215 32),Z4671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1976 u118 118),Z5706,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2736,(R (R Z6743 u4 4) u118 118),Z2736,Z2736⟩⟩,⟨⟨Z403,Z3816,(R (R Z7423 u21 21) u85 85),Z403⟩,⟨Z1399,Z5053,Z1399,Z1399⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R (R Z5981 u4 4) u21 21) u85 85),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6870 u4 4),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4119,(R Z7549 u122 122),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5221,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2301,(R Z6226 u74 74),Z2301,Z2301⟩,⟨(R (R Z3206 u118 118) u122 122),Z7066,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4363,(R (R Z7671 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1759 u97 97),Z5437,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2435 112),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,(R Z7166 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z287,Z3647,(R (R Z7320 u21 21) u85 85),Z287⟩,⟨Z1254,Z4719,Z1254,Z1254⟩,⟨(R u101 Z2019 101),Z5746,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2797,(R Z6769 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3852,Z7449,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5071,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,(R Z6035 u74 74),Z2209,Z2209⟩,⟨Z3055,Z6939,Z3055,Z3055⟩⟩,⟨⟨Z721,Z4187,Z7578,Z721⟩,⟨(R u32 Z1582 32),Z5260,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2332 101),Z6300,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3252,Z7094,Z3252,Z3252⟩⟩,⟨⟨Z1016,Z4427,(R (R Z7687 u21 21) u85 85),Z1016⟩,⟨(R (R Z1812 u97 97) u115 115),Z5499,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6560 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z315,Z3704,Z7344,Z315⟩,⟨Z1315,Z4779,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z5815,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,(R Z6807 u4 4),Z2841,Z2841⟩⟩,⟨⟨Z568,Z3874,Z7490,Z568⟩,⟨Z1476,Z5132,Z1476,Z1476⟩,⟨Z2231,(R Z6102 u74 74),Z2231,Z2231⟩,⟨Z3109,(R (R Z6981 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z772,Z4239,Z7628,Z772⟩,⟨(R u32 Z1636 32),Z5306,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z6396,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7115 u21 21) u85 85) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1095,Z4515,(R Z7777 u118 118),Z1095⟩,⟨Z1856,Z5579,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6644 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R Z7218 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3559,(R Z7259 u74 74),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1194,Z4615,(R Z7831 u122 122),Z1194⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨Z2673,(R Z6713 u4 4),Z2673,Z2673⟩⟩,⟨⟨(R Z374 u4 4),Z3765,Z7398,(R Z374 u4 4)⟩,⟨Z1371,Z4931,Z1371,Z1371⟩,⟨Z2138,Z5866,Z2138,Z2138⟩,⟨Z2965,(R Z6841 u4 4),Z2965,Z2965⟩⟩,⟨⟨Z638,Z4023,Z7516,Z638⟩,⟨(R u32 Z1520 32),Z5185,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6166,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R (R Z7050 u74 74) u122 122),Z3158,Z3158⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4335,(R (R Z7651 u21 21) u85 85),(R (R Z908 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5414,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2407 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3618,Z7297,(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),Z4683,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,Z5720,Z1995,Z1995⟩,⟨Z2748,(R (R Z6750 u4 4) u74 74),Z2748,Z2748⟩⟩,⟨⟨Z472,Z3823,(R (R Z7428 u21 21) u85 85),Z472⟩,⟨Z1406,Z5059,Z1406,Z1406⟩,⟨Z2189,(R Z5986 u4 4),Z2189,Z2189⟩,⟨Z3032,Z6894,Z3032,Z3032⟩⟩,⟨⟨Z677,Z4135,Z7562,Z677⟩,⟨(R u96 Z1560 96),Z5234,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R (R Z6248 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3222,Z7073,Z3222,Z3222⟩⟩,⟨⟨(R u67 Z968 67),Z4381,(R (R (R Z7675 u21 21) u85 85) u122 122),(R u67 Z968 67)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5441,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3428,(R Z7171 u122 122),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3656,(R Z7329 u122 122),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4729,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5760,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2810 u51 51),(R (R (R Z6781 u4 4) u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z537 u3 3),Z3857,(R Z7456 u118 118),(R Z537 u3 3)⟩,⟨(R u96 Z1444 96),Z5089,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,(R (R Z6054 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3077,(R Z6956 u122 122),Z3077,Z3077⟩⟩,⟨⟨Z736,Z4199,Z7588,Z736⟩,⟨(R u96 Z1602 96),Z5264,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2336 101),Z6314,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3259,(R Z7102 u118 118),Z3259,Z3259⟩⟩,⟨⟨Z1025,Z4457,Z7717,Z1025⟩,⟨Z1821,Z5506,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z6576,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,(R (R Z7197 u74 74) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3716,(R Z7350 u122 122),(R Z323 u3 3)⟩,⟨Z1322,Z4843,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z5833,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,(R (R (R Z6818 u4 4) u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R Z590 u4 4),Z3879,(R Z7498 u122 122),(R Z590 u4 4)⟩,⟨Z1485,Z5142,Z1485,Z1485⟩,⟨Z2237,(R (R Z6121 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3121,(R Z7004 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z777,Z4247,(R (R Z7633 u21 21) u85 85),Z777⟩,⟨(R u96 Z1643 96),Z5314,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6414,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,(R Z7123 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z1121,Z4531,(R Z7784 u122 122),Z1121⟩,⟨Z1860,Z5591,Z1860,Z1860⟩,⟨Z2628,(R Z6656 u118 118),Z2628,Z2628⟩,⟨Z3501,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3566,(R Z7263 u74 74),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1198 u85 85),Z4639,Z7851,(R Z1198 u85 85)⟩,⟨(R Z1948 u37 37),Z5661,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2677 u115 115),(R Z6729 u4 4),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R Z379 u4 4),Z3773,(R (R Z7411 u21 21) u85 85),(R Z379 u4 4)⟩,⟨Z1380,Z4978,Z1380,Z1380⟩,⟨Z2146,Z5872,Z2146,Z2146⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6849 u4 4),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4047,Z7520,(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z5197,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3175,(R (R Z7056 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z927,Z4345,(R (R Z7656 u21 21) u85 85),Z927⟩,⟨Z1723,Z5427,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7156,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z247,Z3633,Z7306,Z247⟩,⟨(R u96 Z1236 96),Z4695,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u101 Z2004 101),Z5728,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2755 u50 50),(R (R Z6754 u4 4) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3829,(R (R Z7432 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨Z1410,Z5063,Z1410,Z1410⟩,⟨Z2198,(R Z6002 u4 4),Z2198,Z2198⟩,⟨Z3044,(R Z6910 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z692,Z4159,(R (R Z7569 u21 21) u85 85),Z692⟩,⟨(R u32 Z1574 32),Z5242,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2317 u37 37),Z6268,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3233,Z7081,Z3233,Z3233⟩⟩,⟨⟨Z989,Z4391,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),Z989⟩,⟨(R Z1787 u3 3),Z5459,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2461 48),Z6496,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3675,(R (R Z7334 u21 21) u85 85),(R Z299 u66 66)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4751,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5775,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,(R Z6786 u4 4),Z2823,Z2823⟩⟩,⟨⟨(R u67 Z546 67),Z3861,Z7460,(R u67 Z546 67)⟩,⟨(R u96 Z1451 96),Z5100,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨(R Z3099 u122 122),(R (R Z6972 u21 21) u85 85),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z740,Z4213,(R Z7613 u118 118),Z740⟩,⟨(R u96 Z1606 96),Z5272,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u101 Z2341 101),Z6348,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩,⟨⟨Z1030,Z4485,(R Z7738 u122 122),Z1030⟩,⟨(R Z1844 u4 4),Z5537,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2483 112),(R Z6582 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3463,(R Z7204 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3733,Z7364,(R u67 Z333 67)⟩,⟨Z1333,Z4877,Z1333,Z1333⟩,⟨Z2084,Z5841,Z2084,Z2084⟩,⟨(R Z2887 u118 118),(R (R (R Z6823 u4 4) u21 21) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z614 u74 74),Z3883,(R (R Z7502 u21 21) u85 85),(R Z614 u74 74)⟩,⟨Z1498,Z5146,Z1498,Z1498⟩,⟨Z2241,Z6125,Z2241,Z2241⟩,⟨(R Z3130 u57 57),Z7008,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4255,(R (R (R Z7638 u21 21) u85 85) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5362,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6444,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4543,(R Z7790 u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1867,Z5623,Z1867,Z1867⟩,⟨Z2648,Z6670,Z2648,Z2648⟩,⟨Z3510,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R (R (R Z7237 u21 21) u74 74) u85 85),(R u1 Z14 1)⟩,⟨Z1154,Z4575,Z7822,Z1154⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5635,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2665,(R Z6686 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u67 Z344 67),Z3758,Z7377,(R u67 Z344 67)⟩,⟨(R (R Z1356 u74 74) u122 122),Z4910,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2110,Z5857,Z2110,Z2110⟩,⟨(R u113 Z2934 113),(R (R (R Z6828 u4 4) u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z622,Z3983,(R (R Z7508 u21 21) u85 85),Z622⟩,⟨(R Z1513 u85 85),Z5167,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2249 48),Z6148,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3143,(R Z7042 u74 74),Z3143,Z3143⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4303,(R (R Z7643 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5381,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,Z7136,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3595,(R Z7282 u74 74),(R u67 Z175 67)⟩,⟨(R u32 Z1206 32),Z4657,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z1959 101),Z5692,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u49 Z2686 49),(R Z6739 u4 4),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z391,Z3810,(R Z7420 u122 122),Z391⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨Z2167,(R Z5966 u4 4),Z2167,Z2167⟩,⟨Z3018,(R Z6865 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4093,Z7533,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5213,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,Z7062,Z3184,Z3184⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4357,(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z934 u66 66) u81 81)⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3413,(R Z7163 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z267,Z3642,Z7316,Z267⟩,⟨(R u96 Z1245 96),Z4713,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u101 Z2016 101),Z5743,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2789,(R Z6764 u4 4),Z2789,Z2789⟩⟩,⟨⟨Z519,Z3847,Z7443,Z519⟩,⟨(R u32 Z1424 32),Z5068,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,(R (R Z6020 u4 4) u122 122),Z2205,Z2205⟩,⟨(R Z3051 u115 115),Z6923,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z718 u74 74),Z4177,(R (R (R Z7575 u21 21) u85 85) u122 122),(R Z718 u74 74)⟩,⟨(R u32 Z1579 32),Z5257,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2328,Z6286,Z2328,Z2328⟩,⟨Z3249,(R Z7090 u118 118),Z3249,Z3249⟩⟩,⟨⟨(R Z1010 u4 4),Z4415,(R (R Z7684 u21 21) u85 85),(R Z1010 u4 4)⟩,⟨(R u67 Z1798 67),Z5483,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2472 112),Z6544,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3445,(R (R Z7185 u74 74) u122 122),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z309,Z3699,(R (R (R Z7340 u21 21) u85 85) u122 122),Z309⟩,⟨Z1307,Z4775,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5788,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2838 u115 115),(R Z6799 u4 4),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u67 Z558 67),Z3868,(R Z7483 u122 122),(R u67 Z558 67)⟩,⟨Z1466,Z5120,Z1466,Z1466⟩,⟨Z2228,(R Z6090 u122 122),Z2228,Z2228⟩,⟨Z3105,(R (R Z6978 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z748,Z4227,(R Z7623 u118 118),Z748⟩,⟨(R u32 Z1628 32),Z5303,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6366,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7112 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1039,Z4507,(R Z7763 u122 122),Z1039⟩,⟨Z1850,Z5558,Z1850,Z1850⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6600,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3489,(R Z7213 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3542,(R Z7250 u74 74),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1180,Z4607,(R Z7827 u122 122),Z1180⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5648,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2669,Z6700,Z2669,Z2669⟩⟩,⟨⟨Z353,Z3762,Z7387,Z353⟩,⟨Z1360,Z4920,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),Z5862,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2958,(R (R Z6836 u4 4) u122 122),Z2958,Z2958⟩⟩,⟨⟨Z632,Z4007,Z7512,Z632⟩,⟨(R Z1517 u85 85),Z5182,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2259 48),Z6156,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),(R Z7047 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z894,Z4327,(R (R Z7648 u21 21) u85 85),Z894⟩,⟨(R u96 Z1656 96),Z5405,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R Z7142 u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z7294,Z185⟩,⟨(R u32 Z1216 32),Z4677,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨Z2742,(R Z6744 u4 4),Z2742,Z2742⟩⟩,⟨⟨Z404,Z3817,(R (R Z7424 u21 21) u85 85),Z404⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R (R Z5982 u4 4) u21 21) u85 85),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3026,Z6887,Z3026,Z3026⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4121,(R Z7557 u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5224,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6244,Z2302,Z2302⟩,⟨(R Z3207 u122 122),Z7067,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4367,(R (R Z7672 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5438,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3422,(R Z7167 u122 122),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z288,Z3649,Z7322,Z288⟩,⟨Z1255,Z4721,Z1255,Z1255⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨Z2807,(R Z6772 u4 4),Z2807,Z2807⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3854,(R Z7450 u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5072,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨Z3056,Z6945,Z3056,Z3056⟩⟩,⟨⟨(R Z723 u74 74),Z4189,Z7582,(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),Z5261,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R (R Z6301 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3254,(R (R Z7095 u21 21) u85 85),Z3254,Z3254⟩⟩,⟨⟨Z1017,Z4435,Z7688,Z1017⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6564,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,(R Z7192 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z316,Z3706,Z7347,Z316⟩,⟨Z1316,Z4800,Z1316,Z1316⟩,⟨(R u112 Z2067 112),Z5816,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2862,(R Z6808 u4 4),Z2862,Z2862⟩⟩,⟨⟨Z581,Z3875,Z7491,Z581⟩,⟨Z1478,Z5133,Z1478,Z1478⟩,⟨Z2232,Z6108,Z2232,Z2232⟩,⟨Z3114,Z6983,Z3114,Z3114⟩⟩,⟨⟨Z773,Z4241,Z7629,Z773⟩,⟨(R u32 Z1638 32),Z5308,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R (R Z7116 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z1114,Z4519,Z7778,Z1114⟩,⟨Z1857,Z5582,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6646,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R Z7220 u74 74),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3560,(R (R Z7260 u74 74) u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1195 u85 85),Z4627,Z7832,(R Z1195 u85 85)⟩,⟨Z1941,Z5658,Z1941,Z1941⟩,⟨Z2674,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨(R Z375 u4 4),Z3767,(R (R Z7399 u21 21) u85 85),(R Z375 u4 4)⟩,⟨Z1374,Z4932,Z1374,Z1374⟩,⟨Z2141,Z5869,Z2141,Z2141⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6844 u4 4),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4035,(R Z7517 u118 118),(R Z639 u9 9)⟩,⟨(R u32 Z1521 32),Z5186,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6172 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z7051 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z920,Z4339,(R (R Z7653 u21 21) u85 85),Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2408 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R Z7153 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3619,(R Z7302 u118 118),(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z4685,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,Z5721,Z1996,Z1996⟩,⟨Z2749,(R (R Z6751 u4 4) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z475,Z3824,(R (R (R Z7429 u21 21) u85 85) u118 118),Z475⟩,⟨Z1407,Z5060,Z1407,Z1407⟩,⟨Z2192,(R Z5988 u4 4),Z2192,Z2192⟩,⟨Z3035,(R Z6902 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z678,Z4143,Z7563,Z678⟩,⟨(R u96 Z1561 96),Z5236,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z6252,Z2311,Z2311⟩,⟨Z3225,Z7075,Z3225,Z3225⟩⟩,⟨⟨(R u67 Z970 67),Z4383,(R (R Z7676 u21 21) u85 85),(R u67 Z970 67)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u48 Z2457 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,Z7172,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3658,Z7331,(R (R Z295 u66 66) u69 69)⟩,⟨Z1281,Z4731,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z5770,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),(R Z6782 u4 4),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3858,Z7457,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5091,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R (R Z6056 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3078,(R (R Z6959 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z737,Z4205,(R Z7600 u118 118),Z737⟩,⟨(R u96 Z1603 96),Z5265,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2338 101),Z6315,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3260,Z7103,Z3260,Z3260⟩⟩,⟨⟨Z1027,Z4463,(R (R Z7724 u118 118) u122 122),Z1027⟩,⟨Z1839,Z5508,Z1839,Z1839⟩,⟨(R u112 Z2480 112),Z6578,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,(R (R Z7199 u74 74) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3719,Z7352,(R Z326 u3 3)⟩,⟨Z1324,Z4848,Z1324,Z1324⟩,⟨(R u112 Z2074 112),Z5834,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,(R (R (R Z6819 u4 4) u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨(R Z591 u4 4),Z3880,Z7499,(R Z591 u4 4)⟩,⟨(R Z1487 u21 21),Z5143,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2238,(R (R Z6122 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3125,Z7005,Z3125,Z3125⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4249,(R (R Z7634 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5337,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6424,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,(R Z7125 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z1133,Z4535,Z7786,Z1133⟩,⟨Z1864,Z5597,Z1864,Z1864⟩,⟨Z2645,Z6660,Z2645,Z2645⟩,⟨Z3503,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3572,(R Z7264 u74 74),(R u67 Z139 67)⟩,⟨Z1199,Z4643,Z1199,Z1199⟩,⟨(R u101 Z1951 101),Z5662,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R Z2678 u115 115),(R (R Z6731 u4 4) u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z380,Z3774,Z7412,Z380⟩,⟨Z1383,Z4984,Z1383,Z1383⟩,⟨Z2155,Z5883,Z2155,Z2155⟩,⟨Z2999,(R Z6850 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z647,Z4053,Z7522,Z647⟩,⟨(R u32 Z1533 32),Z5203,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3176,Z7057,Z3176,Z3176⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4347,(R (R (R Z7657 u21 21) u85 85) u122 122),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1734 u2 2),Z5429,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2428 112),(R (R (R Z6475 u21 21) u85 85) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7157,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z249,Z3635,Z7307,Z249⟩,⟨(R u96 Z1238 96),Z4697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u101 Z2006 101),Z5730,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2756 u50 50),(R (R Z6755 u4 4) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3830,(R (R Z7433 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨Z1411,Z5064,Z1411,Z1411⟩,⟨Z2199,(R Z6004 u4 4),Z2199,Z2199⟩,⟨(R Z3046 u115 115),(R Z6916 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z694,Z4163,(R (R Z7571 u21 21) u85 85),Z694⟩,⟨(R u32 Z1575 32),Z5245,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6272,Z2318,Z2318⟩,⟨Z3234,Z7082,Z3234,Z3234⟩⟩,⟨⟨Z990,Z4399,(R (R (R Z7680 u21 21) u85 85) u118 118),Z990⟩,⟨(R (R Z1788 u3 3) u51 51),Z5460,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),Z6498,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R Z7178 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z300,Z3679,(R (R Z7336 u21 21) u85 85),Z300⟩,⟨(R Z1302 u81 81),Z4757,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2045 48),Z5776,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R (R Z6788 u4 4) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z548,Z3862,Z7468,Z548⟩,⟨(R u96 Z1452 96),Z5103,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨(R Z3100 u122 122),(R (R Z6973 u21 21) u85 85),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z741,Z4215,Z7614,Z741⟩,⟨(R u96 Z1607 96),Z5280,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,(R (R Z6354 u21 21) u85 85),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7107 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1031,Z4489,Z7740,Z1031⟩,⟨Z1845,Z5538,Z1845,Z1845⟩,⟨(R u112 Z2484 112),(R Z6584 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3464,(R Z7205 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z334,Z3735,(R Z7365 u118 118),Z334⟩,⟨Z1335,Z4900,Z1335,Z1335⟩,⟨(R Z2105 u9 9),Z5848,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2890 u118 118),(R (R (R (R Z6824 u4 4) u21 21) u85 85) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z616,Z3884,(R (R Z7503 u21 21) u85 85),Z616⟩,⟨Z1499,Z5147,Z1499,Z1499⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R Z3131 u57 57),(R Z7037 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4275,(R (R Z7639 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R Z7132 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4545,(R Z7791 u122 122),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1868,Z5624,Z1868,Z1868⟩,⟨(R (R Z2649 u50 50) u51 51),Z6672,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3512,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3536,(R Z7239 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1167,Z4577,(R (R Z7824 u118 118) u122 122),Z1167⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5636,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2666,(R Z6692 u122 122),Z2666,Z2666⟩⟩,⟨⟨(R u67 Z345 67),Z3759,(R Z7378 u118 118),(R u67 Z345 67)⟩,⟨(R (R Z1357 u74 74) u122 122),Z4915,(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,⟨Z2115,Z5858,Z2115,Z2115⟩,⟨(R u113 Z2936 113),(R Z6832 u4 4),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z626,Z3991,(R (R (R Z7509 u21 21) u85 85) u122 122),Z626⟩,⟨(R Z1514 u85 85),Z5173,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2253 48),(R Z6149 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,(R Z7043 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4305,(R (R Z7645 u21 21) u85 85),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5389,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R (R Z6457 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3596,(R (R (R Z7284 u74 74) u118 118) u122 122),(R u67 Z176 67)⟩,⟨(R u32 Z1209 32),Z4661,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1963,Z5704,Z1963,Z1963⟩,⟨(R u49 Z2692 49),(R Z6741 u4 4),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z395,Z3811,Z7421,Z395⟩,⟨Z1397,Z5028,Z1397,Z1397⟩,⟨(R Z2183 u122 122),(R Z5978 u4 4),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6866 u4 4) u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4097,(R Z7536 u122 122),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5216,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,(R (R Z6216 u74 74) u118 118),Z2292,Z2292⟩,⟨Z3194,(R Z7063 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z936,Z4359,(R (R Z7669 u21 21) u85 85),Z936⟩,⟨Z1750,Z5435,Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R (R (R Z6481 u21 21) u85 85) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R (R Z7164 u118 118) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3644,Z7318,(R Z268 u2 2)⟩,⟨(R u96 Z1247 96),Z4715,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u101 Z2017 101),Z5744,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2795,(R Z6765 u4 4),Z2795,Z2795⟩⟩,⟨⟨Z522,Z3848,Z7444,Z522⟩,⟨(R u32 Z1425 32),Z5069,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2206,(R Z6026 u4 4),Z2206,Z2206⟩,⟨Z3052,(R Z6927 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z719 u74 74),Z4179,(R (R Z7576 u21 21) u85 85),(R Z719 u74 74)⟩,⟨(R u32 Z1580 32),Z5258,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u101 Z2329 101),Z6288,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3250,Z7091,Z3250,Z3250⟩⟩,⟨⟨(R Z1014 u4 4),Z4417,(R (R (R Z7685 u21 21) u85 85) u122 122),(R Z1014 u4 4)⟩,⟨(R u67 Z1800 67),Z5491,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2473 112),(R Z6552 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3446,(R Z7186 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z310,Z3701,(R (R Z7341 u21 21) u85 85),Z310⟩,⟨Z1312,Z4776,Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z5810,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6805 u4 4),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z561 u73 73),Z3869,Z7485,(R Z561 u73 73)⟩,⟨Z1472,Z5122,Z1472,Z1472⟩,⟨Z2229,Z6094,Z2229,Z2229⟩,⟨Z3107,(R (R (R Z6979 u21 21) u85 85) u122 122),Z3107,Z3107⟩⟩,⟨⟨Z749,Z4229,(R Z7625 u118 118),Z749⟩,⟨(R u32 Z1629 32),Z5304,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6376,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1040,Z4509,(R Z7767 u122 122),Z1040⟩,⟨Z1852,Z5564,Z1852,Z1852⟩,⟨(R u113 Z2508 113),Z6632,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3553,(R Z7255 u74 74),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1181,Z4609,Z7828,Z1181⟩,⟨Z1924,Z5649,Z1924,Z1924⟩,⟨Z2671,(R Z6704 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z356,Z3763,(R (R Z7389 u118 118) u122 122),Z356⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨(R (R Z2135 u73 73) u97 97),Z5864,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2959,(R Z6838 u4 4),Z2959,Z2959⟩⟩,⟨⟨Z633,Z4017,Z7513,Z633⟩,⟨(R Z1518 u85 85),Z5183,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2260 48),(R Z6158 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),(R (R Z7048 u74 74) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4331,(R (R (R Z7649 u21 21) u85 85) u122 122),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5412,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7143,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z186,Z3616,(R (R Z7295 u21 21) u85 85),Z186⟩,⟨(R u32 Z1218 32),Z4679,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1984,Z5712,Z1984,Z1984⟩,⟨Z2743,(R (R Z6745 u4 4) u122 122),Z2743,Z2743⟩⟩,⟨⟨Z405,Z3820,(R (R Z7425 u21 21) u85 85),Z405⟩,⟨Z1401,Z5057,Z1401,Z1401⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z5983 u4 4) u21 21) u85 85),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3028,(R (R Z6889 u21 21) u85 85),Z3028,Z3028⟩⟩,⟨⟨Z671,Z4123,(R (R Z7558 u118 118) u122 122),Z671⟩,⟨(R u96 Z1558 96),Z5230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,(R (R Z6245 u21 21) u85 85),Z2305,Z2305⟩,⟨(R (R Z3210 u118 118) u122 122),Z7068,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4371,(R (R (R Z7673 u21 21) u85 85) u118 118),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5439,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),(R (R Z6487 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,Z7169,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z289,Z3651,(R Z7327 u118 118),Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z4725,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨(R Z2808 u51 51),(R Z6775 u4 4),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z535 u9 9),Z3855,Z7454,(R Z535 u9 9)⟩,⟨(R u32 Z1432 32),Z5077,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨Z3067,(R (R Z6947 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z724,Z4195,(R Z7583 u118 118),Z724⟩,⟨(R u96 Z1600 96),Z5262,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,(R (R Z6302 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3255,Z7098,Z3255,Z3255⟩⟩,⟨⟨Z1018,Z4445,(R Z7702 u122 122),Z1018⟩,⟨Z1819,Z5504,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6568,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,(R Z7193 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z3708,(R Z7348 u118 118),Z320⟩,⟨Z1317,Z4808,Z1317,Z1317⟩,⟨(R u112 Z2070 112),Z5820,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,(R Z6811 u4 4),Z2864,Z2864⟩⟩,⟨⟨(R Z587 u4 4),Z3876,(R Z7496 u118 118),(R Z587 u4 4)⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨Z2233,Z6118,Z2233,Z2233⟩,⟨Z3115,Z7002,Z3115,Z3115⟩⟩,⟨⟨Z774,Z4243,(R Z7630 u122 122),Z774⟩,⟨(R u32 Z1640 32),Z5309,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,(R (R Z7117 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z1116 u21 21),Z4523,Z7781,(R Z1116 u21 21)⟩,⟨Z1858,Z5583,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7221 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3561,(R Z7261 u74 74),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1196 u85 85),Z4633,(R (R Z7834 u118 118) u122 122),(R Z1196 u85 85)⟩,⟨Z1943,Z5659,Z1943,Z1943⟩,⟨(R Z2675 u115 115),(R Z6720 u4 4),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z377,Z3769,Z7400,Z377⟩,⟨Z1375,Z4953,Z1375,Z1375⟩,⟨Z2144,Z5870,Z2144,Z2144⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6845 u4 4) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4039,Z7518,(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z5189,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R Z6176 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,(R Z7052 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z922,Z4341,(R (R Z7654 u21 21) u85 85),Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5417,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2409 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,Z7154,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3620,Z7303,(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z4689,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1998 u37 37),Z5724,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2750,(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z478,Z3827,(R (R Z7430 u21 21) u85 85),Z478⟩,⟨Z1408,Z5061,Z1408,Z1408⟩,⟨Z2193,(R Z5992 u4 4),Z2193,Z2193⟩,⟨Z3037,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z679,Z4147,(R (R Z7567 u21 21) u85 85),Z679⟩,⟨Z1572,Z5240,Z1572,Z1572⟩,⟨Z2314,Z6258,Z2314,Z2314⟩,⟨Z3226,(R Z7077 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u67 Z979 67),Z4387,(R (R Z7677 u21 21) u85 85),(R u67 Z979 67)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨(R u48 Z2458 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R Z7174 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3660,(R (R Z7332 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1284,Z4733,Z1284,Z1284⟩,⟨(R u48 Z2039 48),Z5771,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,(R Z6783 u4 4),Z2821,Z2821⟩⟩,⟨⟨Z544,Z3859,(R Z7458 u122 122),Z544⟩,⟨(R u96 Z1446 96),Z5095,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z6062,Z2218,Z2218⟩,⟨Z3086,Z6960,Z3086,Z3086⟩⟩,⟨⟨Z738,Z4209,(R Z7602 u122 122),Z738⟩,⟨(R u96 Z1604 96),Z5266,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2339 101),Z6328,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3261,(R Z7104 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z1028,Z4467,(R Z7736 u118 118),Z1028⟩,⟨(R Z1840 u4 4),Z5521,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2481 112),Z6580,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R Z7202 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3722,(R Z7357 u118 118),(R u67 Z331 67)⟩,⟨Z1327,Z4854,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z5835,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,(R (R (R Z6820 u4 4) u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R Z612 u74 74),Z3881,Z7500,(R Z612 u74 74)⟩,⟨Z1489,Z5144,Z1489,Z1489⟩,⟨Z2239,(R (R Z6123 u21 21) u85 85),Z2239,Z2239⟩,⟨(R Z3126 u57 57),(R Z7006 u122 122),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4251,(R (R Z7636 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5348,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R Z6440 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,Z7127,Z3322,Z3322⟩⟩,⟨⟨Z1138,Z4539,(R Z7787 u118 118),Z1138⟩,⟨Z1865,Z5601,Z1865,Z1865⟩,⟨Z2646,(R Z6664 u122 122),Z2646,Z2646⟩,⟨Z3505,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3574,(R Z7272 u74 74),(R u67 Z172 67)⟩,⟨(R Z1200 u85 85),Z4645,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1954 101),Z5671,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2679 u115 115),(R Z6732 u4 4),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z382,Z3793,Z7416,Z382⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨Z2156,(R Z5956 u4 4),Z2156,Z2156⟩,⟨Z3005,(R Z6852 u4 4),Z3005,Z3005⟩⟩,⟨⟨Z648,Z4063,Z7524,Z648⟩,⟨(R u32 Z1534 32),Z5208,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R Z6196 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3180,Z7058,Z3180,Z3180⟩⟩,⟨⟨(R Z931 u81 81),Z4351,(R (R Z7658 u21 21) u85 85),(R Z931 u81 81)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5431,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R Z7158 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z261,Z3637,(R (R Z7308 u21 21) u85 85),Z261⟩,⟨(R u96 Z1241 96),Z4707,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2007 101),Z5731,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2757 u50 50),(R (R Z6758 u4 4) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3831,Z7435,(R (R Z484 u2 2) u9 9)⟩,⟨Z1412,Z5065,Z1412,Z1412⟩,⟨Z2202,(R Z6008 u4 4),Z2202,Z2202⟩,⟨(R Z3047 u115 115),Z6919,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z695,Z4167,(R (R Z7572 u21 21) u85 85),Z695⟩,⟨(R u32 Z1576 32),Z5247,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u37 37),(R Z6274 u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3235,(R (R Z7083 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z991,Z4405,(R (R (R Z7681 u21 21) u85 85) u118 118),Z991⟩,⟨(R (R Z1789 u3 3) u51 51),Z5462,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2463 48),Z6508,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3439,(R Z7179 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z303,Z3683,(R (R Z7337 u21 21) u85 85),Z303⟩,⟨(R (R Z1304 u73 73) u81 81),Z4763,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5784,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6791 u4 4),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u67 Z555 67),Z3863,Z7470,(R u67 Z555 67)⟩,⟨(R u96 Z1456 96),Z5104,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨(R Z3101 u122 122),(R (R Z6975 u21 21) u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z742,Z4221,(R Z7615 u122 122),Z742⟩,⟨(R u96 Z1608 96),Z5284,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R (R Z6355 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7108 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z4499,(R Z7756 u122 122),Z1036⟩,⟨Z1846,Z5540,Z1846,Z1846⟩,⟨(R u112 Z2485 112),(R Z6590 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,(R Z7206 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z335,Z3739,(R Z7367 u122 122),Z335⟩,⟨Z1338,Z4903,Z1338,Z1338⟩,⟨(R (R Z2107 u9 9) u57 57),Z5849,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2892 u118 118),(R (R (R Z6825 u4 4) u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z617 u74 74),Z3885,(R (R Z7505 u21 21) u85 85),(R Z617 u74 74)⟩,⟨Z1504,Z5152,Z1504,Z1504⟩,⟨(R u48 Z2243 48),Z6136,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,(R Z7039 u74 74),Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4285,(R (R (R Z7640 u21 21) u85 85) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5375,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4547,Z7793,(R (R Z1146 u85 85) u118 118)⟩,⟨Z1869,Z5625,Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6676 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3514,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3539,(R Z7242 u74 74),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1172 u21 21),Z4579,(R Z7825 u118 118),(R Z1172 u21 21)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5637,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2667,Z6696,Z2667,Z2667⟩⟩,⟨⟨Z346,Z3760,Z7379,Z346⟩,⟨(R (R Z1358 u74 74) u122 122),Z4916,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5859,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2937 113),(R (R Z6834 u4 4) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z627,Z3993,(R (R Z7510 u21 21) u85 85),Z627⟩,⟨Z1515,Z5178,Z1515,Z1515⟩,⟨(R u48 Z2254 48),(R Z6150 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u117 117),(R Z7044 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4315,(R (R Z7646 u21 21) u85 85),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1654 96),Z5401,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,Z7139,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3613,(R (R Z7285 u74 74) u118 118),(R u67 Z177 67)⟩,⟨(R u32 Z1210 32),Z4665,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z5705,Z1968,Z1968⟩,⟨(R (R Z2705 u21 21) u37 37),(R Z6742 u4 4),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩⟩,⟨⟨Z401,Z3813,Z7422,Z401⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨(R Z2184 u74 74),(R Z5980 u4 4),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6867 u4 4),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4109,Z7548,(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),Z5217,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R (R Z6224 u74 74) u122 122),Z2295,Z2295⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7065 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z941,Z4361,(R (R (R Z7670 u21 21) u85 85) u122 122),Z941⟩,⟨Z1755,Z5436,Z1755,Z1755⟩,⟨(R u112 Z2434 112),(R (R (R Z6482 u21 21) u85 85) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3418,(R Z7165 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3645,Z7319,(R Z272 u2 2)⟩,⟨Z1250,Z4717,Z1250,Z1250⟩,⟨(R u101 Z2018 101),Z5745,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2796,(R (R (R Z6767 u4 4) u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z531,Z3849,(R Z7448 u118 118),Z531⟩,⟨(R u32 Z1426 32),Z5070,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨Z3054,(R (R Z6934 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z720 u74 74),Z4183,(R (R Z7577 u21 21) u85 85),(R Z720 u74 74)⟩,⟨(R u32 Z1581 32),Z5259,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u101 Z2330 101),Z6290,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3251,(R Z7092 u122 122),Z3251,Z3251⟩⟩,⟨⟨(R Z1015 u4 4),Z4419,(R (R (R Z7686 u21 21) u85 85) u122 122),(R Z1015 u4 4)⟩,⟨(R u67 Z1809 67),Z5492,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2474 112),Z6556,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3447,(R Z7188 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z314,Z3703,(R (R Z7342 u21 21) u85 85),Z314⟩,⟨Z1313,Z4778,Z1313,Z1313⟩,⟨(R u112 Z2064 112),Z5813,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R (R Z6806 u4 4) u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z565,Z3870,(R (R Z7489 u21 21) u85 85),Z565⟩,⟨Z1473,Z5127,Z1473,Z1473⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨Z3108,(R (R Z6980 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z771,Z4231,(R Z7626 u118 118),Z771⟩,⟨(R u32 Z1631 32),Z5305,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2360 48),(R Z6392 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7114 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1041,Z4511,Z7776,Z1041⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6636 u118 118),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3493,(R Z7217 u74 74),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3555,(R Z7258 u74 74),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1192,Z4613,Z7829,Z1192⟩,⟨Z1936,Z5652,Z1936,Z1936⟩,⟨Z2672,(R Z6708 u122 122),Z2672,Z2672⟩⟩,⟨⟨Z357,Z3764,Z7394,Z357⟩,⟨Z1370,Z4926,Z1370,Z1370⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨Z2962,(R Z6839 u4 4),Z2962,Z2962⟩⟩,⟨⟨Z634,Z4019,Z7515,Z634⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6162,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R Z7049 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4333,(R (R Z7650 u21 21) u85 85),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5413,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3617,Z7296,Z187⟩,⟨(R u32 Z1219 32),Z4681,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1994,Z5715,Z1994,Z1994⟩,⟨Z2744,(R Z6746 u4 4),Z2744,Z2744⟩⟩,⟨⟨Z471,Z3821,(R (R Z7427 u21 21) u85 85),Z471⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R (R Z5984 u4 4) u21 21) u85 85),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3031,Z6892,Z3031,Z3031⟩⟩,⟨⟨Z676,Z4131,(R Z7560 u118 118),Z676⟩,⟨(R u96 Z1559 96),Z5233,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,(R (R Z6246 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3211,(R (R Z7070 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z967,Z4379,(R (R Z7674 u21 21) u85 85),Z967⟩,⟨(R (R Z1762 u66 66) u97 97),Z5440,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2453,(R (R Z6488 u21 21) u85 85),Z2453,Z2453⟩,⟨Z3427,(R Z7170 u122 122),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z293,Z3654,Z7328,Z293⟩,⟨(R (R Z1279 u9 9) u57 57),Z4727,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5750,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2809 u51 51),(R Z6777 u4 4),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3856,Z7455,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5083,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨Z3075,Z6948,Z3075,Z3075⟩⟩,⟨⟨Z735,Z4197,Z7584,Z735⟩,⟨(R u96 Z1601 96),Z5263,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 Z2335 101),(R (R Z6304 u21 21) u85 85),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3258,Z7100,Z3258,Z3258⟩⟩,⟨⟨Z1019,Z4455,Z7712,Z1019⟩,⟨Z1820,Z5505,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z6574,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R Z7195 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3710,Z7349,(R Z322 u3 3)⟩,⟨Z1321,Z4820,Z1321,Z1321⟩,⟨(R u112 Z2071 112),Z5821,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R (R Z6813 u4 4) u118 118),Z2865,Z2865⟩⟩,⟨⟨Z588,Z3878,Z7497,Z588⟩,⟨Z1482,Z5140,Z1482,Z1482⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3120,Z7003,Z3120,Z3120⟩⟩,⟨⟨Z775,Z4245,(R Z7631 u122 122),Z775⟩,⟨(R u32 Z1642 32),Z5312,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6408,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩,⟨⟨(R Z1119 u21 21),Z4527,(R Z7782 u118 118),(R Z1119 u21 21)⟩,⟨Z1859,Z5586,Z1859,Z1859⟩,⟨(R (R Z2574 u118 118) u122 122),Z6652,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3500,(R Z7225 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3564,(R (R Z7262 u74 74) u122 122),(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1197 u85 85),Z4635,(R Z7850 u122 122),(R Z1197 u85 85)⟩,⟨(R Z1946 u37 37),Z5660,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2676 u115 115),(R Z6727 u4 4),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z378 u4 4),Z3771,Z7407,(R Z378 u4 4)⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨Z2145,Z5871,Z2145,Z2145⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6846 u4 4),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4043,(R Z7519 u122 122),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z5192,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,Z7055,Z3166,Z3166⟩⟩,⟨⟨Z924,Z4343,(R (R (R Z7655 u21 21) u85 85) u118 118),Z924⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R Z7155 u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3632,Z7305,(R u1 Z205 1)⟩,⟨(R u96 Z1235 96),Z4691,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1999 u37 37),Z5727,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2754,(R (R Z6753 u4 4) u74 74),Z2754,Z2754⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3828,(R (R (R Z7431 u21 21) u85 85) u122 122),(R (R Z480 u2 2) u9 9)⟩,⟨Z1409,Z5062,Z1409,Z1409⟩,⟨Z2197,(R Z5996 u4 4),Z2197,Z2197⟩,⟨Z3041,(R Z6907 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z680,Z4155,(R (R Z7568 u21 21) u85 85),Z680⟩,⟨(R u32 Z1573 32),Z5241,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2316 u37 37),Z6260,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3232,(R Z7079 u122 122),Z3232,Z3232⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4389,(R (R (R Z7678 u21 21) u85 85) u118 118),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1786 u51 51),Z5453,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2459 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3434,(R Z7175 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3672,(R (R Z7333 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1287,Z4745,Z1287,Z1287⟩,⟨(R u48 Z2041 48),Z5772,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,(R Z6784 u4 4),Z2822,Z2822⟩⟩,⟨⟨Z545,Z3860,Z7459,Z545⟩,⟨(R u96 Z1450 96),Z5097,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,Z6063,Z2219,Z2219⟩,⟨Z3087,(R (R Z6971 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z739,Z4211,Z7612,Z739⟩,⟨(R u96 Z1605 96),Z5267,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,Z6336,Z2340,Z2340⟩,⟨Z3262,Z7105,Z3262,Z3262⟩⟩,⟨⟨Z1029,Z4471,Z7737,Z1029⟩,⟨(R Z1843 u4 4),Z5534,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2482 112),(R Z6581 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3724,(R Z7359 u122 122),(R u67 Z332 67)⟩,⟨Z1329,Z4875,Z1329,Z1329⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z2885,(R (R (R Z6822 u4 4) u21 21) u85 85),Z2885,Z2885⟩⟩,⟨⟨(R Z613 u74 74),Z3882,(R (R Z7501 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),Z5145,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2240,(R (R Z6124 u21 21) u85 85),Z2240,Z2240⟩,⟨(R Z3127 u57 57),Z7007,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4253,(R (R Z7637 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5361,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6442,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,Z7128,Z3323,Z3323⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4541,(R (R Z7788 u118 118) u122 122),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1866,Z5603,Z1866,Z1866⟩,⟨Z2647,Z6668,Z2647,Z2647⟩,⟨Z3506,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3578,(R (R Z7275 u74 74) u122 122),(R u67 Z173 67)⟩,⟨Z1201,Z4647,Z1201,Z1201⟩,⟨(R u101 Z1955 101),Z5679,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2680,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z383,Z3794,(R Z7418 u118 118),Z383⟩,⟨Z1388,Z4989,Z1388,Z1388⟩,⟨Z2162,(R Z5960 u4 4),Z2162,Z2162⟩,⟨Z3006,(R Z6863 u4 4),Z3006,Z3006⟩⟩,⟨⟨Z654,Z4067,(R Z7528 u122 122),Z654⟩,⟨(R u32 Z1535 32),Z5209,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7059,Z3181,Z3181⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4353,(R (R Z7659 u21 21) u85 85),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5432,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z7161,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z262,Z3639,Z7309,Z262⟩,⟨(R u96 Z1242 96),Z4709,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u101 Z2014 101),Z5738,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2759 u50 50),(R (R (R Z6761 u4 4) u74 74) u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z512,Z3832,Z7440,Z512⟩,⟨(R u32 Z1419 32),Z5066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,(R (R Z6012 u4 4) u118 118),Z2203,Z2203⟩,⟨(R Z3049 u115 115),(R (R Z6920 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z697,Z4171,(R (R (R Z7573 u21 21) u85 85) u118 118),Z697⟩,⟨(R u32 Z1577 32),Z5252,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u101 Z2326 101),(R Z6282 u122 122),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3236,Z7084,Z3236,Z3236⟩⟩,⟨⟨Z993,Z4407,(R (R (R Z7682 u21 21) u85 85) u122 122),Z993⟩,⟨(R (R Z1791 u3 3) u51 51),Z5468,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6524 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3441,(R Z7181 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z304,Z3684,(R (R (R Z7338 u21 21) u85 85) u118 118),Z304⟩,⟨(R (R Z1305 u73 73) u81 81),Z4769,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5785,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z6794 u4 4) u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u67 Z556 67),Z3864,(R Z7479 u118 118),(R u67 Z556 67)⟩,⟨(R u96 Z1457 96),Z5110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,(R Z6082 u118 118),Z2226,Z2226⟩,⟨Z3103,(R (R Z6976 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z743,Z4223,Z7616,Z743⟩,⟨Z1624,Z5287,Z1624,Z1624⟩,⟨(R u48 Z2349 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7109 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1037,Z4501,(R Z7759 u118 118),Z1037⟩,⟨Z1847,Z5541,Z1847,Z1847⟩,⟨(R u112 Z2487 112),Z6594,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3467,(R Z7208 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z336,Z3741,Z7368,Z336⟩,⟨(R Z1354 u74 74),Z4904,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5850,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2930 113),(R (R (R (R Z6826 u4 4) u21 21) u85 85) u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z618,Z3886,(R (R Z7506 u21 21) u85 85),Z618⟩,⟨Z1505,Z5160,Z1505,Z1505⟩,⟨(R u48 Z2247 48),Z6142,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,(R Z7040 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4299,(R (R Z7641 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5376,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,(R Z7134 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z1147 u118 118),Z4551,Z7819,(R Z1147 u118 118)⟩,⟨Z1870,Z5629,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6680 u118 118) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3515,(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38949 ok38949)
